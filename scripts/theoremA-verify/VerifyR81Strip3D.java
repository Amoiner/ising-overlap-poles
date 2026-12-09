import java.io.IOException;
import java.math.BigInteger;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Locale;
import java.util.stream.IntStream;

/**
 * Independent transfer-matrix checks for Theorem A at k = 4 (R_{8,1})
 * using the exact 3D simple-cubic open strip transfer matrix T = D V in the even Walsh basis.
 *
 * Cross-checks included:
 *   1. Exact agreement with archived R_{4,1} (F_65521, x=2,7,13) and R_{6,1}(2) = 1367 mod 65521.
 *   2. Exact epsilon-scaled Laurent series over three 30-bit primes p = 1 (mod 4) at x = i + eps, with one choice of i in each field:
 *        - R_{m,1}(x) has zero principal part at x = i for m = 0..7 (regularity negative controls).
 *        - R_{8,1}(x) has a simple pole at x = i with Res_{x=i} R_{8,1} = -i/8 (equiv. lim (1-x^4)R_{8,1} = 1/2).
 *   3. Strip stabilization check: diff(a=8 vs a=7) == diff(a=9 vs a=8) for all m = 0..7.
 *   4. Eight-point complex contour estimates around x = i and a real benchmark at x = 0.25.
 */
public final class VerifyR81Strip3D {

    private static final int L = 19; // polynomial truncation in eps: coeffs 0..18
    private static final int MAX_M = 8;
    private static final int MAX_P = 2 * MAX_M; // 16
    private static final int MAX_Q = 2;

    // ---------------------- Modular Arithmetic Helpers ----------------------

    private static long modPow(long base, long exp, long mod) {
        long res = 1;
        long b = Math.floorMod(base, mod);
        long e = exp;
        while (e > 0) {
            if ((e & 1L) != 0) res = (res * b) % mod;
            b = (b * b) % mod;
            e >>>= 1;
        }
        return res;
    }

    private static long modInv(long a, long mod) {
        long x = Math.floorMod(a, mod);
        if (x == 0) throw new ArithmeticException("Zero modular inverse");
        return modPow(x, mod - 2, mod);
    }

    private static int[] polyMulMod(int[] a, int[] b, long mod) {
        int[] c = new int[L];
        for (int i = 0; i < L; i++) {
            long acc = 0;
            for (int j = 0; j <= i; j++) {
                acc += (long) a[j] * b[i - j];
                if ((j & 7) == 7) acc %= mod;
            }
            c[i] = (int) (acc % mod);
        }
        return c;
    }

    private static int[] polyInvMod(int[] f, long mod) {
        if (f[0] == 0) throw new ArithmeticException("Series not invertible");
        int[] g = new int[L];
        long inv0 = modInv(f[0], mod);
        g[0] = (int) inv0;
        for (int i = 1; i < L; i++) {
            long acc = 0;
            for (int j = 1; j <= i; j++) {
                acc += (long) f[j] * g[i - j];
                if ((j & 7) == 7) acc %= mod;
            }
            acc %= mod;
            long val = (mod - acc) % mod;
            g[i] = (int) ((val * inv0) % mod);
        }
        return g;
    }

    private static int[] buildWeightPoly(int k, long x0, long mod) {
        // (x0 + eps)^k mod eps^L
        int[] p = new int[L];
        p[0] = (int) modPow(x0, k, mod);
        long binom = 1;
        for (int j = 1; j <= Math.min(k, L - 1); j++) {
            binom = (binom * (k - j + 1) % mod) * modInv(j, mod) % mod;
            long xPow = modPow(x0, k - j, mod);
            p[j] = (int) (binom * xPow % mod);
        }
        return p;
    }

    private static int[] buildEpsGapInvPoly(int k, long x0, long mod) {
        // eps / (1 - (x0 + eps)^k) mod eps^L, regular for all k >= 1
        int[] xPow = buildWeightPoly(k, x0, mod);
        int[] denom = new int[L];
        denom[0] = (int) ((1 - xPow[0] + mod) % mod);
        for (int j = 1; j < L; j++) {
            denom[j] = (int) ((mod - xPow[j]) % mod);
        }
        if (denom[0] != 0) {
            int[] inv = polyInvMod(denom, mod);
            int[] out = new int[L];
            for (int j = L - 1; j >= 1; j--) out[j] = inv[j - 1];
            return out;
        }
        // Resonant case: denom[0] == 0, compute 1 / (denom / eps).
        // Need higher degree if k >= 1, notice shiftedPoly only needs L-1 terms unless padded.
        // Build exact coefficient k of (x0+eps)^k up to L instead of dropping eps^L:
        int[] xPowExt = new int[L + 1];
        xPowExt[0] = (int) modPow(x0, k, mod);
        long binom = 1;
        for (int j = 1; j <= Math.min(k, L); j++) {
            binom = (binom * (k - j + 1) % mod) * modInv(j, mod) % mod;
            xPowExt[j] = (int) (binom * modPow(x0, k - j, mod) % mod);
        }
        int[] shifted = new int[L];
        for (int j = 0; j < L; j++) {
            shifted[j] = (int) ((mod - xPowExt[j + 1]) % mod);
        }
        if (shifted[0] == 0) throw new ArithmeticException("Double root at eps=0 unexpected");
        return polyInvMod(shifted, mod);
    }

    // ---------------------- Edge Geometry Helpers ----------------------

    private static final class Edge {
        final int dy;
        final int dz;
        final int emLow;

        Edge(int dy, int dz, int emLow) {
            this.dy = dy;
            this.dz = dz;
            this.emLow = emLow;
        }
    }

    private static List<Edge> buildStripEdges(int a) {
        int n = 2 * a;
        int lowMask = (1 << (n - 1)) - 1;
        List<Edge> edges = new ArrayList<>(3 * a - 2);
        for (int row = 0; row < a; row++) {
            for (int col = 0; col < 2; col++) {
                int site = row * 2 + col;
                if (row + 1 < a) {
                    int full = (1 << site) | (1 << (site + 2));
                    edges.add(new Edge(1, 0, full & lowMask));
                }
                if (col == 0) {
                    int full = (1 << site) | (1 << (site + 1));
                    edges.add(new Edge(0, 1, full & lowMask));
                }
            }
        }
        return edges;
    }

    private static int[] buildHalfWeights(int n) {
        int numStates = 1 << (n - 1);
        int[] kArr = new int[numStates];
        for (int idx = 0; idx < numStates; idx++) {
            int bc = Integer.bitCount(idx);
            kArr[idx] = (bc + (bc & 1)) >>> 1;
        }
        return kArr;
    }

    // ---------------------- Scalar Finite-Field Sanity Cross-Check ----------------------

    private static int[] runStripScalarMod(int a, int maxM, long x, long mod) {
        int n = 2 * a;
        int numStates = 1 << (n - 1);
        int maxP = 2 * maxM;
        List<Edge> edges = buildStripEdges(a);
        int edgeCount = edges.size();
        int[] kArr = buildHalfWeights(n);

        long[] weights = new long[numStates];
        long[] gapInv = new long[numStates];
        long[] xPow = new long[a + 1];
        long[] gInv = new long[a + 1];
        xPow[0] = 1;
        for (int k = 1; k <= a; k++) {
            xPow[k] = xPow[k - 1] * x % mod;
            long gap = (1 - xPow[k] + mod) % mod;
            if (gap == 0) throw new IllegalStateException("Resonant x at k=" + k);
            gInv[k] = modInv(gap, mod);
        }
        for (int idx = 0; idx < numStates; idx++) {
            int k = kArr[idx];
            weights[idx] = xPow[k];
            gapInv[idx] = gInv[k];
        }

        long[][][] psi = new long[maxP + 1][MAX_Q + 1][];
        psi[0][0] = new long[numStates];
        psi[0][0][0] = 1;

        long[][] lam = new long[maxP + 1][MAX_Q + 1];
        lam[0][0] = 1;

        // rolling across p: edgeH[p&1][q][edgeIdx][state]
        long[][][][] edgeH = new long[2][MAX_Q + 1][edgeCount][numStates];
        long[] zeroArr = new long[numStates];

        for (int p = 0; p <= maxP; p++) {
            int curP = p & 1;
            int prevP = curP ^ 1;
            for (int q = 0; q <= MAX_Q; q++) {
                if (p == 0 && q == 0) continue;
                long[] cur = new long[numStates];
                for (int j = 0; j < edgeCount; j++) {
                    Edge e = edges.get(j);
                    if (p >= e.dy && q >= e.dz) {
                        int sp = e.dy == 1 ? prevP : curP;
                        int sq = q - e.dz;
                        long[] prevPsi = psi[p - e.dy][sq];
                        long[] prevH = (j == 0) ? zeroArr : edgeH[sp][sq][j - 1];
                        int em = e.emLow;
                        for (int idx = 0; idx < numStates; idx++) {
                            int src = idx ^ em;
                            cur[idx] = (cur[idx] + prevPsi[src] + prevH[src]) % mod;
                        }
                    }
                    System.arraycopy(cur, 0, edgeH[curP][q][j], 0, numStates);
                }
                long lv = cur[0];
                if ((p & 1) != 0 || (q & 1) != 0) {
                    if (lv != 0) throw new AssertionError("Parity failure at (" + p + "," + q + ")");
                }
                lam[p][q] = lv;
                long[] outPsi = new long[numStates];
                for (int idx = 1; idx < numStates; idx++) {
                    long rhs = weights[idx] * cur[idx] % mod;
                    for (int u = 0; u <= p; u += 2) {
                        for (int v = 0; v <= q; v += 2) {
                            if ((u == 0 && v == 0) || (u == p && v == q)) continue;
                            long lu = lam[u][v];
                            if (lu != 0) {
                                rhs = (rhs - lu * psi[p - u][q - v][idx]) % mod;
                            }
                        }
                    }
                    if (rhs < 0) rhs += mod;
                    outPsi[idx] = rhs * gapInv[idx] % mod;
                }
                psi[p][q] = outPsi;
            }
        }

        // [y^{2m} z^2] log(A(y) + z^2 B(y)) = [y^{2m}] (B(y)/A(y))
        long[] C = new long[maxM + 1];
        for (int m = 0; m <= maxM; m++) {
            long val = lam[2 * m][2];
            for (int j = 1; j <= m; j++) {
                val = (val - lam[2 * j][0] * C[m - j]) % mod;
            }
            if (val < 0) val += mod;
            C[m] = val;
        }
        int[] res = new int[maxM + 1];
        for (int m = 0; m <= maxM; m++) res[m] = (int) C[m];
        return res;
    }

    // ---------------------- Exact Epsilon-Scaled Strip at x0 = i mod p ----------------------

    private static int[][] runStripLaurentMod(int a, int maxM, long x0, long mod) {
        int n = 2 * a;
        int numStates = 1 << (n - 1);
        int maxP = 2 * maxM;
        List<Edge> edges = buildStripEdges(a);
        int edgeCount = edges.size();
        int[] kArr = buildHalfWeights(n);

        int[][] wPoly = new int[a + 1][];
        int[][] gPoly = new int[a + 1][];
        for (int k = 1; k <= a; k++) {
            wPoly[k] = buildWeightPoly(k, x0, mod);
            gPoly[k] = buildEpsGapInvPoly(k, x0, mod);
        }

        // Flattened arrays [state * L + t]
        int stride = numStates * L;
        int[][] psi = new int[(maxP + 1) * (MAX_Q + 1)][];
        psi[0] = new int[stride];
        psi[0][0] = 1; // vacuum eps^0 = 1

        int[][][] lamRaw = new int[maxP + 1][MAX_Q + 1][L];

        // edgeH[p&1][q][edgeIdx] = int[numStates * L]
        int[][][][] edgeH = new int[2][MAX_Q + 1][edgeCount][];
        for (int pb = 0; pb < 2; pb++) {
            for (int q = 0; q <= MAX_Q; q++) {
                for (int j = 0; j < edgeCount; j++) {
                    edgeH[pb][q][j] = new int[stride];
                }
            }
        }

        int[] curRaw = new int[stride];
        int chunkSize = Math.max(1024, numStates / 16);
        int numChunks = (numStates + chunkSize - 1) / chunkSize;

        for (int p = 0; p <= maxP; p++) {
            int curP = p & 1;
            int prevP = curP ^ 1;
            for (int q = 0; q <= MAX_Q; q++) {
                if (p == 0 && q == 0) continue;
                Arrays.fill(curRaw, 0);

                for (int j = 0; j < edgeCount; j++) {
                    Edge e = edges.get(j);
                    int[] dstH = edgeH[curP][q][j];
                    if (p >= e.dy && q >= e.dz) {
                        int sp = e.dy == 1 ? prevP : curP;
                        int sq = q - e.dz;
                        int[] prevPsi = psi[(p - e.dy) * (MAX_Q + 1) + sq];
                        int[] prevH = (j == 0) ? null : edgeH[sp][sq][j - 1];
                        int em = e.emLow;

                        IntStream.range(0, numChunks).parallel().forEach(c -> {
                            int start = c * chunkSize;
                            int end = Math.min(numStates, start + chunkSize);
                            for (int idx = start; idx < end; idx++) {
                                int srcBase = (idx ^ em) * L;
                                int dstBase = idx * L;
                                if (prevH == null) {
                                    for (int t = 0; t < L; t++) {
                                        int sum = curRaw[dstBase + t] + prevPsi[srcBase + t];
                                        if (sum >= mod) sum -= (int) mod;
                                        curRaw[dstBase + t] = sum;
                                    }
                                } else {
                                    for (int t = 0; t < L; t++) {
                                        long sum = (long) curRaw[dstBase + t] + prevPsi[srcBase + t] + prevH[srcBase + t];
                                        curRaw[dstBase + t] = (int) (sum % mod);
                                    }
                                }
                                // tilde_h = eps * curRaw
                                dstH[dstBase] = 0;
                                System.arraycopy(curRaw, dstBase, dstH, dstBase + 1, L - 1);
                            }
                        });
                    } else {
                        // curRaw unchanged; copy eps * curRaw to dstH
                        IntStream.range(0, numChunks).parallel().forEach(c -> {
                            int start = c * chunkSize;
                            int end = Math.min(numStates, start + chunkSize);
                            for (int idx = start; idx < end; idx++) {
                                int dstBase = idx * L;
                                dstH[dstBase] = 0;
                                System.arraycopy(curRaw, dstBase, dstH, dstBase + 1, L - 1);
                            }
                        });
                    }
                }

                // lamRaw[p][q] = curRaw[0]
                System.arraycopy(curRaw, 0, lamRaw[p][q], 0, L);
                if ((p & 1) != 0 || (q & 1) != 0) {
                    for (int t = 0; t < L; t++) {
                        if (lamRaw[p][q][t] != 0) {
                            throw new AssertionError("Odd parity failed at p=" + p + " q=" + q + " t=" + t);
                        }
                    }
                }

                // Skip computing psi for the final targets if not needed downstream:
                // Only needed if (p < maxP) OR (q < MAX_Q)
                if (p == maxP && q == MAX_Q) {
                    continue;
                }

                // Collect nonzero earlier even-even eigenvalue terms
                List<int[]> convLams = new ArrayList<>();
                List<int[]> convPsis = new ArrayList<>();
                for (int u = 0; u <= p; u += 2) {
                    for (int v = 0; v <= q; v += 2) {
                        if ((u == 0 && v == 0) || (u == p && v == q)) continue;
                        int[] luv = lamRaw[u][v];
                        boolean nz = false;
                        for (int t = 0; t < L; t++) {
                            if (luv[t] != 0) { nz = true; break; }
                        }
                        if (nz) {
                            convLams.add(luv);
                            convPsis.add(psi[(p - u) * (MAX_Q + 1) + (q - v)]);
                        }
                    }
                }

                int[] outPsi = new int[stride];
                int nConv = convLams.size();
                int[][] lamsArr = convLams.toArray(new int[0][]);
                int[][] psisArr = convPsis.toArray(new int[0][]);

                IntStream.range(0, numChunks).parallel().forEach(c -> {
                    int start = Math.max(1, c * chunkSize);
                    int end = Math.min(numStates, (c + 1) * chunkSize);
                    int[] rhsBuf = new int[L];
                    for (int idx = start; idx < end; idx++) {
                        int base = idx * L;
                        int k = kArr[idx];
                        int[] wp = wPoly[k];
                        int[] gp = gPoly[k];

                        // rhsBuf = wp * curRaw[idx] - sum lams * psis[idx]
                        for (int t = 0; t < L; t++) {
                            long acc = 0;
                            for (int j = 0; j <= t; j++) {
                                acc += (long) wp[j] * curRaw[base + t - j];
                                if ((j & 7) == 7) acc %= mod;
                            }
                            long pos = acc % mod;

                            long sub = 0;
                            for (int m = 0; m < nConv; m++) {
                                int[] lv = lamsArr[m];
                                int[] pv = psisArr[m];
                                for (int j = 0; j <= t; j++) {
                                    sub += (long) lv[j] * pv[base + t - j];
                                    if ((j & 7) == 7) sub %= mod;
                                }
                                sub %= mod;
                            }
                            long val = pos - (sub % mod);
                            if (val < 0) val += mod;
                            rhsBuf[t] = (int) val;
                        }

                        // outPsi[idx] = rhsBuf * gp
                        for (int t = 0; t < L; t++) {
                            long acc = 0;
                            for (int j = 0; j <= t; j++) {
                                acc += (long) rhsBuf[j] * gp[t - j];
                                if ((j & 7) == 7) acc %= mod;
                            }
                            outPsi[base + t] = (int) (acc % mod);
                        }
                    }
                });
                psi[p * (MAX_Q + 1) + q] = outPsi;
            }
        }

        // tilde_A[m] = eps * lamRaw[2m][0] for m>=1, tilde_A[0] = 1
        // tilde_B[m] = eps * lamRaw[2m][2] for all m>=0
        int[][] tA = new int[maxM + 1][L];
        int[][] tB = new int[maxM + 1][L];
        int[][] tC = new int[maxM + 1][L];
        tA[0][0] = 1;
        for (int m = 1; m <= maxM; m++) {
            System.arraycopy(lamRaw[2 * m][0], 0, tA[m], 1, L - 1);
        }
        for (int m = 0; m <= maxM; m++) {
            System.arraycopy(lamRaw[2 * m][2], 0, tB[m], 1, L - 1);
        }

        for (int m = 0; m <= maxM; m++) {
            System.arraycopy(tB[m], 0, tC[m], 0, L);
            for (int j = 1; j <= m; j++) {
                int[] prod = polyMulMod(tA[j], tC[m - j], mod);
                for (int t = 0; t < L; t++) {
                    int val = tC[m][t] - prod[t];
                    if (val < 0) val += (int) mod;
                    tC[m][t] = val;
                }
            }
        }
        return tC;
    }

    // ---------------------- Complex Double Strip Solver ----------------------

    private static double[][] runStripComplex(int a, int maxM, double xr, double xi) {
        int n = 2 * a;
        int numStates = 1 << (n - 1);
        int maxP = 2 * maxM;
        List<Edge> edges = buildStripEdges(a);
        int edgeCount = edges.size();
        int[] kArr = buildHalfWeights(n);

        double[] xPowRe = new double[a + 1];
        double[] xPowIm = new double[a + 1];
        double[] gInvRe = new double[a + 1];
        double[] gInvIm = new double[a + 1];
        xPowRe[0] = 1.0;
        xPowIm[0] = 0.0;
        for (int k = 1; k <= a; k++) {
            double re = xPowRe[k - 1] * xr - xPowIm[k - 1] * xi;
            double im = xPowRe[k - 1] * xi + xPowIm[k - 1] * xr;
            xPowRe[k] = re;
            xPowIm[k] = im;
            double dr = 1.0 - re;
            double di = -im;
            double norm2 = dr * dr + di * di;
            if (norm2 < 1e-24) throw new IllegalStateException("Too close to pole k=" + k);
            gInvRe[k] = dr / norm2;
            gInvIm[k] = -di / norm2;
        }

        int stride = 2 * numStates;
        double[][] psi = new double[(maxP + 1) * (MAX_Q + 1)][];
        psi[0] = new double[stride];
        psi[0][0] = 1.0;

        double[][] lamRe = new double[maxP + 1][MAX_Q + 1];
        double[][] lamIm = new double[maxP + 1][MAX_Q + 1];
        lamRe[0][0] = 1.0;

        double[][][][] edgeH = new double[2][MAX_Q + 1][edgeCount][];
        for (int pb = 0; pb < 2; pb++) {
            for (int q = 0; q <= MAX_Q; q++) {
                for (int j = 0; j < edgeCount; j++) {
                    edgeH[pb][q][j] = new double[stride];
                }
            }
        }
        double[] cur = new double[stride];

        for (int p = 0; p <= maxP; p++) {
            int curP = p & 1;
            int prevP = curP ^ 1;
            for (int q = 0; q <= MAX_Q; q++) {
                if (p == 0 && q == 0) continue;
                Arrays.fill(cur, 0.0);
                for (int j = 0; j < edgeCount; j++) {
                    Edge e = edges.get(j);
                    double[] dstH = edgeH[curP][q][j];
                    if (p >= e.dy && q >= e.dz) {
                        int sp = e.dy == 1 ? prevP : curP;
                        int sq = q - e.dz;
                        double[] prevPsi = psi[(p - e.dy) * (MAX_Q + 1) + sq];
                        double[] prevH = (j == 0) ? null : edgeH[sp][sq][j - 1];
                        int em = e.emLow;
                        for (int idx = 0; idx < numStates; idx++) {
                            int src = (idx ^ em) << 1;
                            int dst = idx << 1;
                            if (prevH == null) {
                                cur[dst] += prevPsi[src];
                                cur[dst + 1] += prevPsi[src + 1];
                            } else {
                                cur[dst] += prevPsi[src] + prevH[src];
                                cur[dst + 1] += prevPsi[src + 1] + prevH[src + 1];
                            }
                        }
                    }
                    System.arraycopy(cur, 0, dstH, 0, stride);
                }
                lamRe[p][q] = cur[0];
                lamIm[p][q] = cur[1];

                if (p == maxP && q == MAX_Q) continue;

                List<double[]> convPsis = new ArrayList<>();
                List<Double> convRe = new ArrayList<>();
                List<Double> convIm = new ArrayList<>();
                for (int u = 0; u <= p; u += 2) {
                    for (int v = 0; v <= q; v += 2) {
                        if ((u == 0 && v == 0) || (u == p && v == q)) continue;
                        convRe.add(lamRe[u][v]);
                        convIm.add(lamIm[u][v]);
                        convPsis.add(psi[(p - u) * (MAX_Q + 1) + (q - v)]);
                    }
                }
                int nConv = convPsis.size();
                double[] outPsi = new double[stride];
                for (int idx = 1; idx < numStates; idx++) {
                    int k = kArr[idx];
                    double wr = xPowRe[k], wi = xPowIm[k];
                    double gr = gInvRe[k], gi = gInvIm[k];
                    int off = idx << 1;
                    double cr = cur[off], ci = cur[off + 1];
                    double rr = wr * cr - wi * ci;
                    double ri = wr * ci + wi * cr;
                    for (int m = 0; m < nConv; m++) {
                        double lr = convRe.get(m), li = convIm.get(m);
                        double[] pv = convPsis.get(m);
                        double pr = pv[off], pi = pv[off + 1];
                        rr -= lr * pr - li * pi;
                        ri -= lr * pi + li * pr;
                    }
                    outPsi[off] = rr * gr - ri * gi;
                    outPsi[off + 1] = rr * gi + ri * gr;
                }
                psi[p * (MAX_Q + 1) + q] = outPsi;
            }
        }

        double[] cRe = new double[maxM + 1];
        double[] cIm = new double[maxM + 1];
        for (int m = 0; m <= maxM; m++) {
            double vr = lamRe[2 * m][2];
            double vi = lamIm[2 * m][2];
            for (int j = 1; j <= m; j++) {
                double ar = lamRe[2 * j][0], ai = lamIm[2 * j][0];
                double pr = cRe[m - j], pi = cIm[m - j];
                vr -= ar * pr - ai * pi;
                vi -= ar * pi + ai * pr;
            }
            cRe[m] = vr;
            cIm[m] = vi;
        }
        return new double[][] { cRe, cIm };
    }

    // ---------------------- Reference Rational Formulas ----------------------

    private static long evalR41Mod(long x, long mod) {
        long[] num = {
            1, 223, 6066, 60733, 320918, 1052385, 2340714, 3713987, 4319658,
            3713987, 2340714, 1052385, 320918, 60733, 6066, 223, 1
        };
        long val = 0;
        for (int i = num.length - 1; i >= 0; i--) {
            val = (val * x + num[i]) % mod;
        }
        long d1 = modPow((1 - x + mod) % mod, 9, mod);
        long d2 = modPow((1 + x) % mod, 5, mod);
        long d3 = (1 + x + x * x) % mod;
        long den = d1 * d2 % mod * d3 % mod;
        return val * modInv(den, mod) % mod;
    }

    public static void main(String[] args) throws IOException {
        Path outPath = Path.of("scripts", "theoremA-verify", "r81_strip3d_results.json");
        if (!Files.isDirectory(outPath.getParent())) {
            throw new IOException("Run VerifyR81Strip3D from the repository root.");
        }
        long t0 = System.nanoTime();
        StringBuilder json = new StringBuilder();
        json.append("{\n");
        json.append("  \"method\": \"Direct 3D simple-cubic open strip transfer matrix (a x 2) in even Walsh basis\",\n");

        // 1. Sanity checks mod 65521 against archived scripts/resummation
        long P0 = 65521L;
        int[] xs41 = { 2, 7, 13 };
        long[] exp41 = { 32393L, 14224L, 937L };
        for (int idx = 0; idx < xs41.length; idx++) {
            long x = xs41[idx];
            int[] f4 = runStripScalarMod(4, 4, x, P0);
            int[] f5 = runStripScalarMod(5, 4, x, P0);
            long r41 = (f5[4] - f4[4] + P0) % P0;
            long ref = evalR41Mod(x, P0);
            if (r41 != exp41[idx] || r41 != ref) {
                throw new AssertionError("R41 sanity check failed at x=" + x + ": got " + r41 + " expected " + exp41[idx]);
            }
        }
        int[] f6 = runStripScalarMod(6, 6, 2L, P0);
        int[] f7 = runStripScalarMod(7, 6, 2L, P0);
        long r61_2 = (f7[6] - f6[6] + P0) % P0;
        if (r61_2 != 1367L) {
            throw new AssertionError("R61(2) sanity check failed: got " + r61_2 + " expected 1367");
        }
        System.out.printf(Locale.ROOT, "[Sanity] R41(2,7,13) & R61(2)=1367 mod 65521 PASSED (%.2fs)%n",
                (System.nanoTime() - t0) / 1e9);

        // 2. Exact Multi-Prime Laurent Series Verification at x = i mod p (3 primes, p = 1 mod 4)
        long[] primes = { 998244353L, 1000000009L, 1004535809L };
        json.append("  \"laurent_mod_primes\": [\n");

        for (int pi = 0; pi < primes.length; pi++) {
            long p = primes[pi];
            if (!BigInteger.valueOf(p).isProbablePrime(50) || (p % 4) != 1) {
                throw new AssertionError("Invalid prime " + p);
            }
            // Find g such that g^((p-1)/2) = p-1, then i_p = g^((p-1)/4) mod p
            long i_p = 0;
            for (long g = 2; g < 100; g++) {
                long cand = modPow(g, (p - 1) / 4, p);
                if ((cand * cand) % p == p - 1) {
                    i_p = cand;
                    break;
                }
            }
            if ((i_p * i_p) % p != p - 1) throw new AssertionError("Failed to find i mod " + p);

            long tp0 = System.nanoTime();
            int[][] c7 = runStripLaurentMod(7, 7, i_p, p);
            int[][] c8 = runStripLaurentMod(8, 8, i_p, p);
            int[][] c9 = runStripLaurentMod(9, 8, i_p, p);
            double elapsedP = (System.nanoTime() - tp0) / 1e9;

            // Check strip stabilization for m = 0..7 and regularity at x = i
            for (int m = 0; m <= 7; m++) {
                int expOff = 2 * m + 2;
                for (int t = 0; t < L; t++) {
                    long d87 = (c8[m][t] - c7[m][t] + p) % p;
                    long d98 = (c9[m][t] - c8[m][t] + p) % p;
                    if (t < expOff) {
                        if (d87 != 0 || d98 != 0) {
                            throw new AssertionError("Unexpected pole at m=" + m + " eps^" + (t - expOff) + " mod " + p);
                        }
                    } else if (m <= 7 && d87 != d98) {
                        throw new AssertionError("Strip difference did not stabilize at m=" + m + " t=" + t + " mod " + p);
                    }
                }
            }

            // Check R_{8,1}(i + eps): eps^{18} * R_{8,1}(i + eps)
            // t=0..16 correspond to eps^{-18}..eps^{-2}; MUST ALL BE ZERO (simple pole!)
            for (int t = 0; t <= 16; t++) {
                long d98 = (c9[8][t] - c8[8][t] + p) % p;
                if (d98 != 0) {
                    throw new AssertionError("Higher-order pole at eps^" + (t - 18) + " for R81 mod " + p + ": " + d98);
                }
            }
            long actualRes = (c9[8][17] - c8[8][17] + p) % p;
            long expectedRes = (p - i_p) * modInv(8L, p) % p; // -i/8 mod p
            if (actualRes != expectedRes) {
                throw new AssertionError("Residue mismatch mod " + p + ": actual=" + actualRes + " expected=" + expectedRes);
            }
            // Check normalized limit: lim_{x->i} (1 - x^4) R81(x) = -4 i^3 Res = 4 i Res = 1/2
            long normLim = 4L * i_p % p * actualRes % p;
            long expectedNormLim = modInv(2L, p);
            if (normLim != expectedNormLim) {
                throw new AssertionError("Normalized limit mismatch mod " + p);
            }

            // Record the regular constant term at the same finite-field root.
            long[] r8_eps0 = { (c9[8][18] - c8[8][18] + p) % p };
            System.out.printf(Locale.ROOT,
                    "[Laurent p=%d] i_p=%d | R_{0..7,1} poles=NONE | R_{8,1} Res=-i/8=%d EXACT | normLim=1/2=%d | (%.2fs)%n",
                    p, i_p, actualRes, normLim, elapsedP);

            json.append(String.format(Locale.ROOT,
                    "    {\"prime\": %d, \"i_mod_p\": %d, \"R0_to_R7_regular_at_i\": true, \"R81_double_or_higher_pole_zero\": true, " +
                    "\"R81_residue_mod_p\": %d, \"expected_minus_i_over_8_mod_p\": %d, \"normalized_limit_1_minus_x4_R81\": %d, " +
                    "\"expected_half_mod_p\": %d, \"R81_reg_const_coeff_mod_p\": %d, \"elapsed_sec\": %.3f}%s\n",
                    p, i_p, actualRes, expectedRes, normLim, expectedNormLim, r8_eps0[0], elapsedP,
                    (pi + 1 < primes.length ? "," : "")));
        }
        json.append("  ],\n");

        // 3. Real benchmark at x = 0.25 for cross-checking against 2D finite-lattice solver
        double[][] real8 = runStripComplex(8, 8, 0.25, 0.0);
        double[][] real9 = runStripComplex(9, 8, 0.25, 0.0);
        json.append("  \"real_x025_benchmark\": [");
        for (int m = 0; m <= 8; m++) {
            double val = real9[0][m] - real8[0][m];
            System.out.printf(Locale.ROOT, "  x=0.25  R_{%d,1} = %.15e%n", m, val);
            json.append(String.format(Locale.ROOT, "%.17g%s", val, (m < 8 ? ", " : "")));
        }
        json.append("],\n");

        // 4. Direct Complex Cauchy Contour Integrals around x = i
        double[] radii = { 0.05, 0.03, 0.02 };
        int numPts = 8;
        json.append("  \"complex_cauchy_contours\": [\n");
        for (int ri = 0; ri < radii.length; ri++) {
            double rho = radii[ri];
            long tc0 = System.nanoTime();
            double[][][] vals = new double[numPts][][];
            for (int j = 0; j < numPts; j++) {
                double theta = 2.0 * Math.PI * j / numPts;
                double xr = rho * Math.cos(theta);
                double xi = 1.0 + rho * Math.sin(theta);
                double[][] s8 = runStripComplex(8, 8, xr, xi);
                double[][] s9 = runStripComplex(9, 8, xr, xi);
                double[] dr = new double[9];
                double[] di = new double[9];
                for (int m = 0; m <= 8; m++) {
                    dr[m] = s9[0][m] - s8[0][m];
                    di[m] = s9[1][m] - s8[1][m];
                }
                vals[j] = new double[][] { dr, di };
            }

            double[] cauchyRe = new double[9];
            double[] cauchyIm = new double[9];
            for (int m = 0; m <= 8; m++) {
                double sumR = 0.0, sumI = 0.0;
                for (int j = 0; j < numPts; j++) {
                    double theta = 2.0 * Math.PI * j / numPts;
                    double dzR = rho * Math.cos(theta);
                    double dzI = rho * Math.sin(theta);
                    double fr = vals[j][0][m], fi = vals[j][1][m];
                    sumR += fr * dzR - fi * dzI;
                    sumI += fr * dzI + fi * dzR;
                }
                cauchyRe[m] = sumR / numPts;
                cauchyIm[m] = sumI / numPts;
            }
            double dtC = (System.nanoTime() - tc0) / 1e9;
            System.out.printf(Locale.ROOT,
                    "[Complex Cauchy rho=%.3f] R71=(%.3e %+.3ei) | R81=(%.10f %+.10fi) [exact: 0 - 0.125i] (%.2fs)%n",
                    rho, cauchyRe[7], cauchyIm[7], cauchyRe[8], cauchyIm[8], dtC);
            json.append(String.format(Locale.ROOT,
                    "    {\"radius\": %.3f, \"points\": %d, \"R61_residue_abs\": %.6e, \"R71_residue_abs\": %.6e, " +
                    "\"R81_residue_re\": %.12f, \"R81_residue_im\": %.12f, \"elapsed_sec\": %.3f}%s\n",
                    rho, numPts, Math.hypot(cauchyRe[6], cauchyIm[6]), Math.hypot(cauchyRe[7], cauchyIm[7]),
                    cauchyRe[8], cauchyIm[8], dtC, (ri + 1 < radii.length ? "," : "")));
        }
        json.append("  ],\n");

        double totalSec = (System.nanoTime() - t0) / 1e9;
        json.append(String.format(Locale.ROOT, "  \"total_elapsed_sec\": %.3f\n}\n", totalSec));
        Files.writeString(outPath, json.toString(), StandardCharsets.UTF_8);
        System.out.printf(Locale.ROOT, "DONE VerifyR81Strip3D in %.2fs -> %s%n", totalSec, outPath);
    }
}
