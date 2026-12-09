import java.io.IOException;
import java.math.BigInteger;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Locale;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import java.util.stream.IntStream;

/**
 * Cross-validation of the fixed-n=1 overlap susceptibility chi_ov(x, y) = 1 + 2 B(x, y)
 * against published physics benchmarks:
 *   - Check A:  Exact x <-> y symmetry B_{a,b} == B_{b,a} for 0 <= a, b <= 8.
 *   - Check B:  Exact agreement with archived R_{0..4,1} rational formulas up to v^17.
 *   - Check C:  Exact agreement with Oitmaa-Enting (1975, identical isotropic layers) through v^6,
 *               exact Z verification through v^9 from archived R_{0..4,1}, and 3-prime CRT signed
 *               integer representatives for v^10..v^17.
 *   - Check D:  Isotropic critical point v_c = 3 - 2*sqrt(2), gamma_P = 3/2, and biased Pade
 *               comparison against Delfino-Grinza (2004, Table 5) amplitude 0.0383711...
 *   - Check E1: 9-term 3D open-strip evaluation of R_{0..8,1}(x_c) at K_2 = K_1 / 10
 *               (Wiseman-Domany 1995 pure anisotropic control C_0), free-pole & fixed-y_c Pade.
 *   - Check E2: 13-term 2D open-strip (W=13 minus W=12, rMax=160 & 224) diagnostic at K_2 = K_1 / 10,
 *               cross-checking 3D vs 2D on m=0..8 and computing [3/3]..[6/5] Pade tables.
 */
public final class VerifyLiteratureBenchmarks {

    private static final int L = 18; // v^0 .. v^17
    private static final int MAX_M = 8;
    private static final int MAX_P = 2 * MAX_M; // 16
    private static final int MAX_Q = 2;

    private static Path resolveRepoRoot() throws IOException {
        if (Files.isDirectory(Path.of("scripts", "theoremA-verify"))) {
            return Path.of(".");
        }
        throw new IOException("Run VerifyLiteratureBenchmarks from the repository root.");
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

    // ---------------------- Modular Series 3D Strip Solver at x = v ----------------------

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

    /**
     * Computes c[m][0..L-1] = [y^m z^1] log lambda_0^{(a)}(v, y, z) mod (v^L, mod)
     * for m = 0..maxM on an a x 2 simple-cubic open strip at x = v.
     */
    private static int[][] runStripSeriesMod(int a, int maxM, long mod) {
        int n = 2 * a;
        int numStates = 1 << (n - 1);
        int maxP = 2 * maxM;
        List<Edge> edges = buildStripEdges(a);
        int edgeCount = edges.size();
        int[] kArr = buildHalfWeights(n);

        int stride = numStates * L;
        int[][] psi = new int[(maxP + 1) * (MAX_Q + 1)][];
        psi[0] = new int[stride];
        psi[0][0] = 1; // state 0, v^0 = 1

        int[][][] lam = new int[maxP + 1][MAX_Q + 1][L];
        lam[0][0][0] = 1;

        int[][][][] edgeH = new int[2][MAX_Q + 1][edgeCount][];
        for (int pb = 0; pb < 2; pb++) {
            for (int q = 0; q <= MAX_Q; q++) {
                for (int j = 0; j < edgeCount; j++) {
                    edgeH[pb][q][j] = new int[stride];
                }
            }
        }
        int[] cur = new int[stride];
        int chunks = Math.max(1, Math.min(16, numStates / 2048));
        int modInt = (int) mod;

        for (int p = 0; p <= maxP; p++) {
            int curP = p & 1;
            int prevP = curP ^ 1;
            for (int q = 0; q <= MAX_Q; q++) {
                if (p == 0 && q == 0) continue;
                Arrays.fill(cur, 0);

                for (int j = 0; j < edgeCount; j++) {
                    Edge e = edges.get(j);
                    int[] dstH = edgeH[curP][q][j];
                    if (p >= e.dy && q >= e.dz) {
                        int sp = e.dy == 1 ? prevP : curP;
                        int sq = q - e.dz;
                        int[] prevPsi = psi[(p - e.dy) * (MAX_Q + 1) + sq];
                        int[] prevH = (j == 0) ? null : edgeH[sp][sq][j - 1];
                        int em = e.emLow;
                        IntStream.range(0, chunks).parallel().forEach(ch -> {
                            int lo = (int) ((long) ch * numStates / chunks);
                            int hi = (int) ((long) (ch + 1) * numStates / chunks);
                            for (int idx = lo; idx < hi; idx++) {
                                int srcOff = (idx ^ em) * L;
                                int dstOff = idx * L;
                                if (prevH == null) {
                                    for (int t = 0; t < L; t++) {
                                        int s = cur[dstOff + t] + prevPsi[srcOff + t];
                                        if (s >= modInt) s -= modInt;
                                        cur[dstOff + t] = s;
                                    }
                                } else {
                                    for (int t = 0; t < L; t++) {
                                        int s = cur[dstOff + t] + prevPsi[srcOff + t];
                                        if (s >= modInt) s -= modInt;
                                        s += prevH[srcOff + t];
                                        if (s >= modInt) s -= modInt;
                                        cur[dstOff + t] = s;
                                    }
                                }
                            }
                        });
                    }
                    System.arraycopy(cur, 0, dstH, 0, stride);
                }

                // Eigenvalue term at state 0
                System.arraycopy(cur, 0, lam[p][q], 0, L);
                if ((p & 1) != 0 || (q & 1) != 0) {
                    for (int t = 0; t < L; t++) {
                        if (lam[p][q][t] != 0) {
                            throw new AssertionError("Parity violation at p=" + p + " q=" + q + " t=" + t);
                        }
                    }
                }

                if (p == maxP && q == MAX_Q) continue;

                // Gather non-trivial convolution pairs (u, v)
                List<int[]> convLams = new ArrayList<>();
                List<int[]> convPsis = new ArrayList<>();
                for (int u = 0; u <= p; u += 2) {
                    for (int v = 0; v <= q; v += 2) {
                        if ((u == 0 && v == 0) || (u == p && v == q)) continue;
                        int[] lu = lam[u][v];
                        boolean nz = false;
                        for (int t = 0; t < L; t++) {
                            if (lu[t] != 0) {
                                nz = true;
                                break;
                            }
                        }
                        if (nz) {
                            convLams.add(lu);
                            convPsis.add(psi[(p - u) * (MAX_Q + 1) + (q - v)]);
                        }
                    }
                }
                int nConv = convLams.size();
                int[][] cLams = convLams.toArray(new int[0][]);
                int[][] cPsis = convPsis.toArray(new int[0][]);

                int[] outPsi = new int[stride];
                IntStream.range(0, chunks).parallel().forEach(ch -> {
                    int lo = Math.max(1, (int) ((long) ch * numStates / chunks));
                    int hi = (int) ((long) (ch + 1) * numStates / chunks);
                    int[] rhs = new int[L];
                    for (int idx = lo; idx < hi; idx++) {
                        int k = kArr[idx];
                        int off = idx * L;
                        // rhs = v^k * cur[idx] - sum lam * psi
                        for (int t = 0; t < L; t++) {
                            long val = (t >= k) ? cur[off + t - k] : 0L;
                            for (int c = 0; c < nConv; c++) {
                                int[] lu = cLams[c];
                                int[] pv = cPsis[c];
                                long sub = 0;
                                for (int j = 0; j <= t; j++) {
                                    sub += (long) lu[j] * pv[off + t - j];
                                    if ((j & 7) == 7) sub %= mod;
                                }
                                val -= (sub % mod);
                            }
                            val %= mod;
                            if (val < 0) val += mod;
                            rhs[t] = (int) val;
                        }
                        // Divide by (1 - v^k): out[t] = rhs[t] + (t >= k ? out[t - k] : 0)
                        for (int t = 0; t < L; t++) {
                            int v = rhs[t];
                            if (t >= k) {
                                v += outPsi[off + t - k];
                                if (v >= modInt) v -= modInt;
                            }
                            outPsi[off + t] = v;
                        }
                    }
                });
                psi[p * (MAX_Q + 1) + q] = outPsi;
            }
        }

        // Extract [y^m z^1] log lambda_0:
        // lambda_{2m, 2} = sum_{j=0}^m lambda_{2j, 0} * c[m - j]
        int[][] c = new int[maxM + 1][L];
        for (int m = 0; m <= maxM; m++) {
            int[] val = Arrays.copyOf(lam[2 * m][2], L);
            for (int j = 1; j <= m; j++) {
                int[] prod = polyMulMod(lam[2 * j][0], c[m - j], mod);
                for (int t = 0; t < L; t++) {
                    int diff = val[t] - prod[t];
                    if (diff < 0) diff += modInt;
                    val[t] = diff;
                }
            }
            c[m] = val;
        }
        return c;
    }

    // ---------------------- Real-Valued 3D Strip Solver ----------------------

    private static double[] runStripReal(int a, int maxM, double x) {
        int n = 2 * a;
        int numStates = 1 << (n - 1);
        int maxP = 2 * maxM;
        List<Edge> edges = buildStripEdges(a);
        int edgeCount = edges.size();
        int[] kArr = buildHalfWeights(n);

        double[] xPow = new double[a + 1];
        double[] gInv = new double[a + 1];
        xPow[0] = 1.0;
        for (int k = 1; k <= a; k++) {
            xPow[k] = xPow[k - 1] * x;
            gInv[k] = 1.0 / (1.0 - xPow[k]);
        }

        double[][] psi = new double[(maxP + 1) * (MAX_Q + 1)][];
        psi[0] = new double[numStates];
        psi[0][0] = 1.0;

        double[][] lam = new double[maxP + 1][MAX_Q + 1];
        lam[0][0] = 1.0;

        double[][][][] edgeH = new double[2][MAX_Q + 1][edgeCount][];
        for (int pb = 0; pb < 2; pb++) {
            for (int q = 0; q <= MAX_Q; q++) {
                for (int j = 0; j < edgeCount; j++) {
                    edgeH[pb][q][j] = new double[numStates];
                }
            }
        }
        double[] cur = new double[numStates];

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
                        if (prevH == null) {
                            for (int idx = 0; idx < numStates; idx++) {
                                cur[idx] += prevPsi[idx ^ em];
                            }
                        } else {
                            for (int idx = 0; idx < numStates; idx++) {
                                int src = idx ^ em;
                                cur[idx] += prevPsi[src] + prevH[src];
                            }
                        }
                    }
                    System.arraycopy(cur, 0, dstH, 0, numStates);
                }
                lam[p][q] = cur[0];
                if (p == maxP && q == MAX_Q) continue;

                List<double[]> convPsis = new ArrayList<>();
                List<Double> convLams = new ArrayList<>();
                for (int u = 0; u <= p; u += 2) {
                    for (int v = 0; v <= q; v += 2) {
                        if ((u == 0 && v == 0) || (u == p && v == q)) continue;
                        convLams.add(lam[u][v]);
                        convPsis.add(psi[(p - u) * (MAX_Q + 1) + (q - v)]);
                    }
                }
                int nConv = convPsis.size();
                double[] outPsi = new double[numStates];
                for (int idx = 1; idx < numStates; idx++) {
                    int k = kArr[idx];
                    double r = xPow[k] * cur[idx];
                    for (int c = 0; c < nConv; c++) {
                        r -= convLams.get(c) * convPsis.get(c)[idx];
                    }
                    outPsi[idx] = r * gInv[k];
                }
                psi[p * (MAX_Q + 1) + q] = outPsi;
            }
        }

        double[] c = new double[maxM + 1];
        for (int m = 0; m <= maxM; m++) {
            double v = lam[2 * m][2];
            for (int j = 1; j <= m; j++) {
                v -= lam[2 * j][0] * c[m - j];
            }
            c[m] = v;
        }
        return c;
    }

    // ---------------------- Real-Valued 2D Open-Strip Solver (W = maxM+1 minus maxM) ----------------------

    private static final class StripRealData {
        final int W;
        final int maxU;
        final int numStates;
        final int halfB;
        final double[][][][] cVal; // [b][a][r][u]

        StripRealData(int W, int maxU, int rMax, double t, double x) {
            this.W = W;
            this.maxU = maxU;
            this.numStates = 1 << (W - 1);
            this.halfB = (W - 1) / 2;
            int lowMask = numStates - 1;

            int[] edgeMasks = new int[W - 1];
            for (int j = 0; j < W - 1; j++) edgeMasks[j] = ((1 << j) | (1 << (j + 1))) & lowMask;

            int[] bitHalfEven = new int[numStates];
            int[] bitOdd = new int[numStates];
            for (int idx = 0; idx < numStates; idx++) {
                int bc = Integer.bitCount(idx);
                bitHalfEven[idx] = (bc + (bc & 1)) >>> 1;
                bitOdd[idx] = bc + (1 ^ (bc & 1));
            }

            int maxHalf = (W + 1) / 2;
            double[] xPow = new double[maxHalf + 1];
            double[] gInv = new double[maxHalf + 1];
            xPow[0] = 1.0;
            for (int k = 1; k <= maxHalf; k++) {
                xPow[k] = xPow[k - 1] * x;
                gInv[k] = 1.0 / (1.0 - xPow[k]);
            }

            double[] tPow = new double[W + 1];
            tPow[0] = 1.0;
            for (int k = 1; k <= W; k++) tPow[k] = tPow[k - 1] * t;

            double[][] psiR = new double[maxU + 1][numStates];
            psiR[0][0] = 1.0;
            double[] lam = new double[maxU + 1];
            lam[0] = 1.0;

            double[][] edgeH = new double[W - 1][numStates];
            double[] cur = new double[numStates];

            for (int u = 1; u <= maxU; u++) {
                Arrays.fill(cur, 0.0);
                double[][] nxt = new double[W - 1][numStates];
                for (int j = 0; j < W - 1; j++) {
                    int em = edgeMasks[j];
                    double[] pH = (j == 0) ? null : edgeH[j - 1];
                    double[] pP = psiR[u - 1];
                    if (pH == null) {
                        for (int idx = 0; idx < numStates; idx++) {
                            cur[idx] += pP[idx ^ em];
                            nxt[j][idx] = cur[idx];
                        }
                    } else {
                        for (int idx = 0; idx < numStates; idx++) {
                            int src = idx ^ em;
                            cur[idx] += pP[src] + pH[src];
                            nxt[j][idx] = cur[idx];
                        }
                    }
                }
                edgeH = nxt;
                lam[u] = cur[0];
                for (int idx = 1; idx < numStates; idx++) {
                    int k = bitHalfEven[idx];
                    double r = xPow[k] * cur[idx];
                    for (int v = 2; v < u; v += 2) {
                        r -= lam[v] * psiR[u - v][idx];
                    }
                    psiR[u][idx] = r * gInv[k];
                }
            }

            // mu = lam(u)^{-1}
            double[] mu = new double[maxU + 1];
            mu[0] = 1.0;
            for (int u = 1; u <= maxU; u++) {
                double s = 0.0;
                for (int v = 2; v <= u; v += 2) s -= lam[v] * mu[u - v];
                mu[u] = s;
            }

            // V_W psiR
            double[][] vP = new double[maxU + 1][numStates];
            for (int u = 0; u <= maxU; u++) System.arraycopy(psiR[u], 0, vP[u], 0, numStates);
            for (int j = 0; j < W - 1; j++) {
                int em = edgeMasks[j];
                for (int u = maxU; u >= 1; u--) {
                    for (int idx = 0; idx < numStates; idx++) {
                        vP[u][idx] += vP[u - 1][idx ^ em];
                    }
                }
            }

            double[] norm = new double[maxU + 1];
            for (int u1 = 0; u1 <= maxU; u1++) {
                for (int u2 = 0; u1 + u2 <= maxU; u2++) {
                    double s = 0.0;
                    for (int idx = 0; idx < numStates; idx++) s += psiR[u1][idx] * vP[u2][idx];
                    norm[u1 + u2] += s;
                }
            }
            double[] normInv = new double[maxU + 1];
            normInv[0] = 1.0;
            for (int u = 1; u <= maxU; u++) {
                double s = 0.0;
                for (int v = 1; v <= u; v++) s -= norm[v] * normInv[u - v];
                normInv[u] = s;
            }

            double[][] mPow = new double[rMax + 1][maxU + 1];
            mPow[0] = normInv;
            for (int r = 1; r <= rMax; r++) {
                for (int u1 = 0; u1 <= maxU; u1++) {
                    for (int u2 = 0; u1 + u2 <= maxU; u2++) {
                        mPow[r][u1 + u2] += mPow[r - 1][u1] * mu[u2];
                    }
                }
            }

            int[] sigmaLow = new int[W];
            for (int a = 0; a < W; a++) sigmaLow[a] = (1 << a) & lowMask;

            boolean[][] needed = new boolean[halfB + 1][W];
            for (int s = 0; s <= W - 1; s++) {
                for (int a = 0; a <= W - 1 - s; a++) {
                    if (a <= halfB) needed[a][a + s] = true;
                    else needed[W - 1 - a][W - 1 - (a + s)] = true;
                }
            }
            int[][] targetsOfB = new int[halfB + 1][];
            for (int b = 0; b <= halfB; b++) {
                List<Integer> tl = new ArrayList<>();
                for (int a = 0; a < W; a++) if (needed[b][a]) tl.add(a);
                targetsOfB[b] = tl.stream().mapToInt(Integer::intValue).toArray();
            }

            this.cVal = new double[halfB + 1][W][rMax + 1][maxU + 1];

            IntStream.rangeClosed(0, halfB).parallel().forEach(b -> {
                int sLowB = sigmaLow[b];
                int[] targets = targetsOfB[b];
                double[][] vec = new double[maxU + 1][numStates];
                for (int u = 0; u <= maxU; u++) {
                    for (int idx = 0; idx < numStates; idx++) {
                        vec[u][idx] = psiR[u][idx ^ sLowB];
                    }
                }
                for (int r = 0; r <= rMax; r++) {
                    for (int j = 0; j < W - 1; j++) {
                        int em = edgeMasks[j];
                        for (int u = maxU; u >= 1; u--) {
                            for (int idx = 0; idx < numStates; idx++) {
                                vec[u][idx] += vec[u - 1][idx ^ em];
                            }
                        }
                    }
                    double[][] raw = new double[W][maxU + 1];
                    for (int u1 = 0; u1 <= maxU; u1++) {
                        for (int u2 = 0; u1 + u2 <= maxU; u2++) {
                            for (int a : targets) {
                                int sLowA = sigmaLow[a];
                                double s = 0.0;
                                for (int idx = 0; idx < numStates; idx++) {
                                    s += psiR[u1][idx ^ sLowA] * vec[u2][idx];
                                }
                                raw[a][u1 + u2] += s;
                            }
                        }
                    }
                    for (int a : targets) {
                        double[] dst = cVal[b][a][r];
                        for (int u1 = 0; u1 <= maxU; u1++) {
                            for (int u2 = 0; u1 + u2 <= maxU; u2++) {
                                dst[u1 + u2] += mPow[r][u1] * raw[a][u2];
                            }
                        }
                    }
                    if (r < rMax) {
                        for (int u = 0; u <= maxU; u++) {
                            for (int idx = 0; idx < numStates; idx++) {
                                vec[u][idx] *= tPow[bitOdd[idx]];
                            }
                        }
                    }
                }
            });
        }

        void addScaledCorr(int a, int b, int r, double scale, double[] out, int maxUOut) {
            int bi = b <= halfB ? b : W - 1 - b;
            int ai = b <= halfB ? a : W - 1 - a;
            double[] src = cVal[bi][ai][r];
            for (int u = 0; u <= maxUOut; u++) out[u] += scale * src[u];
        }
    }

    private static double[] evalStrip2DReal(double t, double x, int maxM, int rMax) {
        int maxU = 2 * maxM;
        StripRealData dHi = new StripRealData(maxM + 1, maxU, rMax, t, x);
        StripRealData dLo = new StripRealData(maxM, maxU, rMax, t, x);

        double[] sum = new double[maxM + 1];
        double[] c = new double[maxU + 1];
        for (int r = 0; r <= rMax; r++) {
            for (int s = 0; s <= maxM; s++) {
                if (r == 0 && s == 0) continue;
                int uLim = maxU - s;
                Arrays.fill(c, 0, uLim + 1, 0.0);
                for (int a = 0; a <= maxM - s; a++) dHi.addScaledCorr(a + s, a, r, 1.0, c, uLim);
                for (int a = 0; a <= maxM - 1 - s; a++) dLo.addScaledCorr(a + s, a, r, -1.0, c, uLim);
                double mult = (r == 0 || s == 0) ? 1.0 : 2.0;
                for (int m = s; m <= maxM; m++) {
                    int deg = 2 * m;
                    double p = 0.0;
                    for (int d = s; d <= deg - s; d++) {
                        p += c[d] * c[deg - d];
                    }
                    sum[m] += mult * p;
                }
            }
        }
        return sum;
    }

    private static double computeFixedCriticalPade(double[] dlogS, int degL, int degM) {
        // H(s) = (1 - s) D(s), where H(1) = gamma_P when D(s) ~ gamma_P / (1 - s)
        double[] h = new double[dlogS.length];
        h[0] = dlogS[0];
        for (int k = 1; k < dlogS.length; k++) {
            h[k] = dlogS[k] - dlogS[k - 1];
        }
        PadeApprox pa = buildPade(h, degL, degM);
        return (pa == null) ? Double.NaN : pa.eval(1.0);
    }

    // ---------------------- CRT & Archived Rational Series Helpers ----------------------

    private static BigInteger crtSigned(long[] residues, long[] primes) {
        BigInteger m = BigInteger.ONE;
        BigInteger x = BigInteger.ZERO;
        for (int i = 0; i < primes.length; i++) {
            BigInteger p = BigInteger.valueOf(primes[i]);
            BigInteger r = BigInteger.valueOf(residues[i]);
            BigInteger inv = m.modInverse(p);
            BigInteger k = r.subtract(x.mod(p)).mod(p).multiply(inv).mod(p);
            x = x.add(m.multiply(k));
            m = m.multiply(p);
        }
        BigInteger half = m.shiftRight(1);
        if (x.compareTo(half) > 0) {
            x = x.subtract(m);
        }
        return x;
    }

    private static final class RationalSpec {
        final BigInteger[] num;
        final int pow1MinusX;
        final int pow1PlusX;
        final int pow1PlusXPlusX2;

        RationalSpec(BigInteger[] num, int pow1MinusX, int pow1PlusX, int pow1PlusXPlusX2) {
            this.num = num;
            this.pow1MinusX = pow1MinusX;
            this.pow1PlusX = pow1PlusX;
            this.pow1PlusXPlusX2 = pow1PlusXPlusX2;
        }

        BigInteger[] expand(int len) {
            BigInteger[] s = new BigInteger[len];
            Arrays.fill(s, BigInteger.ZERO);
            for (int i = 0; i < Math.min(len, num.length); i++) {
                s[i] = num[i];
            }
            for (int p = 0; p < pow1MinusX; p++) {
                for (int i = 1; i < len; i++) {
                    s[i] = s[i].add(s[i - 1]);
                }
            }
            for (int p = 0; p < pow1PlusX; p++) {
                for (int i = 1; i < len; i++) {
                    s[i] = s[i].subtract(s[i - 1]);
                }
            }
            for (int p = 0; p < pow1PlusXPlusX2; p++) {
                for (int i = 1; i < len; i++) {
                    BigInteger v = s[i].subtract(s[i - 1]);
                    if (i >= 2) v = v.subtract(s[i - 2]);
                    s[i] = v;
                }
            }
            return s;
        }
    }

    private static RationalSpec parseArchivedRational(Path jsonPath, String key) throws IOException {
        String text = Files.readString(jsonPath, StandardCharsets.UTF_8);
        int keyIdx = text.indexOf("\"" + key + "\"");
        if (keyIdx < 0) throw new IOException("Key " + key + " not found in " + jsonPath);
        String sub = text.substring(keyIdx);

        Matcher mNum = Pattern.compile("\"numerator_ascending\"\\s*:\\s*\\[(.*?)\\]", Pattern.DOTALL).matcher(sub);
        if (!mNum.find()) throw new IOException("numerator_ascending not found for " + key);
        Matcher mTok = Pattern.compile("\"([^\"]+)\"").matcher(mNum.group(1));
        List<BigInteger> nums = new ArrayList<>();
        while (mTok.find()) {
            nums.add(new BigInteger(mTok.group(1).trim()));
        }

        Matcher mDen = Pattern.compile("\"denominator_factors\"\\s*:\\s*\\{(.*?)\\}", Pattern.DOTALL).matcher(sub);
        if (!mDen.find()) throw new IOException("denominator_factors not found for " + key);
        String denBlock = mDen.group(1);

        int p1m = extractIntFactor(denBlock, "1-x");
        int p1p = extractIntFactor(denBlock, "1+x");
        int p3 = extractIntFactor(denBlock, "1+x+x^2");
        return new RationalSpec(nums.toArray(new BigInteger[0]), p1m, p1p, p3);
    }

    private static int extractIntFactor(String block, String name) {
        Matcher m = Pattern.compile("\"" + Pattern.quote(name) + "\"\\s*:\\s*(\\d+)").matcher(block);
        return m.find() ? Integer.parseInt(m.group(1)) : 0;
    }

    // ---------------------- Linear Algebra, Pade & Root Finding ----------------------

    private static double[] solveLinear(double[][] A, double[] b) {
        int n = b.length;
        double[][] M = new double[n][n + 1];
        for (int i = 0; i < n; i++) {
            System.arraycopy(A[i], 0, M[i], 0, n);
            M[i][n] = b[i];
        }
        for (int col = 0; col < n; col++) {
            int piv = col;
            double best = Math.abs(M[col][col]);
            for (int row = col + 1; row < n; row++) {
                double v = Math.abs(M[row][col]);
                if (v > best) {
                    best = v;
                    piv = row;
                }
            }
            if (best < 1e-15) return null;
            if (piv != col) {
                double[] tmp = M[col];
                M[col] = M[piv];
                M[piv] = tmp;
            }
            double diag = M[col][col];
            for (int row = col + 1; row < n; row++) {
                double f = M[row][col] / diag;
                for (int j = col; j <= n; j++) {
                    M[row][j] -= f * M[col][j];
                }
            }
        }
        double[] x = new double[n];
        for (int i = n - 1; i >= 0; i--) {
            double s = M[i][n];
            for (int j = i + 1; j < n; j++) {
                s -= M[i][j] * x[j];
            }
            x[i] = s / M[i][i];
        }
        return x;
    }

    private static final class PadeApprox {
        final double[] p; // length L+1
        final double[] q; // length M+1, q[0]=1

        PadeApprox(double[] p, double[] q) {
            this.p = p;
            this.q = q;
        }

        double evalP(double u) {
            double v = 0.0;
            for (int i = p.length - 1; i >= 0; i--) v = v * u + p[i];
            return v;
        }

        double evalQ(double u) {
            double v = 0.0;
            for (int i = q.length - 1; i >= 0; i--) v = v * u + q[i];
            return v;
        }

        double evalQPrime(double u) {
            double v = 0.0;
            for (int i = q.length - 1; i >= 1; i--) v = v * u + i * q[i];
            return v;
        }

        double eval(double u) {
            return evalP(u) / evalQ(u);
        }
    }

    private static PadeApprox buildPade(double[] c, int degL, int degM) {
        // Compute [degL / degM] Pade approximant of sum c[k] u^k
        double[][] A = new double[degM][degM];
        double[] b = new double[degM];
        for (int i = 0; i < degM; i++) {
            int rowIdx = degL + 1 + i;
            b[i] = -c[rowIdx];
            for (int j = 0; j < degM; j++) {
                int idx = rowIdx - (j + 1);
                A[i][j] = (idx >= 0) ? c[idx] : 0.0;
            }
        }
        double[] qTail = solveLinear(A, b);
        if (qTail == null) return null;
        double[] q = new double[degM + 1];
        q[0] = 1.0;
        System.arraycopy(qTail, 0, q, 1, degM);

        double[] p = new double[degL + 1];
        for (int k = 0; k <= degL; k++) {
            double s = 0.0;
            for (int j = 0; j <= Math.min(k, degM); j++) {
                s += q[j] * c[k - j];
            }
            p[k] = s;
        }
        return new PadeApprox(p, q);
    }

    /** Finds all complex roots of Q(u) = sum_{k=0}^d q[k] u^k via Durand-Kerner. */
    private static double[][] findRootsDurandKerner(double[] q) {
        int d = q.length - 1;
        while (d > 0 && Math.abs(q[d]) < 1e-15) d--;
        if (d == 0) return new double[0][2];
        double lead = q[d];
        double[] monic = new double[d + 1];
        for (int i = 0; i <= d; i++) monic[i] = q[i] / lead;

        double[] re = new double[d];
        double[] im = new double[d];
        double radius = 1.3;
        for (int i = 0; i < d; i++) {
            double ang = 2.0 * Math.PI * i / d + 0.37;
            re[i] = radius * Math.cos(ang);
            im[i] = radius * Math.sin(ang);
        }

        for (int iter = 0; iter < 500; iter++) {
            double maxStep = 0.0;
            for (int i = 0; i < d; i++) {
                // Evaluate monic polynomial at z = re[i] + i im[i]
                double pr = monic[d], pi = 0.0;
                for (int k = d - 1; k >= 0; k--) {
                    double nr = pr * re[i] - pi * im[i] + monic[k];
                    double ni = pr * im[i] + pi * re[i];
                    pr = nr;
                    pi = ni;
                }
                // Denominator prod_{j != i} (z_i - z_j)
                double dr = 1.0, di = 0.0;
                for (int j = 0; j < d; j++) {
                    if (j == i) continue;
                    double xr = re[i] - re[j];
                    double xi = im[i] - im[j];
                    double nr = dr * xr - di * xi;
                    double ni = dr * xi + di * xr;
                    dr = nr;
                    di = ni;
                }
                double denom = dr * dr + di * di;
                if (denom < 1e-30) continue;
                double sr = (pr * dr + pi * di) / denom;
                double si = (pi * dr - pr * di) / denom;
                re[i] -= sr;
                im[i] -= si;
                maxStep = Math.max(maxStep, Math.hypot(sr, si));
            }
            if (maxStep < 1e-14) break;
        }
        double[][] roots = new double[d][2];
        for (int i = 0; i < d; i++) {
            roots[i][0] = re[i];
            roots[i][1] = im[i];
        }
        return roots;
    }

    private static double[] computeDlogSeries(double[] f, double scale) {
        // Given f(v) = sum f[k] v^k, return g(u) = d/du log f(scale * u) = sum_{k=0}^{n-2} g[k] u^k
        int n = f.length;
        double[] fs = new double[n];
        double pow = 1.0;
        for (int k = 0; k < n; k++) {
            fs[k] = f[k] * pow;
            pow *= scale;
        }
        double[] fp = new double[n - 1];
        for (int k = 0; k < n - 1; k++) {
            fp[k] = (k + 1) * fs[k + 1];
        }
        double[] g = new double[n - 1];
        for (int k = 0; k < n - 1; k++) {
            double s = fp[k];
            for (int j = 1; j <= k; j++) {
                s -= fs[j] * g[k - j];
            }
            g[k] = s / fs[0];
        }
        return g;
    }

    private static double[] extractClosestRealPole(PadeApprox pa, double targetU) {
        double[][] roots = findRootsDurandKerner(pa.q);
        double bestU = Double.NaN;
        double bestDist = Double.POSITIVE_INFINITY;
        for (double[] r : roots) {
            if (Math.abs(r[1]) < 1e-6 && r[0] > 0.5 && r[0] < 1.5) {
                double dist = Math.abs(r[0] - targetU);
                if (dist < bestDist) {
                    bestDist = dist;
                    bestU = r[0];
                }
            }
        }
        if (Double.isNaN(bestU)) return null;
        // Polish with Newton
        for (int it = 0; it < 20; it++) {
            double qv = pa.evalQ(bestU);
            double qpv = pa.evalQPrime(bestU);
            if (Math.abs(qpv) < 1e-18) break;
            bestU -= qv / qpv;
        }
        double gamma = -pa.evalP(bestU) / pa.evalQPrime(bestU);
        return new double[] { bestU, gamma };
    }

    private static double minPoleDistanceToOne(PadeApprox pa) {
        double[][] roots = findRootsDurandKerner(pa.q);
        double minD = Double.POSITIVE_INFINITY;
        for (double[] r : roots) {
            minD = Math.min(minD, Math.hypot(r[0] - 1.0, r[1]));
        }
        return minD;
    }

    public static void main(String[] args) throws IOException {
        Path repoRoot = resolveRepoRoot();
        Path outPath = repoRoot.resolve(Path.of("scripts", "theoremA-verify", "literature_benchmarks_results.json"));
        long t0 = System.nanoTime();

        // ---------------- Step 1: Exact 3-prime 3D strip series at x = v mod v^18 ----------------
        long[] primes = { 998244353L, 1000000009L, 1004535809L };
        long[][][] diffByPrime = new long[primes.length][MAX_M + 1][L];

        for (int pi = 0; pi < primes.length; pi++) {
            long p = primes[pi];
            long tp = System.nanoTime();
            int[][] c8 = runStripSeriesMod(8, MAX_M, p);
            int[][] c9 = runStripSeriesMod(9, MAX_M, p);
            for (int m = 0; m <= MAX_M; m++) {
                for (int t = 0; t < L; t++) {
                    long d = c9[m][t] - c8[m][t];
                    if (d < 0) d += p;
                    diffByPrime[pi][m][t] = d;
                }
            }
            System.out.printf(Locale.ROOT, "[3D Strip Series p=%d] computed B_{a,b} (a<=17, b<=8) in %.2fs%n",
                    p, (System.nanoTime() - tp) / 1e9);
        }

        // Reconstruct the signed CRT representative of [v^a] R_{b,1}(v).
        BigInteger[][] B = new BigInteger[L][MAX_M + 1];
        long[] resTmp = new long[primes.length];
        for (int b = 0; b <= MAX_M; b++) {
            for (int a = 0; a < L; a++) {
                for (int pi = 0; pi < primes.length; pi++) {
                    resTmp[pi] = diffByPrime[pi][b][a];
                }
                B[a][b] = crtSigned(resTmp, primes);
            }
        }

        // ---------------- Check A: Exact x <-> y symmetry B[a][b] == B[b][a] ----------------
        for (int a = 0; a <= MAX_M; a++) {
            for (int b = 0; b <= MAX_M; b++) {
                if (!B[a][b].equals(B[b][a])) {
                    throw new AssertionError("Symmetry failure at (" + a + "," + b + "): "
                            + B[a][b] + " != " + B[b][a]);
                }
            }
        }
        System.out.println("[Check A] Exact x <-> y symmetry B_{a,b} == B_{b,a} for 0 <= a, b <= 8: PASSED");

        // ---------------- Check B: Exact match with archived R_{0..4,1} through v^17 ----------------
        BigInteger[][] archived = new BigInteger[5][];
        // R_{0,1}(v) = v / (1 - v)
        archived[0] = new BigInteger[L];
        archived[0][0] = BigInteger.ZERO;
        for (int a = 1; a < L; a++) archived[0][a] = BigInteger.ONE;

        Path resDir = repoRoot.resolve(Path.of("scripts", "resummation"));
        archived[1] = parseArchivedRational(resDir.resolve("exact_resummation_results.json"), "R11").expand(L);
        archived[2] = parseArchivedRational(resDir.resolve("exact_resummation_results.json"), "R21").expand(L);
        archived[3] = parseArchivedRational(resDir.resolve("extended_results.json"), "R31").expand(L);
        archived[4] = parseArchivedRational(resDir.resolve("r41_results.json"), "R41").expand(L);

        for (int b = 0; b <= 4; b++) {
            for (int a = 0; a < L; a++) {
                if (!B[a][b].equals(archived[b][a])) {
                    throw new AssertionError("Archived R_{" + b + ",1} mismatch at v^" + a + ": got "
                            + B[a][b] + " expected " + archived[b][a]);
                }
            }
        }
        System.out.println("[Check B] Exact match with archived R_{0..4,1} through v^17: PASSED");

        // ---------------- Check C: Oitmaa-Enting (1975) v^0..v^6 + exact Z v^7..v^9 + 3-prime CRT v^10..v^17 ----------------
        BigInteger[] chiIso = new BigInteger[L];
        chiIso[0] = BigInteger.ONE;
        for (int n = 1; n < L; n++) {
            BigInteger sum = BigInteger.ZERO;
            for (int b = 0; b <= n; b++) {
                int a = n - b;
                BigInteger term = (b <= MAX_M) ? B[a][b] : B[b][a];
                sum = sum.add(term);
            }
            chiIso[n] = sum.shiftLeft(1);
        }
        long[] oe1975 = { 1L, 4L, 36L, 236L, 1556L, 9956L, 62796L };
        for (int n = 0; n < oe1975.length; n++) {
            if (!chiIso[n].equals(BigInteger.valueOf(oe1975[n]))) {
                throw new AssertionError("Oitmaa-Enting 1975 mismatch at v^" + n + ": got "
                        + chiIso[n] + " expected " + oe1975[n]);
            }
        }
        // Independent exact-Z verification of v^0..v^9 from archived exact R_{0..4,1} using B_{a,b} == B_{b,a}
        for (int n = 1; n <= 9; n++) {
            BigInteger archSum = BigInteger.ZERO;
            for (int b = 0; b <= n; b++) {
                int a = n - b;
                int lo = Math.min(a, b);
                int hi = Math.max(a, b);
                archSum = archSum.add(archived[lo][hi]);
            }
            BigInteger archCoeff = archSum.shiftLeft(1);
            if (!chiIso[n].equals(archCoeff)) {
                throw new AssertionError("Archived exact-Z mismatch at v^" + n + ": got "
                        + chiIso[n] + " expected " + archCoeff);
            }
        }
        System.out.println("[Check C] Oitmaa-Enting (1975) v^0..v^6 EXACT MATCH: [1, 4, 36, 236, 1556, 9956, 62796]");
        System.out.printf(Locale.ROOT, "          Archived R_{0..4,1} exact Z-check v^7..v^9 EXACT MATCH: [%s, %s, %s]%n",
                chiIso[7], chiIso[8], chiIso[9]);
        System.out.print("          3-prime CRT signed integer representatives v^10..v^17 (no char-0 height bound certified): [");
        for (int n = 10; n < L; n++) {
            System.out.print(chiIso[n] + (n + 1 < L ? ", " : "]\n"));
        }

        // ---------------- Check D: Isotropic v_c, gamma_P = 3/2, Delfino-Grinza (2004) amplitude ----------------
        double vcExact = 3.0 - 2.0 * Math.sqrt(2.0);
        double dgRP = 0.32104;
        double dgAmpTarget = dgRP * Math.pow(2.0, -2.25) * Math.pow(12.0 - 8.0 * Math.sqrt(2.0), 1.5);

        double[] chiIsoD = new double[L];
        for (int n = 0; n < L; n++) chiIsoD[n] = chiIso[n].doubleValue();
        double[] dlogU = computeDlogSeries(chiIsoD, vcExact);

        int[][] dlogOrders = { {6, 6}, {6, 7}, {7, 6}, {7, 7}, {7, 8}, {8, 7}, {8, 8} };
        List<String> dlogJsonEntries = new ArrayList<>();
        System.out.printf(Locale.ROOT, "[Check D1] Isotropic Dlog-Pade (exact v_c=%.12f, gamma_P=1.5):%n", vcExact);
        for (int[] ord : dlogOrders) {
            PadeApprox pa = buildPade(dlogU, ord[0], ord[1]);
            double[] pole = (pa == null) ? null : extractClosestRealPole(pa, 1.0);
            if (pole != null) {
                double vcEst = pole[0] * vcExact;
                double gammaEst = pole[1];
                double vcRelErr = (vcEst - vcExact) / vcExact;
                double gamRelErr = (gammaEst - 1.5) / 1.5;
                System.out.printf(Locale.ROOT, "          [%d/%d] v_c=%.10f (rel=%+.3e) | gamma_P=%.6f (rel=%+.3e)%n",
                        ord[0], ord[1], vcEst, vcRelErr, gammaEst, gamRelErr);
                dlogJsonEntries.add(String.format(Locale.ROOT,
                        "      {\"L\": %d, \"M\": %d, \"v_c_est\": %.12f, \"v_c_rel_err\": %.6e, \"gamma_P_est\": %.8f, \"gamma_P_rel_err\": %.6e}",
                        ord[0], ord[1], vcEst, vcRelErr, gammaEst, gamRelErr));
            }
        }

        // Biased Pade for A(v) = (v_c - v)^(3/2) chi_ov(v, v) = v_c^(3/2) (1 - u)^(3/2) chi_ov(v_c u, v_c u)
        double[] binom32 = new double[L];
        binom32[0] = 1.0;
        for (int k = 1; k < L; k++) {
            binom32[k] = binom32[k - 1] * (1.5 - (k - 1)) / k * (-1.0); // coeff of u^k in (1-u)^(3/2)
        }
        double[] chiScaled = new double[L];
        double powV = 1.0;
        for (int k = 0; k < L; k++) {
            chiScaled[k] = chiIsoD[k] * powV;
            powV *= vcExact;
        }
        double[] ampSeries = new double[L];
        double vc32 = Math.pow(vcExact, 1.5);
        for (int n = 0; n < L; n++) {
            double s = 0.0;
            for (int k = 0; k <= n; k++) {
                s += binom32[k] * chiScaled[n - k];
            }
            ampSeries[n] = s * vc32;
        }

        int[][] ampOrders = { {6, 6}, {6, 7}, {7, 6}, {7, 7}, {7, 8}, {8, 7}, {8, 8}, {8, 9}, {9, 8} };
        List<String> ampJsonEntries = new ArrayList<>();
        System.out.printf(Locale.ROOT, "[Check D2] Delfino-Grinza (2004) amplitude (converted target=%.8f):%n", dgAmpTarget);
        for (int[] ord : ampOrders) {
            PadeApprox pa = buildPade(ampSeries, ord[0], ord[1]);
            if (pa != null) {
                double est = pa.eval(1.0);
                double minDist = minPoleDistanceToOne(pa);
                double relErr = (est - dgAmpTarget) / dgAmpTarget;
                System.out.printf(Locale.ROOT, "          [%d/%d] A_est=%.8f (rel=%+.3e, minPoleDist=%.3e)%n",
                        ord[0], ord[1], est, relErr, minDist);
                ampJsonEntries.add(String.format(Locale.ROOT,
                        "      {\"L\": %d, \"M\": %d, \"amplitude_est\": %.10f, \"rel_err_vs_DG\": %.6e, \"min_pole_dist_to_1\": %.6e}",
                        ord[0], ord[1], est, relErr, minDist));
            }
        }

        // Darboux asymptotic sequence A_n = c_n v_c^n / C(n + 1/2, n) * v_c^(3/2) and linear 1/n Richardson
        double[] darboux = new double[L];
        double binomNeg32 = 1.0; // (-1)^n C(-3/2, n) = C(n+1/2, n)
        for (int n = 0; n < L; n++) {
            if (n > 0) binomNeg32 *= (n + 0.5) / n;
            darboux[n] = (chiScaled[n] / binomNeg32) * vc32;
        }
        double rich17 = 17.0 * darboux[17] - 16.0 * darboux[16];
        System.out.printf(Locale.ROOT, "          Darboux A_17=%.8f | linear 1/n extrap (n=16,17)=%.8f (rel=%+.3e)%n",
                darboux[17], rich17, (rich17 - dgAmpTarget) / dgAmpTarget);

        // ---------------- Check E: Wiseman-Domany (1995) anisotropic critical point K_2 = K_1 / 10 ----------------
        double K1 = 1.2;
        for (int it = 0; it < 50; it++) {
            double s1 = Math.sinh(2.0 * K1);
            double s2 = Math.sinh(0.2 * K1);
            double f = s1 * s2 - 1.0;
            double fp = 2.0 * Math.cosh(2.0 * K1) * s2 + 0.2 * s1 * Math.cosh(0.2 * K1);
            K1 -= f / fp;
        }
        double K2 = 0.1 * K1;
        double xcAniso = Math.pow(Math.tanh(K1), 2);
        double ycAniso = Math.pow(Math.tanh(K2), 2);

        long te = System.nanoTime();
        double[] r8Aniso = runStripReal(8, MAX_M, xcAniso);
        double[] r9Aniso = runStripReal(9, MAX_M, xcAniso);
        double[] rmAniso = new double[MAX_M + 1];
        double[] chiAniso = new double[MAX_M + 1];
        for (int m = 0; m <= MAX_M; m++) {
            rmAniso[m] = r9Aniso[m] - r8Aniso[m];
            chiAniso[m] = (m == 0 ? 1.0 : 0.0) + 2.0 * rmAniso[m];
        }
        double[] dlogAniso = computeDlogSeries(chiAniso, ycAniso);
        int[][] anisoOrders = { {3, 3}, {3, 4}, {4, 3} };
        List<String> anisoJsonEntries = new ArrayList<>();
        System.out.printf(Locale.ROOT,
                "[Check E1] 9-term 3D strip at K_2=K_1/10 (x_c=%.10f, y_c=%.10f, elapsed=%.2fs):%n",
                xcAniso, ycAniso, (System.nanoTime() - te) / 1e9);
        for (int[] ord : anisoOrders) {
            PadeApprox pa = buildPade(dlogAniso, ord[0], ord[1]);
            double[] pole = (pa == null) ? null : extractClosestRealPole(pa, 1.0);
            double biasedGam = computeFixedCriticalPade(dlogAniso, ord[0], ord[1]);
            if (pole != null) {
                double ycEst = pole[0] * ycAniso;
                double gamEst = pole[1];
                double ycRelErr = (ycEst - ycAniso) / ycAniso;
                double gamRelErr = (gamEst - 1.5) / 1.5;
                System.out.printf(Locale.ROOT,
                        "          [%d/%d] s_pole=%.9f | y_c=%.10f (rel=%+.3e) | gamma_P=%.6f (rel=%+.3e) | fixed_yc=%.6f%n",
                        ord[0], ord[1], pole[0], ycEst, ycRelErr, gamEst, gamRelErr, biasedGam);
                anisoJsonEntries.add(String.format(Locale.ROOT,
                        "      {\"L\": %d, \"M\": %d, \"s_pole\": %.10f, \"y_c_est\": %.12f, \"y_c_rel_err\": %.6e, \"gamma_P_est\": %.8f, \"gamma_P_rel_err\": %.6e, \"gamma_P_fixed_yc_biased\": %.8f}",
                        ord[0], ord[1], pole[0], ycEst, ycRelErr, gamEst, gamRelErr, biasedGam));
            }
        }

        // ---------------- Check E2: 13-term 2D open-strip (W=13 minus W=12) diagnostic at K_2 = K_1 / 10 ----------------
        long te2 = System.nanoTime();
        double tcAniso = Math.sqrt(xcAniso);
        double[] rm2d160 = evalStrip2DReal(tcAniso, xcAniso, 12, 160);
        double[] rm2d224 = evalStrip2DReal(tcAniso, xcAniso, 12, 224);
        double maxRel3d2d = 0.0;
        for (int m = 0; m <= MAX_M; m++) {
            double rel = Math.abs(rm2d224[m] - rmAniso[m]) / Math.max(1.0, Math.abs(rmAniso[m]));
            if (rel > maxRel3d2d) maxRel3d2d = rel;
        }
        double maxRel160v224 = 0.0;
        for (int m = 0; m <= 12; m++) {
            double rel = Math.abs(rm2d224[m] - rm2d160[m]) / Math.max(1.0, Math.abs(rm2d224[m]));
            if (rel > maxRel160v224) maxRel160v224 = rel;
        }
        double[] chiAniso13 = new double[13];
        for (int m = 0; m <= 12; m++) {
            chiAniso13[m] = (m == 0 ? 1.0 : 0.0) + 2.0 * rm2d224[m];
        }
        double[] dlogAniso13 = computeDlogSeries(chiAniso13, ycAniso);
        int[][] aniso13Orders = { {3, 3}, {3, 4}, {4, 3}, {4, 4}, {4, 5}, {5, 4}, {5, 5}, {5, 6}, {6, 5} };
        List<String> aniso13JsonEntries = new ArrayList<>();
        System.out.printf(Locale.ROOT,
                "[Check E2] 13-term 2D strip (W=13-12, rMax=160 & 224, elapsed=%.2fs) | 3D-vs-2D(m<=8)=%.3e | r160-vs-r224(m<=12)=%.3e:%n",
                (System.nanoTime() - te2) / 1e9, maxRel3d2d, maxRel160v224);
        for (int[] ord : aniso13Orders) {
            PadeApprox pa = buildPade(dlogAniso13, ord[0], ord[1]);
            double[] pole = (pa == null) ? null : extractClosestRealPole(pa, 1.0);
            double biasedGam = computeFixedCriticalPade(dlogAniso13, ord[0], ord[1]);
            if (pole != null) {
                double ycEst = pole[0] * ycAniso;
                double gamEst = pole[1];
                double ycRelErr = (ycEst - ycAniso) / ycAniso;
                double gamRelErr = (gamEst - 1.5) / 1.5;
                System.out.printf(Locale.ROOT,
                        "          [%d/%d] s_pole=%.9f | y_c=%.10f (rel=%+.3e) | gamma_P=%.6f (rel=%+.3e) | fixed_yc=%.6f%n",
                        ord[0], ord[1], pole[0], ycEst, ycRelErr, gamEst, gamRelErr, biasedGam);
                aniso13JsonEntries.add(String.format(Locale.ROOT,
                        "      {\"L\": %d, \"M\": %d, \"s_pole\": %.10f, \"y_c_est\": %.12f, \"y_c_rel_err\": %.6e, \"gamma_P_est\": %.8f, \"gamma_P_rel_err\": %.6e, \"gamma_P_fixed_yc_biased\": %.8f}",
                        ord[0], ord[1], pole[0], ycEst, ycRelErr, gamEst, gamRelErr, biasedGam));
            }
        }

        // ---------------- Write JSON report ----------------
        double totalSec = (System.nanoTime() - t0) / 1e9;
        StringBuilder json = new StringBuilder();
        json.append("{\n");
        json.append("  \"method\": \"Direct 3D simple-cubic open strip (a=9 minus a=8) 3-prime CRT power series mod v^18 + 9-term 3D strip and 13-term 2D strip (W=13 minus W=12) at anisotropic critical point\",\n");
        json.append("  \"primes\": [998244353, 1000000009, 1004535809],\n");
        json.append("  \"check_A_xy_symmetry_0_to_8\": true,\n");
        json.append("  \"check_B_archived_R0_to_R4_mod_v18\": true,\n");
        json.append("  \"check_C_oitmaa_enting_1975_v0_to_v6_exact_match\": true,\n");
        json.append("  \"check_C_archived_R0_to_R4_exact_Z_v0_to_v9\": true,\n");
        json.append("  \"isotropic_chi_ov_exact_Z_verified_through_degree\": 9,\n");
        json.append("  \"isotropic_chi_ov_crt_note\": \"v^0..v^6 match Oitmaa-Enting (1975); v^0..v^9 are verified over Z from archived R_{0..4,1}; v^10..v^17 are signed 3-prime CRT integer representatives without an a priori characteristic-zero height bound.\",\n");
        json.append("  \"isotropic_chi_ov_crt_coeffs_v0_to_v17\": [");
        for (int n = 0; n < L; n++) {
            json.append("\"").append(chiIso[n]).append("\"").append(n + 1 < L ? ", " : "");
        }
        json.append("],\n");
        json.append("  \"check_D_isotropic_critical\": {\n");
        json.append(String.format(Locale.ROOT, "    \"v_c_exact\": %.15f,\n", vcExact));
        json.append("    \"gamma_P_exact\": 1.5,\n");
        json.append(String.format(Locale.ROOT, "    \"delfino_grinza_2004_R_P\": %.5f,\n", dgRP));
        json.append(String.format(Locale.ROOT, "    \"delfino_grinza_2004_converted_amplitude\": %.12f,\n", dgAmpTarget));
        json.append("    \"dlog_pade\": [\n");
        json.append(String.join(",\n", dlogJsonEntries)).append("\n");
        json.append("    ],\n");
        json.append("    \"amplitude_biased_pade\": [\n");
        json.append(String.join(",\n", ampJsonEntries)).append("\n");
        json.append("    ],\n");
        json.append(String.format(Locale.ROOT, "    \"darboux_n17\": %.10f,\n", darboux[17]));
        json.append(String.format(Locale.ROOT, "    \"darboux_linear_richardson_n16_17\": %.10f\n", rich17));
        json.append("  },\n");
        json.append("  \"check_E_wiseman_domany_1995_anisotropic\": {\n");
        json.append("    \"ratio_K2_over_K1\": 0.1,\n");
        json.append(String.format(Locale.ROOT, "    \"K1_c\": %.15f,\n", K1));
        json.append(String.format(Locale.ROOT, "    \"K2_c\": %.15f,\n", K2));
        json.append(String.format(Locale.ROOT, "    \"x_c\": %.15f,\n", xcAniso));
        json.append(String.format(Locale.ROOT, "    \"y_c\": %.15f,\n", ycAniso));
        json.append("    \"R_m1_at_xc\": [");
        for (int m = 0; m <= MAX_M; m++) {
            json.append(String.format(Locale.ROOT, "%.15g%s", rmAniso[m], m < MAX_M ? ", " : ""));
        }
        json.append("],\n");
        json.append("    \"dlog_pade_in_y\": [\n");
        json.append(String.join(",\n", anisoJsonEntries)).append("\n");
        json.append("    ]\n");
        json.append("  },\n");
        json.append("  \"check_E2_anisotropic_13term_2d_strip\": {\n");
        json.append("    \"r_max_primary\": 224,\n");
        json.append("    \"r_max_comparison\": 160,\n");
        json.append(String.format(Locale.ROOT, "    \"max_rel_diff_3d_vs_2d_m0_to_8\": %.6e,\n", maxRel3d2d));
        json.append(String.format(Locale.ROOT, "    \"max_rel_diff_r160_vs_r224_m0_to_12\": %.6e,\n", maxRel160v224));
        json.append("    \"R_m1_2d_r160_at_xc\": [");
        for (int m = 0; m <= 12; m++) {
            json.append(String.format(Locale.ROOT, "%.16g%s", rm2d160[m], m < 12 ? ", " : ""));
        }
        json.append("],\n");
        json.append("    \"R_m1_2d_r224_at_xc\": [");
        for (int m = 0; m <= 12; m++) {
            json.append(String.format(Locale.ROOT, "%.16g%s", rm2d224[m], m < 12 ? ", " : ""));
        }
        json.append("],\n");
        json.append("    \"dlog_pade_in_y_13term\": [\n");
        json.append(String.join(",\n", aniso13JsonEntries)).append("\n");
        json.append("    ]\n");
        json.append("  },\n");
        json.append(String.format(Locale.ROOT, "  \"total_elapsed_sec\": %.3f\n", totalSec));
        json.append("}\n");

        Files.writeString(outPath, json.toString(), StandardCharsets.UTF_8);
        System.out.printf(Locale.ROOT, "DONE VerifyLiteratureBenchmarks in %.2fs -> %s%n", totalSec, outPath);
    }
}
