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
 * Finite-order transfer-matrix cross-checks of Theorem A at k = 5.
 * using the 2D open-strip transfer matrix (widths W = 13 and W = 12) and the exact linked-cluster
 * finite-lattice span identity up to u^{2m-s}. The raw correlation computation does not use (PF)
 * or hFerro/hPara; the subsequent checks use a preselected degree-72 polynomial and compare
 * with Theorem A's predicted value. They do not prove a recurrence for the whole r-sequence
 * or independently certify a characteristic-zero pole, its simplicity, or its residue.
 *
 * Cross-checks included:
 *   1. Floating-point W=2 analytic benchmarks at t=0.5, x=0.25.
 *   2. Real benchmark at x=0.25 against saved 3D results when that JSON is present (otherwise skipped).
 *   3. Exact epsilon-scaled finite-field transfer samples for r<=82, using one prime by default
 *      (more via --primes) and two distinct primitive fifth roots. The preselected polynomial is
 *      checked at ten consecutive shifts; no whole-sequence annihilation is established here.
 * Run from the repository root. The output JSON is overwritten by default.
 */
public final class VerifyR121Strip2D {

    private static final int MAX_M = 12;
    private static final int MAX_U = 2 * MAX_M; // 24
    private static final int L = MAX_U + 1;     // 25 (eps^0 .. eps^24)

    // ---------------------- Modular Arithmetic & Series Helpers ----------------------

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

    private static int[] epsMul(int[] a, int[] b, long mod) {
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

    private static void epsMulAcc(int[] a, int[] b, int[] dst, int off, long mod) {
        for (int i = 0; i < L; i++) {
            long acc = dst[off + i];
            for (int j = 0; j <= i; j++) {
                acc += (long) a[j] * b[i - j];
                if ((j & 7) == 7) acc %= mod;
            }
            dst[off + i] = (int) (acc % mod);
        }
    }

    private static void epsMulSub(int[] a, int[] b, int[] dst, long mod) {
        for (int i = 0; i < L; i++) {
            long acc = 0;
            for (int j = 0; j <= i; j++) {
                acc += (long) a[j] * b[i - j];
                if ((j & 7) == 7) acc %= mod;
            }
            long val = dst[i] - (acc % mod);
            if (val < 0) val += mod;
            dst[i] = (int) val;
        }
    }

    private static int[] epsInv(int[] f, long mod) {
        if (f[0] == 0) throw new ArithmeticException("Non-invertible eps series");
        int[] g = new int[L];
        long inv0 = modInv(f[0], mod);
        g[0] = (int) inv0;
        for (int i = 1; i < L; i++) {
            long acc = 0;
            for (int j = 1; j <= i; j++) {
                acc += (long) f[j] * g[i - j];
                if ((j & 7) == 7) acc %= mod;
            }
            long val = (mod - (acc % mod)) % mod;
            g[i] = (int) (val * inv0 % mod);
        }
        return g;
    }

    private static int[] epsShiftPow(int[] a, int e) {
        int[] out = new int[L];
        if (e < L) System.arraycopy(a, 0, out, e, L - e);
        return out;
    }

    private static int[] buildSqrtSeries(long t0, long x0, long mod) {
        // t(eps) = t0 * sqrt(1 + x0^{-1} * eps) mod eps^L, so t(eps)^2 = x0 + eps
        long invX0 = modInv(x0, mod);
        long inv2 = modInv(2L, mod);
        int[] s = new int[L];
        s[0] = (int) t0;
        long c = t0;
        for (int j = 1; j < L; j++) {
            long num = (3L - 2L * j);
            long numMod = Math.floorMod(num, mod);
            c = c * numMod % mod * inv2 % mod * modInv(j, mod) % mod * invX0 % mod;
            s[j] = (int) c;
        }
        // Assert s^2 == x0 + eps mod eps^L
        int[] sq = epsMul(s, s, mod);
        if (sq[0] != x0 || sq[1] != 1) throw new AssertionError("sqrt series error");
        for (int j = 2; j < L; j++) {
            if (sq[j] != 0) throw new AssertionError("sqrt series higher error at " + j);
        }
        return s;
    }

    private static int[] buildXPow(long x0, int k, long mod) {
        int[] p = new int[L];
        p[0] = (int) modPow(x0, k, mod);
        long binom = 1;
        for (int j = 1; j <= Math.min(k, L - 1); j++) {
            binom = binom * (k - j + 1) % mod * modInv(j, mod) % mod;
            p[j] = (int) (binom * modPow(x0, k - j, mod) % mod);
        }
        return p;
    }

    private static int[] buildEpsGapInv(long x0, int k, long mod) {
        // eps / (1 - (x0 + eps)^k) mod eps^L
        int[] xp = new int[L + 1];
        xp[0] = (int) modPow(x0, k, mod);
        long binom = 1;
        for (int j = 1; j <= Math.min(k, L); j++) {
            binom = binom * (k - j + 1) % mod * modInv(j, mod) % mod;
            xp[j] = (int) (binom * modPow(x0, k - j, mod) % mod);
        }
        long gap0 = (1 - xp[0] + mod) % mod;
        if (gap0 != 0) {
            int[] den = new int[L];
            den[0] = (int) gap0;
            for (int j = 1; j < L; j++) den[j] = (int) ((mod - xp[j]) % mod);
            int[] inv = epsInv(den, mod);
            return epsShiftPow(inv, 1);
        } else {
            int[] shifted = new int[L];
            for (int j = 0; j < L; j++) shifted[j] = (int) ((mod - xp[j + 1]) % mod);
            return epsInv(shifted, mod);
        }
    }

    // 2D polynomial in (u, eps) truncated to u^maxU, eps^L: [u * L + t]
    private static int[] uvMul(int[] a, int[] b, int maxU, long mod) {
        int[] c = new int[(maxU + 1) * L];
        for (int u1 = 0; u1 <= maxU; u1++) {
            boolean nz1 = false;
            int off1 = u1 * L;
            for (int t = 0; t < L; t++) if (a[off1 + t] != 0) { nz1 = true; break; }
            if (!nz1) continue;
            for (int u2 = 0; u1 + u2 <= maxU; u2++) {
                boolean nz2 = false;
                int off2 = u2 * L;
                for (int t = 0; t < L; t++) if (b[off2 + t] != 0) { nz2 = true; break; }
                if (!nz2) continue;
                int offOut = (u1 + u2) * L;
                for (int i = 0; i < L; i++) {
                    long acc = c[offOut + i];
                    for (int j = 0; j <= i; j++) {
                        acc += (long) a[off1 + j] * b[off2 + i - j];
                        if ((j & 7) == 7) acc %= mod;
                    }
                    c[offOut + i] = (int) (acc % mod);
                }
            }
        }
        return c;
    }

    private static int[] uvInv(int[] f, int maxU, long mod) {
        // f[u=0] must be constant 1 in eps
        int[] g = new int[(maxU + 1) * L];
        g[0] = 1;
        for (int u = 1; u <= maxU; u++) {
            int offOut = u * L;
            for (int v = 1; v <= u; v++) {
                int offF = v * L;
                int offG = (u - v) * L;
                for (int i = 0; i < L; i++) {
                    long acc = 0;
                    for (int j = 0; j <= i; j++) {
                        acc += (long) f[offF + j] * g[offG + i - j];
                        if ((j & 7) == 7) acc %= mod;
                    }
                    long val = g[offOut + i] - (acc % mod);
                    if (val < 0) val += mod;
                    g[offOut + i] = (int) val;
                }
            }
        }
        return g;
    }

    // ---------------------- 64-Point NTT & 2D NTT Helpers ----------------------

    private static final class NTT64 {
        static final int N = 64;
        final long mod;
        final long mu;
        final long invN;
        final int[] bitRev = new int[N];
        final long[][] twFwd = new long[6][];
        final long[][] twInv = new long[6][];

        NTT64(long mod) {
            if (mod >= (1L << 30)) throw new IllegalArgumentException("mod must be < 2^30 for Barrett: " + mod);
            this.mod = mod;
            this.mu = BigInteger.ONE.shiftLeft(62).divide(BigInteger.valueOf(mod)).longValueExact();
            if ((mod - 1) % N != 0) throw new IllegalArgumentException("mod-1 not div by 64: " + mod);
            this.invN = modInv(N, mod);
            long w64 = 0;
            for (long g = 2; g < 500; g++) {
                long cand = modPow(g, (mod - 1) / N, mod);
                if (modPow(cand, N / 2, mod) == mod - 1) {
                    w64 = cand;
                    break;
                }
            }
            if (w64 == 0) throw new IllegalStateException("Failed to find 64th root mod " + mod);
            for (int i = 0; i < N; i++) {
                bitRev[i] = Integer.reverse(i) >>> 26;
            }
            for (int s = 0; s < 6; s++) {
                int half = 1 << s;
                int len = half << 1;
                long wlF = modPow(w64, N / len, mod);
                long wlI = modInv(wlF, mod);
                twFwd[s] = new long[half];
                twInv[s] = new long[half];
                long wf = 1, wi = 1;
                for (int j = 0; j < half; j++) {
                    twFwd[s][j] = wf;
                    twInv[s][j] = wi;
                    wf = wf * wlF % mod;
                    wi = wi * wlI % mod;
                }
            }
        }

        int reduce(long x) {
            long q = Math.multiplyHigh(x << 2, mu);
            long r = x - q * mod;
            if (r >= mod) r -= mod;
            return (int) r;
        }

        void transform(int[] a, boolean invert) {
            int m = (int) this.mod;
            for (int i = 0; i < N; i++) {
                int j = bitRev[i];
                if (i < j) {
                    int t = a[i]; a[i] = a[j]; a[j] = t;
                }
            }
            long[][] tws = invert ? twInv : twFwd;
            for (int s = 0; s < 6; s++) {
                int half = 1 << s;
                int len = half << 1;
                long[] tw = tws[s];
                for (int i = 0; i < N; i += len) {
                    for (int j = 0; j < half; j++) {
                        int u = a[i + j];
                        int v = reduce((long) a[i + j + half] * tw[j]);
                        int sum = u + v;
                        if (sum >= m) sum -= m;
                        int diff = u - v;
                        if (diff < 0) diff += m;
                        a[i + j] = sum;
                        a[i + j + half] = diff;
                    }
                }
            }
            if (invert) {
                for (int i = 0; i < N; i++) {
                    a[i] = reduce((long) a[i] * invN);
                }
            }
        }

        void selfCheck() {
            // Check Barrett reduction vs % mod on edge and random values
            long[] edge = { 0, 1, mod - 1, mod, (mod - 1) * (mod - 1), (mod - 2) * (mod - 1) };
            for (long val : edge) {
                if (reduce(val) != (int) (val % mod)) {
                    throw new AssertionError("Barrett mismatch at " + val);
                }
            }
            long rng = 123456789L;
            for (int k = 0; k < 100000; k++) {
                rng = rng * 6364136223846793005L + 1442695040888963407L;
                long a = Math.floorMod(rng >>> 1, mod);
                long b = Math.floorMod((rng * 31) >>> 1, mod);
                long prod = a * b;
                if (reduce(prod) != (int) (prod % mod)) {
                    throw new AssertionError("Barrett random mismatch at " + prod);
                }
            }
            int[] x = new int[25], y = new int[25];
            for (int i = 0; i < 25; i++) {
                x[i] = (int) ((i * 1234567L + 17) % mod);
                y[i] = (int) ((i * 7654321L + 91) % mod);
            }
            int[] ax = Arrays.copyOf(x, N);
            int[] ay = Arrays.copyOf(y, N);
            transform(ax, false);
            transform(ay, false);
            for (int i = 0; i < N; i++) ax[i] = reduce((long) ax[i] * ay[i]);
            transform(ax, true);
            for (int i = 0; i < 49; i++) {
                long acc = 0;
                for (int j = 0; j <= i; j++) {
                    if (j < 25 && i - j < 25) acc = (acc + (long) x[j] * y[i - j]) % mod;
                }
                if (acc != ax[i]) throw new AssertionError("NTT64 selfCheck failed at " + i);
            }
        }
    }

    // ---------------------- Mode 2B: Exact Mod-p Laurent Strip Solver ----------------------

    private static final class StripModData {
        final int W;
        final int maxU;
        final int numStates;
        final int halfB; // (W-1)/2
        final int[][][][] cSeries; // [b][a][r][u * L + t]

        StripModData(int W, int maxU, int rMax, long t0, long x0, long mod, NTT64 ntt) {
            long ts0 = System.nanoTime();
            this.W = W;
            this.maxU = maxU;
            this.numStates = 1 << (W - 1);
            this.halfB = (W - 1) / 2;
            int lowMask = numStates - 1;

            int[] edgeMasks = new int[W - 1];
            for (int j = 0; j < W - 1; j++) {
                edgeMasks[j] = ((1 << j) | (1 << (j + 1))) & lowMask;
            }

            int[] bitHalfEven = new int[numStates];
            int[] bitOdd = new int[numStates];
            for (int idx = 0; idx < numStates; idx++) {
                int bc = Integer.bitCount(idx);
                bitHalfEven[idx] = (bc + (bc & 1)) >>> 1;
                bitOdd[idx] = bc + (1 ^ (bc & 1));
            }

            // Determine exact targets needed per row b <= halfB in extractC2DMod
            boolean[][] needed = new boolean[halfB + 1][W];
            for (int s = 0; s <= MAX_M; s++) {
                for (int a = 0; a <= W - 1 - s; a++) {
                    if (a <= halfB) {
                        needed[a][a + s] = true;
                    } else {
                        needed[W - 1 - a][W - 1 - (a + s)] = true;
                    }
                }
            }
            int[][] targetsOfB = new int[halfB + 1][];
            for (int b = 0; b <= halfB; b++) {
                List<Integer> tl = new ArrayList<>();
                for (int a = 0; a < W; a++) if (needed[b][a]) tl.add(a);
                targetsOfB[b] = tl.stream().mapToInt(Integer::intValue).toArray();
            }

            // 1. Solve Perron eigenvector psi_R (eps^u-scaled) and eigenvalue lam0 in even sector
            int[] tSeries = buildSqrtSeries(t0, x0, mod);
            int maxHalf = (W + 1) / 2;
            int[][] wEvenPoly = new int[maxHalf + 1][];
            int[][] gEvenPoly = new int[maxHalf + 1][];
            for (int k = 1; k <= maxHalf; k++) {
                wEvenPoly[k] = buildXPow(x0, k, mod);
                gEvenPoly[k] = buildEpsGapInv(x0, k, mod);
            }

            int[][] dOddPoly = new int[W + 1][L];
            dOddPoly[0][0] = 1;
            for (int k = 1; k <= W; k++) {
                dOddPoly[k] = epsMul(dOddPoly[k - 1], tSeries, mod);
            }

            int stride = numStates * L;
            int[][] psiR = new int[maxU + 1][stride];
            psiR[0][0] = 1;
            int[][] lamRaw = new int[maxU + 1][L];
            int[][] edgeH = new int[W - 1][stride];
            int[] curRaw = new int[stride];

            for (int u = 1; u <= maxU; u++) {
                Arrays.fill(curRaw, 0);
                int[][] nextEdgeH = new int[W - 1][stride];
                for (int j = 0; j < W - 1; j++) {
                    int em = edgeMasks[j];
                    int[] prevH = (j == 0) ? null : edgeH[j - 1];
                    int[] prevPsi = psiR[u - 1];
                    for (int idx = 0; idx < numStates; idx++) {
                        int src = (idx ^ em) * L;
                        int dst = idx * L;
                        if (prevH == null) {
                            for (int t = 0; t < L; t++) {
                                int s = curRaw[dst + t] + prevPsi[src + t];
                                if (s >= mod) s -= (int) mod;
                                curRaw[dst + t] = s;
                            }
                        } else {
                            for (int t = 0; t < L; t++) {
                                long s = (long) curRaw[dst + t] + prevPsi[src + t] + prevH[src + t];
                                curRaw[dst + t] = (int) (s % mod);
                            }
                        }
                        nextEdgeH[j][dst] = 0;
                        System.arraycopy(curRaw, dst, nextEdgeH[j], dst + 1, L - 1);
                    }
                }
                edgeH = nextEdgeH;

                System.arraycopy(curRaw, 0, lamRaw[u], 0, L);
                if ((u & 1) != 0) {
                    for (int t = 0; t < L; t++) {
                        if (lamRaw[u][t] != 0) throw new AssertionError("Odd u eigenvalue nonzero");
                    }
                }

                int[] outPsi = psiR[u];
                final int uFinal = u;
                IntStream.range(1, numStates).parallel().forEach(idx -> {
                    int k = bitHalfEven[idx];
                    int[] wp = wEvenPoly[k];
                    int[] gp = gEvenPoly[k];
                    int base = idx * L;
                    int[] rhs = new int[L];
                    for (int t = 0; t < L; t++) {
                        long acc = 0;
                        for (int j = 0; j <= t; j++) {
                            acc += (long) wp[j] * curRaw[base + t - j];
                            if ((j & 7) == 7) acc %= mod;
                        }
                        long sub = 0;
                        for (int v = 2; v < uFinal; v += 2) {
                            int[] lv = lamRaw[v];
                            int[] pv = psiR[uFinal - v];
                            for (int j = 0; j <= t; j++) {
                                sub += (long) lv[j] * pv[base + t - j];
                                if ((j & 7) == 7) sub %= mod;
                            }
                            sub %= mod;
                        }
                        long val = (acc % mod) - sub;
                        if (val < 0) val += mod;
                        rhs[t] = (int) val;
                    }
                    for (int t = 0; t < L; t++) {
                        long acc = 0;
                        for (int j = 0; j <= t; j++) {
                            acc += (long) rhs[j] * gp[t - j];
                            if ((j & 7) == 7) acc %= mod;
                        }
                        outPsi[base + t] = (int) (acc % mod);
                    }
                });
            }

            // 2. Build scalar tilde_lam(u, eps) and norm(u, eps) = <psi_R | V_W | psi_R>
            int[] tildeLam = new int[(maxU + 1) * L];
            tildeLam[0] = 1;
            for (int u = 2; u <= maxU; u += 2) {
                System.arraycopy(lamRaw[u], 0, tildeLam, u * L + 1, L - 1);
            }
            int[] muInv = uvInv(tildeLam, maxU, mod);

            int[][] vPsiR = new int[maxU + 1][stride];
            for (int u = 0; u <= maxU; u++) System.arraycopy(psiR[u], 0, vPsiR[u], 0, stride);
            for (int j = 0; j < W - 1; j++) {
                int em = edgeMasks[j];
                for (int u = maxU; u >= 1; u--) {
                    int[] cur = vPsiR[u];
                    int[] prev = vPsiR[u - 1];
                    for (int idx = 0; idx < numStates; idx++) {
                        int src = (idx ^ em) * L;
                        int dst = idx * L;
                        for (int t = 0; t < L - 1; t++) {
                            int s = cur[dst + t + 1] + prev[src + t];
                            if (s >= mod) s -= (int) mod;
                            cur[dst + t + 1] = s;
                        }
                    }
                }
            }

            int[] normSeries = new int[(maxU + 1) * L];
            for (int u1 = 0; u1 <= maxU; u1++) {
                int[] p1 = psiR[u1];
                for (int u2 = 0; u1 + u2 <= maxU; u2++) {
                    int[] p2 = vPsiR[u2];
                    int offOut = (u1 + u2) * L;
                    for (int idx = 0; idx < numStates; idx++) {
                        int off = idx * L;
                        for (int i = 0; i < L; i++) {
                            long acc = normSeries[offOut + i];
                            for (int j = 0; j <= i; j++) {
                                acc += (long) p1[off + j] * p2[off + i - j];
                                if ((j & 7) == 7) acc %= mod;
                            }
                            normSeries[offOut + i] = (int) (acc % mod);
                        }
                    }
                }
            }
            int[] normInv = uvInv(normSeries, maxU, mod);

            int[] sigmaLow = new int[W];
            for (int a = 0; a < W; a++) sigmaLow[a] = (1 << a) & lowMask;

            int[][] MSeries = new int[rMax + 1][];
            MSeries[0] = normInv;
            for (int r = 1; r <= rMax; r++) {
                MSeries[r] = uvMul(MSeries[r - 1], muInv, maxU, mod);
            }

            // Precompute psiR_2dNTT[k * numStates + idx] for k = uh*64 + eh via sequential row NTT + 32x32 blocked transpose
            int NTT2 = NTT64.N * NTT64.N; // 4096
            int[] psiRow = new int[numStates * NTT2];
            int[] psi2d = new int[NTT2 * numStates];
            int nChunksIdx = 16;
            int idxChunk = numStates / nChunksIdx;
            IntStream.range(0, nChunksIdx).parallel().forEach(ch -> {
                int sIdx = ch * idxChunk;
                int eIdx = sIdx + idxChunk;
                int[] rowBuf = new int[NTT64.N];
                int[] colBuf = new int[NTT64.N];
                for (int idx = sIdx; idx < eIdx; idx++) {
                    int off = idx * L;
                    int dstBase = idx * NTT2;
                    for (int u = 0; u <= maxU; u++) {
                        System.arraycopy(psiR[u], off, rowBuf, 0, L);
                        Arrays.fill(rowBuf, L, NTT64.N, 0);
                        ntt.transform(rowBuf, false);
                        System.arraycopy(rowBuf, 0, psiRow, dstBase + u * NTT64.N, NTT64.N);
                    }
                    for (int eh = 0; eh < NTT64.N; eh++) {
                        for (int u = 0; u <= maxU; u++) colBuf[u] = psiRow[dstBase + u * NTT64.N + eh];
                        Arrays.fill(colBuf, maxU + 1, NTT64.N, 0);
                        ntt.transform(colBuf, false);
                        for (int uh = 0; uh < NTT64.N; uh++) {
                            psiRow[dstBase + uh * NTT64.N + eh] = colBuf[uh];
                        }
                    }
                }
            });
            blockedTranspose(psiRow, psi2d, numStates, NTT2);

            // 3. Propagate each row b = 0 .. halfB sequentially with all 16 cores parallelizing k and D_W!
            long tsPsi = System.nanoTime();
            this.cSeries = new int[halfB + 1][W][rMax + 1][];
            int[][] v = new int[maxU + 1][stride];
            int[][] vNext = new int[maxU + 1][stride];
            int[][] tmp = new int[maxU + 1][stride];
            int[] uvecRow = new int[numStates * NTT2];
            int[] uvec2d = new int[NTT2 * numStates];
            long nsVW = 0, nsU2D = 0, nsDot = 0, nsIntt = 0, nsDW = 0;

            for (int b = 0; b <= halfB; b++) {
                int sLowB = sigmaLow[b];
                for (int u = 0; u <= maxU; u++) {
                    for (int idx = 0; idx < numStates; idx++) {
                        System.arraycopy(psiR[u], (idx ^ sLowB) * L, v[u], idx * L, L);
                    }
                }
                int[] targets = targetsOfB[b];
                int nTarg = targets.length;
                int[][] raw2d = new int[W][NTT2];

                for (int r = 0; r <= rMax; r++) {
                    long tp0 = System.nanoTime();
                    // Parallel uvec = V_W v across all u layers using vNext double buffer
                    int[][] curV = v;
                    int[][] nxtV = vNext;
                    for (int j = 0; j < W - 1; j++) {
                        int em = edgeMasks[j];
                        final int[][] srcRef = curV;
                        final int[][] dstRef = nxtV;
                        System.arraycopy(srcRef[0], 0, dstRef[0], 0, stride);
                        IntStream.rangeClosed(1, maxU).parallel().forEach(u -> {
                            int[] sCur = srcRef[u];
                            int[] sPrev = srcRef[u - 1];
                            int[] d = dstRef[u];
                            for (int idx = 0; idx < numStates; idx++) {
                                int srcOff = (idx ^ em) * L;
                                int dstOff = idx * L;
                                d[dstOff] = sCur[dstOff];
                                for (int t = 0; t < L - 1; t++) {
                                    int s = sCur[dstOff + t + 1] + sPrev[srcOff + t];
                                    if (s >= mod) s -= (int) mod;
                                    d[dstOff + t + 1] = s;
                                }
                            }
                        });
                        int[][] sw = curV; curV = nxtV; nxtV = sw;
                    }
                    v = curV;
                    vNext = nxtV;

                    long tp1 = System.nanoTime();
                    nsVW += tp1 - tp0;
                    // Transform uvec -> uvecRow sequentially, then 32x32 blocked transpose -> uvec2d[k * numStates + idx]
                    final int[][] uvecRef = v;
                    IntStream.range(0, nChunksIdx).parallel().forEach(ch -> {
                        int sIdx = ch * idxChunk;
                        int eIdx = sIdx + idxChunk;
                        int[] rowBuf = new int[NTT64.N];
                        int[] colBuf = new int[NTT64.N];
                        for (int idx = sIdx; idx < eIdx; idx++) {
                            int off = idx * L;
                            int dstBase = idx * NTT2;
                            for (int u = 0; u <= maxU; u++) {
                                System.arraycopy(uvecRef[u], off, rowBuf, 0, L);
                                Arrays.fill(rowBuf, L, NTT64.N, 0);
                                ntt.transform(rowBuf, false);
                                System.arraycopy(rowBuf, 0, uvecRow, dstBase + u * NTT64.N, NTT64.N);
                            }
                            for (int eh = 0; eh < NTT64.N; eh++) {
                                for (int u = 0; u <= maxU; u++) colBuf[u] = uvecRow[dstBase + u * NTT64.N + eh];
                                Arrays.fill(colBuf, maxU + 1, NTT64.N, 0);
                                ntt.transform(colBuf, false);
                                for (int uh = 0; uh < NTT64.N; uh++) {
                                    uvecRow[dstBase + uh * NTT64.N + eh] = colBuf[uh];
                                }
                            }
                        }
                    });
                    blockedTranspose(uvecRow, uvec2d, numStates, NTT2);

                    long tp2 = System.nanoTime();
                    nsU2D += tp2 - tp1;
                    // Pointwise inner products across k = 0..4095 parallelized on 16 cores
                    int kChunk = NTT2 / 16;
                    IntStream.range(0, 16).parallel().forEach(kc -> {
                        int k0 = kc * kChunk;
                        int k1 = k0 + kChunk;
                        for (int k = k0; k < k1; k++) {
                            int base = k * numStates;
                            for (int ti = 0; ti < nTarg; ti++) {
                                int a = targets[ti];
                                int sLowA = sigmaLow[a];
                                long acc = 0;
                                for (int idx = 0; idx < numStates; idx += 8) {
                                    acc += (long) psi2d[base + (idx ^ sLowA)] * uvec2d[base + idx];
                                    acc += (long) psi2d[base + ((idx + 1) ^ sLowA)] * uvec2d[base + idx + 1];
                                    acc += (long) psi2d[base + ((idx + 2) ^ sLowA)] * uvec2d[base + idx + 2];
                                    acc += (long) psi2d[base + ((idx + 3) ^ sLowA)] * uvec2d[base + idx + 3];
                                    acc += (long) psi2d[base + ((idx + 4) ^ sLowA)] * uvec2d[base + idx + 4];
                                    acc += (long) psi2d[base + ((idx + 5) ^ sLowA)] * uvec2d[base + idx + 5];
                                    acc += (long) psi2d[base + ((idx + 6) ^ sLowA)] * uvec2d[base + idx + 6];
                                    acc += (long) psi2d[base + ((idx + 7) ^ sLowA)] * uvec2d[base + idx + 7];
                                    acc %= mod;
                                }
                                raw2d[a][k] = (int) acc;
                            }
                        }
                    });

                    long tp3 = System.nanoTime();
                    nsDot += tp3 - tp2;
                    // INTT2D for each target a -> truncate to (maxU+1)*L -> uvMul with MSeries[r]
                    int[] mr = MSeries[r];
                    final int bF = b, rF = r;
                    IntStream.range(0, nTarg).parallel().forEach(ti -> {
                        int a = targets[ti];
                        int[] r2 = raw2d[a];
                        int[] colBuf = new int[NTT64.N];
                        int[] rowBuf = new int[NTT64.N];
                        for (int eh = 0; eh < NTT64.N; eh++) {
                            for (int uh = 0; uh < NTT64.N; uh++) colBuf[uh] = r2[uh * NTT64.N + eh];
                            ntt.transform(colBuf, true);
                            for (int u = 0; u <= maxU; u++) r2[u * NTT64.N + eh] = colBuf[u];
                        }
                        int[] rawTrim = new int[(maxU + 1) * L];
                        for (int u = 0; u <= maxU; u++) {
                            System.arraycopy(r2, u * NTT64.N, rowBuf, 0, NTT64.N);
                            ntt.transform(rowBuf, true);
                            System.arraycopy(rowBuf, 0, rawTrim, u * L, L);
                        }
                        cSeries[bF][a][rF] = uvMul(mr, rawTrim, maxU, mod);
                    });

                    long tp4 = System.nanoTime();
                    nsIntt += tp4 - tp3;
                    if (r < rMax) {
                        final int[][] srcAll = v;
                        final int[][] dstAll = tmp;
                        IntStream.rangeClosed(0, maxU).parallel().forEach(u -> {
                            int[] src = srcAll[u];
                            int[] dst = dstAll[u];
                            for (int idx = 0; idx < numStates; idx++) {
                                int[] dp = dOddPoly[bitOdd[idx]];
                                int off = idx * L;
                                for (int i = 0; i < L; i++) {
                                    long acc = 0;
                                    for (int j = 0; j <= i; j++) {
                                        acc += (long) src[off + j] * dp[i - j];
                                        if ((j & 7) == 7) acc %= mod;
                                    }
                                    dst[off + i] = (int) (acc % mod);
                                }
                            }
                        });
                        int[][] sw = v; v = tmp; tmp = sw;
                    }
                    nsDW += System.nanoTime() - tp4;
                }
            }
            System.out.printf(Locale.ROOT,
                    "  [W=%d rMax=%d profile] setup=%.2fs | VW=%.2fs u2d=%.2fs dot=%.2fs intt=%.2fs DW=%.2fs%n",
                    W, rMax, (tsPsi - ts0) / 1e9, nsVW / 1e9, nsU2D / 1e9, nsDot / 1e9, nsIntt / 1e9, nsDW / 1e9);
        }

        private static void blockedTranspose(int[] src, int[] dst, int rows, int cols) {
            final int B = 32;
            int rBlocks = rows / B;
            IntStream.range(0, rBlocks).parallel().forEach(rb -> {
                int r0 = rb * B;
                int[] tile = new int[B * B];
                for (int c0 = 0; c0 < cols; c0 += B) {
                    for (int i = 0; i < B; i++) {
                        System.arraycopy(src, (r0 + i) * cols + c0, tile, i * B, B);
                    }
                    for (int j = 0; j < B; j++) {
                        int dstOff = (c0 + j) * rows + r0;
                        for (int i = 0; i < B; i++) {
                            dst[dstOff + i] = tile[i * B + j];
                        }
                    }
                }
            });
        }

        int[] getCorr(int a, int b, int r) {
            // 0 <= a, b < W
            if (b <= halfB) return cSeries[b][a][r];
            return cSeries[W - 1 - b][W - 1 - a][r];
        }
    }

    // Extract exact [u^{0..maxU}] C_{2D}(r, s) at eps=0 from W=13 minus W=12, asserting all negative powers cancel!
    private static int[][] extractC2DMod(StripModData d13, StripModData d12, int rMax, long mod) {
        int[][] c2d = new int[rMax + 1][]; // stored flat [s * (MAX_U+1) + u]
        for (int r = 0; r <= rMax; r++) {
            int[] arr = new int[(MAX_M + 1) * (MAX_U + 1)];
            for (int s = 0; s <= MAX_M; s++) {
                int[] sum = new int[(MAX_U + 1) * L];
                for (int a = 0; a <= MAX_M - s; a++) {
                    int[] c13 = d13.getCorr(a + s, a, r);
                    for (int k = 0; k < sum.length; k++) {
                        int v = sum[k] + c13[k];
                        if (v >= mod) v -= (int) mod;
                        sum[k] = v;
                    }
                }
                for (int a = 0; a <= MAX_M - 1 - s; a++) {
                    int[] c12 = d12.getCorr(a + s, a, r);
                    for (int k = 0; k < sum.length; k++) {
                        int v = sum[k] - c12[k];
                        if (v < 0) v += (int) mod;
                        sum[k] = v;
                    }
                }
                for (int u = 0; u <= MAX_U - s; u++) {
                    int off = u * L;
                    // Assert negative powers of eps (t < u) cancelled completely!
                    for (int t = 0; t < u; t++) {
                        if (sum[off + t] != 0) {
                            throw new AssertionError("Uncancelled negative power in C_2D(r=" + r + ",s=" + s +
                                    ") at u=" + u + " eps^" + (t - u) + ": " + sum[off + t]);
                        }
                    }
                    arr[s * (MAX_U + 1) + u] = sum[off + u];
                }
            }
            c2d[r] = arr;
        }
        return c2d;
    }

    // ---------------------- Berlekamp-Massey & Rational GF Pole Extraction ----------------------

    private static int[] berlekampMassey(long[] s, int nTrain, long mod) {
        long[] C = new long[nTrain + 1];
        long[] B = new long[nTrain + 1];
        C[0] = 1;
        B[0] = 1;
        int lenC = 0, lenB = 0;
        int m = 1;
        long b = 1;
        for (int n = 0; n < nTrain; n++) {
            long d = s[n];
            for (int i = 1; i <= lenC; i++) {
                d = (d + C[i] * s[n - i]) % mod;
            }
            if (d == 0) {
                m++;
            } else {
                long[] T = Arrays.copyOf(C, lenC + 1);
                long coef = d * modInv(b, mod) % mod;
                int newLen = Math.max(lenC, lenB + m);
                for (int i = 0; i <= lenB; i++) {
                    long val = C[i + m] - coef * B[i] % mod;
                    if (val < 0) val += mod;
                    C[i + m] = val;
                }
                if (2 * lenC <= n) {
                    lenC = lenB + m;
                    B = T;
                    lenB = T.length - 1;
                    b = d;
                    m = 1;
                } else {
                    m++;
                }
            }
        }
        int deg = lenC;
        while (deg > 0 && C[deg] == 0) deg--;
        int[] out = new int[deg + 1];
        for (int i = 0; i <= deg; i++) out[i] = (int) C[i];
        return out;
    }

    // ---------------------- Complex Double Strip Solver (Mode 2A) ----------------------

    private static final class StripComplexData {
        final int W;
        final int maxU;
        final int numStates;
        final int halfB;
        final double[][][][] cRe; // [b][a][r][u]
        final double[][][][] cIm;

        StripComplexData(int W, int maxU, int rMax, double tr, double ti, double xr, double xi) {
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
            double[] xPowR = new double[maxHalf + 1];
            double[] xPowI = new double[maxHalf + 1];
            double[] gInvR = new double[maxHalf + 1];
            double[] gInvI = new double[maxHalf + 1];
            xPowR[0] = 1.0;
            for (int k = 1; k <= maxHalf; k++) {
                double re = xPowR[k - 1] * xr - xPowI[k - 1] * xi;
                double im = xPowR[k - 1] * xi + xPowI[k - 1] * xr;
                xPowR[k] = re;
                xPowI[k] = im;
                double dr = 1.0 - re, di = -im;
                double n2 = dr * dr + di * di;
                gInvR[k] = dr / n2;
                gInvI[k] = -di / n2;
            }

            double[] tPowR = new double[W + 1];
            double[] tPowI = new double[W + 1];
            tPowR[0] = 1.0;
            for (int k = 1; k <= W; k++) {
                tPowR[k] = tPowR[k - 1] * tr - tPowI[k - 1] * ti;
                tPowI[k] = tPowR[k - 1] * ti + tPowI[k - 1] * tr;
            }

            double[][] psiR_re = new double[maxU + 1][numStates];
            double[][] psiR_im = new double[maxU + 1][numStates];
            psiR_re[0][0] = 1.0;
            double[] lamR = new double[maxU + 1];
            double[] lamI = new double[maxU + 1];
            lamR[0] = 1.0;

            double[][] edgeH_re = new double[W - 1][numStates];
            double[][] edgeH_im = new double[W - 1][numStates];
            double[] curR = new double[numStates];
            double[] curI = new double[numStates];

            for (int u = 1; u <= maxU; u++) {
                Arrays.fill(curR, 0.0);
                Arrays.fill(curI, 0.0);
                double[][] nxtR = new double[W - 1][numStates];
                double[][] nxtI = new double[W - 1][numStates];
                for (int j = 0; j < W - 1; j++) {
                    int em = edgeMasks[j];
                    double[] pHr = (j == 0) ? null : edgeH_re[j - 1];
                    double[] pHi = (j == 0) ? null : edgeH_im[j - 1];
                    double[] pPr = psiR_re[u - 1];
                    double[] pPi = psiR_im[u - 1];
                    for (int idx = 0; idx < numStates; idx++) {
                        int src = idx ^ em;
                        if (pHr == null) {
                            curR[idx] += pPr[src];
                            curI[idx] += pPi[src];
                        } else {
                            curR[idx] += pPr[src] + pHr[src];
                            curI[idx] += pPi[src] + pHi[src];
                        }
                        nxtR[j][idx] = curR[idx];
                        nxtI[j][idx] = curI[idx];
                    }
                }
                edgeH_re = nxtR;
                edgeH_im = nxtI;
                lamR[u] = curR[0];
                lamI[u] = curI[0];
                for (int idx = 1; idx < numStates; idx++) {
                    int k = bitHalfEven[idx];
                    double rr = xPowR[k] * curR[idx] - xPowI[k] * curI[idx];
                    double ri = xPowR[k] * curI[idx] + xPowI[k] * curR[idx];
                    for (int v = 2; v < u; v += 2) {
                        double lr = lamR[v], li = lamI[v];
                        double pr = psiR_re[u - v][idx], pi = psiR_im[u - v][idx];
                        rr -= lr * pr - li * pi;
                        ri -= lr * pi + li * pr;
                    }
                    double gr = gInvR[k], gi = gInvI[k];
                    psiR_re[u][idx] = rr * gr - ri * gi;
                    psiR_im[u][idx] = rr * gi + ri * gr;
                }
            }

            // Compute muInv = (lam(u))^{-1} in u
            double[] muR = new double[maxU + 1];
            double[] muI = new double[maxU + 1];
            muR[0] = 1.0;
            for (int u = 1; u <= maxU; u++) {
                double sr = 0.0, si = 0.0;
                for (int v = 2; v <= u; v += 2) {
                    sr -= lamR[v] * muR[u - v] - lamI[v] * muI[u - v];
                    si -= lamR[v] * muI[u - v] + lamI[v] * muR[u - v];
                }
                muR[u] = sr;
                muI[u] = si;
            }

            // Compute V_W psiR
            double[][] vPr = new double[maxU + 1][numStates];
            double[][] vPi = new double[maxU + 1][numStates];
            for (int u = 0; u <= maxU; u++) {
                System.arraycopy(psiR_re[u], 0, vPr[u], 0, numStates);
                System.arraycopy(psiR_im[u], 0, vPi[u], 0, numStates);
            }
            for (int j = 0; j < W - 1; j++) {
                int em = edgeMasks[j];
                for (int u = maxU; u >= 1; u--) {
                    for (int idx = 0; idx < numStates; idx++) {
                        int src = idx ^ em;
                        vPr[u][idx] += vPr[u - 1][src];
                        vPi[u][idx] += vPi[u - 1][src];
                    }
                }
            }

            double[] normR = new double[maxU + 1];
            double[] normI = new double[maxU + 1];
            for (int u1 = 0; u1 <= maxU; u1++) {
                for (int u2 = 0; u1 + u2 <= maxU; u2++) {
                    double sr = 0.0, si = 0.0;
                    for (int idx = 0; idx < numStates; idx++) {
                        double ar = psiR_re[u1][idx], ai = psiR_im[u1][idx];
                        double br = vPr[u2][idx], bi = vPi[u2][idx];
                        sr += ar * br - ai * bi;
                        si += ar * bi + ai * br;
                    }
                    normR[u1 + u2] += sr;
                    normI[u1 + u2] += si;
                }
            }

            double[] normInvR = new double[maxU + 1];
            double[] normInvI = new double[maxU + 1];
            normInvR[0] = 1.0;
            for (int u = 1; u <= maxU; u++) {
                double sr = 0.0, si = 0.0;
                for (int v = 1; v <= u; v++) {
                    sr -= normR[v] * normInvR[u - v] - normI[v] * normInvI[u - v];
                    si -= normR[v] * normInvI[u - v] + normI[v] * normInvR[u - v];
                }
                normInvR[u] = sr;
                normInvI[u] = si;
            }

            double[][] mR = new double[rMax + 1][maxU + 1];
            double[][] mI = new double[rMax + 1][maxU + 1];
            mR[0] = normInvR;
            mI[0] = normInvI;
            for (int r = 1; r <= rMax; r++) {
                for (int u1 = 0; u1 <= maxU; u1++) {
                    for (int u2 = 0; u1 + u2 <= maxU; u2++) {
                        mR[r][u1 + u2] += mR[r - 1][u1] * muR[u2] - mI[r - 1][u1] * muI[u2];
                        mI[r][u1 + u2] += mR[r - 1][u1] * muI[u2] + mI[r - 1][u1] * muR[u2];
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

            this.cRe = new double[halfB + 1][W][rMax + 1][maxU + 1];
            this.cIm = new double[halfB + 1][W][rMax + 1][maxU + 1];

            IntStream.rangeClosed(0, halfB).parallel().forEach(b -> {
                int sLowB = sigmaLow[b];
                int[] targets = targetsOfB[b];
                double[][] vr = new double[maxU + 1][numStates];
                double[][] vi = new double[maxU + 1][numStates];
                for (int u = 0; u <= maxU; u++) {
                    for (int idx = 0; idx < numStates; idx++) {
                        int src = idx ^ sLowB;
                        vr[u][idx] = psiR_re[u][src];
                        vi[u][idx] = psiR_im[u][src];
                    }
                }

                for (int r = 0; r <= rMax; r++) {
                    for (int j = 0; j < W - 1; j++) {
                        int em = edgeMasks[j];
                        for (int u = maxU; u >= 1; u--) {
                            for (int idx = 0; idx < numStates; idx++) {
                                int src = idx ^ em;
                                vr[u][idx] += vr[u - 1][src];
                                vi[u][idx] += vi[u - 1][src];
                            }
                        }
                    }

                    double[][] rawR = new double[W][maxU + 1];
                    double[][] rawI = new double[W][maxU + 1];
                    for (int u1 = 0; u1 <= maxU; u1++) {
                        for (int u2 = 0; u1 + u2 <= maxU; u2++) {
                            for (int a : targets) {
                                int sLowA = sigmaLow[a];
                                double sr = 0.0, si = 0.0;
                                for (int idx = 0; idx < numStates; idx++) {
                                    int pIdx = idx ^ sLowA;
                                    double ar = psiR_re[u1][pIdx], ai = psiR_im[u1][pIdx];
                                    double br = vr[u2][idx], bi = vi[u2][idx];
                                    sr += ar * br - ai * bi;
                                    si += ar * bi + ai * br;
                                }
                                rawR[a][u1 + u2] += sr;
                                rawI[a][u1 + u2] += si;
                            }
                        }
                    }

                    for (int a : targets) {
                        double[] dstR = cRe[b][a][r];
                        double[] dstI = cIm[b][a][r];
                        for (int u1 = 0; u1 <= maxU; u1++) {
                            for (int u2 = 0; u1 + u2 <= maxU; u2++) {
                                dstR[u1 + u2] += mR[r][u1] * rawR[a][u2] - mI[r][u1] * rawI[a][u2];
                                dstI[u1 + u2] += mR[r][u1] * rawI[a][u2] + mI[r][u1] * rawR[a][u2];
                            }
                        }
                    }

                    if (r < rMax) {
                        for (int u = 0; u <= maxU; u++) {
                            for (int idx = 0; idx < numStates; idx++) {
                                int k = bitOdd[idx];
                                double dr = tPowR[k], di = tPowI[k];
                                double xr0 = vr[u][idx], xi0 = vi[u][idx];
                                vr[u][idx] = dr * xr0 - di * xi0;
                                vi[u][idx] = dr * xi0 + di * xr0;
                            }
                        }
                    }
                }
            });
        }

        void addScaledCorr(int a, int b, int r, double scale, double[] outR, double[] outI, int maxUOut) {
            int bi = b <= halfB ? b : W - 1 - b;
            int ai = b <= halfB ? a : W - 1 - a;
            double[] sr = cRe[bi][ai][r];
            double[] si = cIm[bi][ai][r];
            for (int u = 0; u <= maxUOut; u++) {
                outR[u] += scale * sr[u];
                outI[u] += scale * si[u];
            }
        }
    }

    private static double[][] evalRmComplex(double tr, double ti, double xr, double xi, int maxM, int rMax) {
        int maxU = 2 * maxM;
        StripComplexData d13 = new StripComplexData(maxM + 1, maxU, rMax, tr, ti, xr, xi);
        StripComplexData d12 = new StripComplexData(maxM, maxU, rMax, tr, ti, xr, xi);

        double[] sumR = new double[maxM + 1];
        double[] sumI = new double[maxM + 1];
        double[] cR = new double[maxU + 1];
        double[] cI = new double[maxU + 1];

        for (int r = 0; r <= rMax; r++) {
            for (int s = 0; s <= maxM; s++) {
                if (r == 0 && s == 0) continue;
                int uLim = maxU - s;
                Arrays.fill(cR, 0, uLim + 1, 0.0);
                Arrays.fill(cI, 0, uLim + 1, 0.0);
                for (int a = 0; a <= maxM - s; a++) d13.addScaledCorr(a + s, a, r, 1.0, cR, cI, uLim);
                for (int a = 0; a <= maxM - 1 - s; a++) d12.addScaledCorr(a + s, a, r, -1.0, cR, cI, uLim);
                double mult = (r == 0 || s == 0) ? 1.0 : 2.0;
                for (int m = s; m <= maxM; m++) {
                    int deg = 2 * m;
                    double pr = 0.0, pi = 0.0;
                    for (int d = s; d <= deg - s; d++) {
                        int d2 = deg - d;
                        pr += cR[d] * cR[d2] - cI[d] * cI[d2];
                        pi += cR[d] * cI[d2] + cI[d] * cR[d2];
                    }
                    sumR[m] += mult * pr;
                    sumI[m] += mult * pi;
                }
            }
        }
        return new double[][] { sumR, sumI };
    }

    private static double[] nevilleToZero(double[] xs, double[] ys) {
        int n = xs.length;
        double[] d = Arrays.copyOf(ys, n);
        for (int k = 1; k < n; k++) {
            for (int i = n - 1; i >= k; i--) {
                d[i] = (xs[i] * d[i - 1] - xs[i - k] * d[i]) / (xs[i] - xs[i - k]);
            }
        }
        return d; // d[n-1] is degree-(n-1) extrapolant at 0
    }

    public static void main(String[] args) throws IOException {
        Path verifierDir = Path.of("scripts", "theoremA-verify");
        if (!Files.isDirectory(verifierDir)) {
            throw new IllegalStateException("Run from the repository root containing scripts/theoremA-verify");
        }
        long t0 = System.nanoTime();
        StringBuilder json = new StringBuilder();
        json.append("{\n");
        json.append("  \"method\": \"2D open-strip transfer matrix (W=13 minus W=12) via linked-cluster vertical span identity\",\n");

        // 1. Sanity check W=2 analytical formula and real x=0.25 benchmark vs 3D cubic strip
        StripComplexData w2 = new StripComplexData(2, 2, 1, 0.5, 0.0, 0.25, 0.0);
        double[] c01_r0 = new double[3], unused = new double[3];
        w2.addScaledCorr(0, 1, 0, 1.0, c01_r0, unused, 2);
        double exp_r0 = (1.0 + 0.25) / (1.0 - 0.25); // 5/3
        double[] c01_r1 = new double[3];
        w2.addScaledCorr(0, 1, 1, 1.0, c01_r1, unused, 2);
        double exp_r1 = (2.0 * 0.5) / (1.0 - 0.25); // 4/3
        if (Math.abs(c01_r0[1] - exp_r0) > 1e-13 || Math.abs(c01_r1[1] - exp_r1) > 1e-13) {
            throw new AssertionError("W=2 sanity failed: r0=" + c01_r0[1] + " r1=" + c01_r1[1]);
        }

        double[][] real2d = evalRmComplex(0.5, 0.0, 0.25, 0.0, 12, 50);
        double x = 0.25;
        double exactR21 = (1 + 54*x + 293*Math.pow(x,2) + 472*Math.pow(x,3) + 293*Math.pow(x,4) + 54*Math.pow(x,5) + Math.pow(x,6))
                / (Math.pow(1 - x, 5) * (1 + x));
        if (Math.abs(real2d[0][2] - exactR21) > 1e-12) {
            throw new AssertionError("2D x=0.25 R21 mismatch: " + real2d[0][2] + " vs " + exactR21);
        }
        Path r81Path = verifierDir.resolve("r81_strip3d_results.json");
        double errVs3D_max = 0.0;
        boolean has3DBenchmark = Files.exists(r81Path);
        if (has3DBenchmark) {
            String txt = Files.readString(r81Path);
            int p0 = txt.indexOf("\"real_x025_benchmark\": [");
            int p1 = txt.indexOf("]", p0);
            String[] toks = txt.substring(p0 + "\"real_x025_benchmark\": [".length(), p1).split(",");
            for (int m = 0; m <= 8; m++) {
                double v3 = Double.parseDouble(toks[m].trim());
                double relDiff = Math.abs(real2d[0][m] - v3) / Math.max(1.0, Math.abs(v3));
                if (relDiff > errVs3D_max) errVs3D_max = relDiff;
            }
            if (errVs3D_max > 1e-12) {
                throw new AssertionError("2D vs 3D x=0.25 mismatch: max rel diff = " + errVs3D_max);
            }
        }
        if (has3DBenchmark) {
            System.out.printf(Locale.ROOT, "[Sanity] W=2 formula & 2D-vs-3D x=0.25 (m=0..8) max_rel_diff=%.3e PASSED (%.2fs)%n",
                    errVs3D_max, (System.nanoTime() - t0) / 1e9);
            json.append(String.format(Locale.ROOT, "  \"real_x025_max_rel_diff_vs_3d_m0_to_8\": %.4e,\n", errVs3D_max));
        } else {
            System.out.printf(Locale.ROOT, "[Sanity] W=2 formulas PASSED; 2D-vs-3D comparison SKIPPED (missing %s) (%.2fs)%n",
                    r81Path, (System.nanoTime() - t0) / 1e9);
            json.append("  \"real_x025_max_rel_diff_vs_3d_m0_to_8\": null,\n");
        }
        json.append("  \"real_x025_2d_m0_to_12\": [");
        for (int m = 0; m <= 12; m++) {
            json.append(String.format(Locale.ROOT, "%.17g%s", real2d[0][m], (m < 12 ? ", " : "")));
        }
        json.append("],\n");

        boolean bench = false;
        int mode2bPrimes = 1;
        for (int ai = 0; ai < args.length; ai++) {
            if ("--bench".equals(args[ai])) bench = true;
            else if ("--primes".equals(args[ai]) && ai + 1 < args.length) {
                mode2bPrimes = Integer.parseInt(args[++ai]);
            }
        }

        if (bench) {
            long p = 1000000321L;
            while (!BigInteger.valueOf(p).isProbablePrime(50)) p += 320;
            NTT64 ntt = new NTT64(p);
            ntt.selfCheck();
            long prim5 = 0;
            for (long g = 2; g < 200; g++) {
                long z = modPow(g, (p - 1) / 5, p);
                if (z != 1) { prim5 = z; break; }
            }
            long zeta = prim5, t0Root = modPow(zeta, 3, p);
            long tb0 = System.nanoTime();
            new StripModData(13, MAX_U, 5, t0Root, zeta, p, ntt);
            System.out.printf(Locale.ROOT, "BENCH W=13 rMax=5 total=%.3fs (prime=%d)%n", (System.nanoTime() - tb0) / 1e9, p);
            return;
        }

        // 2. Finite-field sample checks for a preselected polynomial, rMaxMod=82, r0=1..10.
        // Q(E)=(E-z)^25(E-z^2)^21(E-z^3)^17(E-z^4)^9 is not proved here to annihilate all r.
        int[] sectorExps = { 25, 21, 17, 9 };
        int degQ = 72;
        int nShifts = 10;
        int rMaxMod = degQ + nShifts; // 82

        json.append("  \"exact_mod_p_annihilator\": [\n");
        List<Long> primesList = new ArrayList<>();
        for (long cand = 1000000001L; primesList.size() < mode2bPrimes; cand += 320) {
            if (BigInteger.valueOf(cand).isProbablePrime(50)) primesList.add(cand);
        }

        for (int pi = 0; pi < primesList.size(); pi++) {
            long p = primesList.get(pi);
            NTT64 ntt = new NTT64(p);
            ntt.selfCheck();
            long prim5 = 0;
            for (long g = 2; g < 200; g++) {
                long z = modPow(g, (p - 1) / 5, p);
                if (z != 1) { prim5 = z; break; }
            }
            int maxExp = 2; // Test two distinct primitive fifth roots, e=1,2; not all four.
            json.append(String.format(Locale.ROOT, "    {\"prime\": %d, \"roots_tested\": [\n", p));
            for (int e = 1; e <= maxExp; e++) {
                long zeta = modPow(prim5, e, p);
                long t0Root = modPow(zeta, 3, p);
                if (t0Root * t0Root % p != zeta) throw new AssertionError("t0^2 != zeta");

                long tr0 = System.nanoTime();
                StripModData d13 = new StripModData(13, MAX_U, rMaxMod, t0Root, zeta, p, ntt);
                StripModData d12 = new StripModData(12, MAX_U, rMaxMod, t0Root, zeta, p, ntt);
                int[][] c2d = extractC2DMod(d13, d12, rMaxMod, p);

                long[][] fm = new long[MAX_M + 1][rMaxMod + 1];
                for (int r = 1; r <= rMaxMod; r++) {
                    int[] arr = c2d[r];
                    for (int s = 0; s <= MAX_M; s++) {
                        long mult = (s == 0) ? 1L : 2L;
                        int sOff = s * (MAX_U + 1);
                        for (int m = s; m <= MAX_M; m++) {
                            int deg = 2 * m;
                            long acc = 0;
                            for (int d = s; d <= deg - s; d++) {
                                acc = (acc + (long) arr[sOff + d] * arr[sOff + (deg - d)]) % p;
                            }
                            fm[m][r] = (fm[m][r] + mult * acc) % p;
                        }
                    }
                }

                // Construct annihilator Q(E) = sum_{j=0}^{72} q_j E^j
                long[] Q = new long[degQ + 1];
                Q[0] = 1;
                int curDeg = 0;
                for (int l = 1; l <= 4; l++) {
                    long root = modPow(zeta, l, p);
                    for (int rep = 0; rep < sectorExps[l - 1]; rep++) {
                        for (int j = curDeg + 1; j >= 1; j--) {
                            long val = Q[j - 1] - root * Q[j] % p;
                            if (val < 0) val += p;
                            Q[j] = val;
                        }
                        Q[0] = (p - root * Q[0] % p) % p;
                        curDeg++;
                    }
                }
                if (curDeg != degQ) throw new AssertionError("deg(Q) != 72");
                long qAt1 = 0;
                for (int j = 0; j <= degQ; j++) qAt1 = (qAt1 + Q[j]) % p;
                long expectedQAt1 = 1;
                for (int l = 1; l <= 4; l++) {
                    long oneMinusZL = (1 - modPow(zeta, l, p) + p) % p;
                    expectedQAt1 = expectedQAt1 * modPow(oneMinusZL, sectorExps[l - 1], p) % p;
                }
                if (qAt1 == 0 || qAt1 != expectedQAt1) {
                    throw new AssertionError("Q(1) mismatch: " + qAt1 + " vs " + expectedQAt1);
                }
                long invQAt1 = modInv(qAt1, p);

                // Exact Theorem A prediction: lim_{x -> zeta} (1 - x^5) R_{12,1}(x) = 256 * zeta^12 / (1 - zeta)^24
                long oneMinusZ = (1 - zeta + p) % p;
                long expectedNormLim = 256L * modPow(zeta, 12, p) % p * modInv(modPow(oneMinusZ, 24, p), p) % p;
                long expectedRes = (p - expectedNormLim) * zeta % p * modInv(5L, p) % p;

                for (int m = 0; m < MAX_M; m++) {
                    for (int r0 = 1; r0 <= nShifts; r0++) {
                        long acc = 0;
                        for (int j = 0; j <= degQ; j++) {
                            acc = (acc + Q[j] * fm[m][r0 + j]) % p;
                        }
                        if (acc != 0) {
                            throw new AssertionError("Nonzero annihilator output at m=" + m + " r0=" + r0 +
                                    " exp=" + e + " mod " + p + ": " + acc);
                        }
                    }
                }

                long[] normLimShifts = new long[nShifts];
                for (int r0 = 1; r0 <= nShifts; r0++) {
                    long acc = 0;
                    for (int j = 0; j <= degQ; j++) {
                        acc = (acc + Q[j] * fm[MAX_M][r0 + j]) % p;
                    }
                    long nl = acc * invQAt1 % p;
                    if (nl != expectedNormLim) {
                        throw new AssertionError("R121 annihilator limit mismatch at r0=" + r0 + " exp=" + e +
                                " mod " + p + ": actual=" + nl + " expected=" + expectedNormLim);
                    }
                    normLimShifts[r0 - 1] = nl;
                }

                double dtRoot = (System.nanoTime() - tr0) / 1e9;
                System.out.printf(Locale.ROOT,
                        "[Finite sample check p=%d exp=%d] zeta=%d | R_{0..11,1} A_m(1..10)==0 mod p | R_{12,1} A_m/Q(1)=%d matches prediction across r0=1..10 | no whole-sequence certification (%.2fs)%n",
                        p, e, zeta, expectedNormLim, dtRoot);
                System.out.flush();

                json.append(String.format(Locale.ROOT,
                        "      {\"zeta_exp\": %d, \"zeta_mod_p\": %d, \"Q_degree\": %d, \"shifts_verified\": %d, " +
                        "\"R0_to_R11_annihilated_exact\": true, \"R121_norm_limit_mod_p\": %d, " +
                        "\"expected_norm_limit_mod_p\": %d, \"residue_mod_p\": %d, \"elapsed_sec\": %.3f}%s\n",
                        e, zeta, degQ, nShifts, expectedNormLim, expectedNormLim, expectedRes, dtRoot,
                        (e < maxExp ? "," : "")));
            }
            json.append(String.format(Locale.ROOT, "    ]}%s\n", (pi + 1 < primesList.size() ? "," : "")));
        }
        json.append("  ],\n");

        double totalSec = (System.nanoTime() - t0) / 1e9;
        json.append(String.format(Locale.ROOT, "  \"total_elapsed_sec\": %.3f\n}\n", totalSec));
        Path outPath = verifierDir.resolve("r121_strip2d_results.json");
        Files.writeString(outPath, json.toString(), StandardCharsets.UTF_8);
        System.out.printf(Locale.ROOT, "DONE VerifyR121Strip2D in %.2fs -> %s%n", totalSec, outPath);
    }
}
