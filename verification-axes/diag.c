/* Exact diagonals of an elementary CA from a single seed on a 0 background.
   Usage: diag RULE SIDE N K   (SIDE = L or R, depths 0..N, times 0..2^K-1)
   Output per depth n: n  P(minimal eventual period, power-of-2 test + general)  T0(onset)  f(exponent of periodic part)
   Left  diagonal n: cell(t, -t+n);  D_n(t) = F(D_{n-2}(t-1), D_{n-1}(t-1), D_n(t-1))
   Right diagonal n: cell(t,  t-n);  D_n(t) = F(D_n(t-1), D_{n-1}(t-1), D_{n-2}(t-1)) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int lut[8];
static inline int F(int l, int c, int r) { return lut[4*l + 2*c + r]; }

/* least P (any integer) with x[t+P]==x[t] for t in [s, T-P), searched up to (T-s)/4; returns 0 if none */
static long min_period(const uint8_t *x, long T, long s) {
    long L = T - s;
    static long pdiv = 0; if (!pdiv) { char *e = getenv("PDIV"); pdiv = e ? atol(e) : 4; }
    for (long P = 1; P <= L/pdiv; P++) {
        if (memcmp(x + s, x + s + P, (size_t)(L - P)) == 0) return P;
    }
    return 0;
}
/* onset: least t0 such that x[t+P]==x[t] for all t in [t0, T-P) */
static long onset(const uint8_t *x, long T, long P) {
    long t = T - P - 1;
    while (t >= 0 && x[t] == x[t + P]) t--;
    return t + 1;
}
/* exponent f of a sequence of exact period P = 2^e given by one period y[0..P) */
static long exponent(uint8_t *y, long P) {
    long f = 0;
    for (;;) {
        /* reduce P to the minimal power-of-two period of y */
        while (P > 1 && memcmp(y, y + P/2, (size_t)(P/2)) == 0) P /= 2;
        if (P == 1) return f + (y[0] ? 1 : 0);
        f += P/2;
        for (long i = 0; i < P/2; i++) y[i] ^= y[i + P/2];
        P /= 2;
    }
}

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage\n"); return 1; }
    int rule = atoi(argv[1]); char side = argv[2][0]; int N = atoi(argv[3]); int K = (argv[4][0] == 'T') ? 0 : atoi(argv[4]);
    long T = (argv[4][0] == 'T') ? atol(argv[4] + 1) : (1L << K);
    for (int k = 0; k < 8; k++) lut[k] = (rule >> k) & 1;
    uint8_t *bg = malloc(T), *a = malloc(T), *b = malloc(T), *c = malloc(T), *y = malloc(T);
    bg[0] = 0; for (long t = 1; t < T; t++) bg[t] = F(bg[t-1], bg[t-1], bg[t-1]);
    memcpy(a, bg, T); memcpy(b, bg, T);      /* a = D_{n-2}, b = D_{n-1} */
    for (int n = 0; n <= N; n++) {
        c[0] = (n == 0);
        if (side == 'L') for (long t = 1; t < T; t++) c[t] = F(a[t-1], b[t-1], c[t-1]);
        else             for (long t = 1; t < T; t++) c[t] = F(c[t-1], b[t-1], a[t-1]);
        long P = min_period(c, T, T/2);
        long t0 = -1, f = -1; int pow2 = 0;
        if (P) {
            t0 = onset(c, T, P);
            pow2 = (P & (P-1)) == 0;
            if (pow2) { memcpy(y, c + T - P, P); f = exponent(y, P); }
        }
        printf("%d %ld %ld %ld %d\n", n, P, t0, f, pow2);
        fflush(stdout);
        uint8_t *tmp = a; a = b; b = c; c = tmp;
    }
    return 0;
}
