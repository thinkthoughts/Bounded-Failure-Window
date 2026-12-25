"""RLT-KF-004: independent computation for Theorem 7.6 (REGISTRATION.md, section 8). Python 3.10 standard library; imports no thesis,
Lean or RLT code. Usage: python3 -I orderings_independent.py     last line "RESULT PASS" iff every row passes."""
import math
import random
import sys
from fractions import Fraction as Q
from itertools import product

ok = True


def row(good, text):
    global ok
    ok &= bool(good)
    print("PASS " if good else "FAIL ", text, flush=True)


# ---------------------------------------------------------------- 1. cyclic time, exact rationals
N = 4
COS = [1, 0, -1, 0]                                   # cos(pi k/2)
SIN = [0, 1, 0, -1]


def circ(S):
    """Covariance matrix on Z/4 with spectrum S0, S1, S2, S3 = S1."""
    full = (S[0], S[1], S[2], S[1])
    c = [sum(full[k] * COS[k * t % N] for k in range(N)) / Q(N) for t in range(N)]
    return [[c[(i - j) % N] for j in range(N)] for i in range(N)]


def solve(A, b):
    """Gaussian elimination, exact; None for a singular matrix."""
    n = len(A)
    M = [list(r) + [x] for r, x in zip(A, b)]
    for i in range(n):
        p = next((r for r in range(i, n) if M[r][i] != 0), None)
        if p is None:
            return None
        M[i], M[p] = M[p], M[i]
        M[i] = [x / M[i][i] for x in M[i]]
        for r in range(n):
            if r != i and M[r][i] != 0:
                M[r] = [x - M[r][i] * y for x, y in zip(M[r], M[i])]
    return [r[-1] for r in M]


def error_exact(Ss, S, g):
    """E(Z - E[Z|Y])^2 for Z = sum g s, Y = s + noise, from the normal equations."""
    Cs, Cn = circ(Ss), circ(S)
    b = [sum(Cs[i][j] * g[j] for j in range(N)) for i in range(N)]
    a = solve([[x + y for x, y in zip(r, t)] for r, t in zip(Cs, Cn)], b)
    return sum(g[i] * b[i] for i in range(N)) - sum(a[i] * b[i] for i in range(N))


def power(g):
    return [sum(g[t] * COS[k * t % N] for t in range(N)) ** 2 + sum(g[t] * SIN[k * t % N] for t in range(N)) ** 2 for k in range(N)]


def spectral(Ss, S, g, h=lambda a, b: a * b / (a + b)):
    full = lambda T: (T[0], T[1], T[2], T[1])
    return sum(p * h(a, b) for p, a, b in zip(power(g), full(Ss), full(S))) / Q(N)


grid = [Q(1, 3), Q(1), Q(5, 2)]
targets = [(1, 0, 0, 0), (1, -1, 2, 0), (1, 1, 1, 1), (1, -1, 1, -1), (0, 3, -1, 2)]
specs = list(product(grid, repeat=3))
cases = same = 0
for Ss in specs:
    for S in specs:
        for g in targets:
            cases += 1
            same += error_exact(Ss, S, g) == spectral(Ss, S, g)
row(same == cases, f"1. Z/4: the normal equations give sum |g^|^2 S_s S/(S_s+S) exactly in {same} of {cases} cases")
probe = [(1, 1, 1, 1), (1, 0, -1, 0), (1, -1, 1, -1)]  # all power at frequency 0, at 1 and 3, at 2
agree = pairs = 0
for S1 in specs:
    for S2 in specs:
        pairs += 1
        ordered = all(a >= b for a, b in zip(S1, S2))
        two_sided = all(error_exact((Q(1), Q(2), Q(1, 2)), S1, g) >= error_exact((Q(1), Q(2), Q(1, 2)), S2, g) for g in probe)
        agree += ordered == two_sided
row(agree == pairs, f"4. Z/4: errors ordered for all probing targets iff the spectra are ordered, {agree} of {pairs} pairs")
rng = random.Random(20261224)
bad = 0
for _ in range(400):
    S2 = [Q(rng.randint(1, 9), rng.randint(1, 5)) for _ in range(3)]
    S1 = [x + Q(rng.randint(0, 9), rng.randint(1, 5)) for x in S2]
    Ss = [Q(rng.randint(1, 9), rng.randint(1, 5)) for _ in range(3)]
    g = [rng.randint(-4, 4) for _ in range(4)]
    bad += error_exact(Ss, S1, g) < error_exact(Ss, S2, g)
row(bad == 0, "4. Z/4: 400 dominated pairs with random targets, every error ordered")


# ---------------------------------------------------------------- 2. continuous time
def simpson(f, a, b, n):
    h = (b - a) / n
    return h / 3 * (f(a) + f(b) + sum((4 if i % 2 else 2) * f(a + i * h) for i in range(1, n)))


def line(f, n=20000):
    """Integral over the real line of an even function decaying like 1/w^2, by w = tan(x)."""
    return 2 * simpson(lambda x: f(math.tan(x)) / math.cos(x) ** 2, 0.0, math.pi / 2 - 1e-9, n)


def cholesky(A):
    n = len(A)
    L = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            s = A[i][j] - sum(map(float.__mul__, L[i][:j], L[j][:j]))
            if i == j:
                if s <= 0:
                    return None
                L[i][i] = math.sqrt(s)
            else:
                L[i][j] = s / L[j][j]
    return L


def exp_bins(rate, var, d, k):
    """Covariance of the integrals over two bins of width d, k bins apart, of a process with covariance var e^{-rate|t|}."""
    if k == 0:
        return 2 * var * (d / rate - (1 - math.exp(-rate * d)) / rate ** 2)
    return var * math.exp(-rate * (k - 1) * d) * ((1 - math.exp(-rate * d)) / rate) ** 2


def binned_error(lam, Sig, noise, T, n):
    """Error of s(0) given the observation integrated over n bins of [-T, T]."""
    d, var = 2 * T / n, Sig / lam
    c = [exp_bins(lam, var, d, k) + noise(d, k) for k in range(n)]
    L = cholesky([[c[abs(i - j)] for j in range(n)] for i in range(n)])
    E = lambda x: math.exp(-lam * x)
    b = [var * abs(E(abs(-T + i * d)) - E(abs(-T + (i + 1) * d))) / lam for i in range(n)]   # n even: no bin contains 0
    y = []
    for i in range(n):
        y.append((b[i] - sum(map(float.__mul__, L[i][:i], y))) / L[i][i])
    return var - sum(v * v for v in y)


lam, Sig, Pi = 1.0, 1.0, 4.0
exact = Sig / math.sqrt(lam ** 2 + 2 * Sig * Pi)
quad = line(lambda w: (a := 2 * Sig / (lam ** 2 + w * w)) * (1 / Pi) / (a + 1 / Pi)) / (2 * math.pi)
row(abs(exact - quad) < 1e-8, f"2. white noise: integral of h is Sigma/sqrt(lam^2 + 2 Sigma Pi) = {exact:.8f}")
white = lambda d, k: d / Pi if k == 0 else 0.0
errs = [binned_error(lam, Sig, white, 4.0, n) - exact for n in (40, 80, 160, 320)]
row(all(e > 0 for e in errs) and all(3.3 < a / b < 4.7 for a, b in zip(errs, errs[1:])) and errs[-1] < 2e-3,
    "2. white noise: binned observations on [-4, 4] approach it from above, second order: " + ", ".join(f"{e:.1e}" for e in errs))
v, tau = 0.5, 0.5
ouS = lambda v, tau: lambda w: 2 * v * tau / (1 + (tau * w) ** 2)
quad2 = line(lambda w: (a := 2 * Sig / (lam ** 2 + w * w)) * (b := ouS(v, tau)(w)) / (a + b)) / (2 * math.pi)
errs = [binned_error(lam, Sig, lambda d, k: exp_bins(1 / tau, v, d, k), 5.0, n) - quad2 for n in (50, 100, 200, 400)]
row(all(e > 0 for e in errs) and all(a > 1.6 * b for a, b in zip(errs, errs[1:])) and errs[-1] < 6e-3,
    f"2. Ornstein-Uhlenbeck noise: the same towards {quad2:.6f}: " + ", ".join(f"{e:.1e}" for e in errs))

# ---------------------------------------------------------------- 3. covariances
worst = max(abs(2 * simpson(lambda t: (Sig / lam) * math.exp(-lam * t) * math.cos(w * t), 0, 40, 40000) - 2 * Sig / (lam ** 2 + w * w))
            for w in (0.0, 0.7, 3.0))
row(worst < 1e-9, f"3. KE-X2: the transform of (Sigma/lam) e^(-lam|t|) is 2 Sigma/(lam^2 + w^2), largest difference {worst:.1e}")


def re_product(a, b, c, d, w):
    if w == 0:
        return (b - a) * (d - c)
    return ((math.sin(b * w) - math.sin(a * w)) * (math.sin(d * w) - math.sin(c * w))
            + (math.cos(a * w) - math.cos(b * w)) * (math.cos(c * w) - math.cos(d * w))) / w ** 2


worst = 0.0
for a, b, c, d in ((0, 1, 0, 1), (0, 2, 1, 3), (0, 1, 2, 3), (1, 0, 0, 2)):
    sgn = (1 if b >= a else -1) * (1 if d >= c else -1)
    overlap = sgn * max(0, min(max(a, b), max(c, d)) - max(min(a, b), min(c, d)))
    A = 400 * math.pi                                  # integer endpoints: the tail oscillates about its mean value m/w^2
    m = (b == d) + (a == c) - (b == c) - (a == d)
    val = 2 * (simpson(lambda w: re_product(a, b, c, d, w), 0, A, 80000) + m / A) / (2 * math.pi)
    worst = max(worst, abs(val - overlap))
row(worst < 1e-5, f"3. KE-B2: unit white noise over two intervals has covariance their signed overlap, largest difference {worst:.1e}")

# ---------------------------------------------------------------- 4. added noise and separation
n, d = 60, 0.1
zero_freq = lambda tau: lambda d, k: exp_bins(1 / tau, 1 / (2 * tau), d, k)       # S = 1/(1 + tau^2 w^2), Proposition 7.7(b)
diff = lambda f, g: [[f(d, abs(i - j)) - g(d, abs(i - j)) for j in range(n)] for i in range(n)]
row(cholesky(diff(zero_freq(0.3), zero_freq(0.9))) is not None and cholesky(diff(zero_freq(0.9), zero_freq(0.3))) is None,
    "4. dominated pair (matched zero frequency): the covariance difference is positive definite in one direction only")
matched = lambda tau: lambda d, k: exp_bins(1 / tau, 1.0, d, k)
row(cholesky(diff(matched(0.3), matched(0.9))) is None and cholesky(diff(matched(0.9), matched(0.3))) is None,
    "4. NC-E04 crossing pair (matched variance): it is indefinite in both directions")


def gap(w0, L):
    """Difference of the errors of the targets g(u) = exp(-u^2/2L^2) cos(w0 u) for the matched-variance pair, per unit |g^|^2 mass."""
    g2 = lambda w: (math.exp(-(L * (w - w0)) ** 2 / 2) + math.exp(-(L * (w + w0)) ** 2 / 2)) ** 2
    h = lambda S: lambda w: (a := 2 * Sig / (lam ** 2 + w * w)) * S(w) / (a + S(w))
    lo, hi = max(0.0, w0 - 8 / L), w0 + 8 / L
    return simpson(lambda w: g2(w) * (h(ouS(1.0, 0.3))(w) - h(ouS(1.0, 0.9))(w)), lo, hi, 4000)


row(gap(0.0, 10.0) < 0 < gap(6.0, 10.0), "4. NC-E04: a slow target separates the pair in one direction, a fast one in the other")

# ---------------------------------------------------------------- 5. controls
row(spectral((Q(1), Q(0), Q(1)), (Q(1), Q(1), Q(1)), (1, 0, -1, 0)) == spectral((Q(1), Q(0), Q(1)), (Q(1), Q(9), Q(1)), (1, 0, -1, 0)) == 0,
    "NC-E01 where S_s = 0 the errors do not see the noise spectrum")
row(error_exact((Q(1),) * 3, (Q(2),) * 3, (1, 0, 0, 0)) == Q(2, 3), "NC-E02 with U = s the error of a 'garbling' is 0, below 2/3 for the better observation")
V = line(lambda w: re_product(0, 1, 0, 1, w) * 2 / (1 + w * w)) / (2 * math.pi)
row(abs(V - exp_bins(1.0, 1.0, 1.0, 0)) < 1e-6 and 2 / (1 + 100.0) < V < 2, f"NC-E03 white density {V:.6f} has the same variance over [0, 1] as density 2/(1 + w^2), and crosses it")
g = (1, -1, 2, 0)
alt = [spectral((Q(1),) * 3, (Q(1),) * 3, g, h) for h in (lambda a, b: a * b / (a + 2 * b), lambda a, b: b, lambda a, b: a * b)]
row(all(x != error_exact((Q(1),) * 3, (Q(1),) * 3, g) for x in alt), "NC-E05 the altered densities S_sS/(S_s+2S), S and S_sS are rejected")
row(all(Q(0) * x / (0 + x) == 0 for x in (Q(1), Q(2))), "NC-E06 for S_s = 0 the map is constant")
row(circ((Q(1), Q(-3), Q(1)))[0][0] < 0, "NC-E07 a spectrum negative at one frequency gives a negative variance here")
print("RESULT", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
