"""RLT-KF-005: independent computation of the registered statements and controls. Python 3.10 standard library; no code or data shared
with the Lean files.

Part A, exact: rational linear algebra on cyclic time Z_m. A stationary process is a circulant covariance, a linear garbling an m x m
matrix G, a time-invariant one a circulant. The equation Cov(s, G Y2) = Cov(s, Y1) is solved, not checked for one candidate, so the
dimension of its solution set shows uniqueness and its loss. Every frequency of Z_m has positive mass and every circulant is both a
"measure" and a "transfer function": the gap between the classes M and T, and "almost everywhere", are invisible here and are the
business of parts B and C.
Part B, exact: filters with finitely many impulses at integer delays, causal or not, on the integers.
Part C, numerical: continuous time, time domain against frequency domain.
Part D, exact: the registered controls.
Usage: python3 -I garbling_independent.py     last line "RESULT PASS" iff every row passes"""
import cmath
import math
import sys
from fractions import Fraction as F

ok = True


def row(good, text):
    global ok
    ok &= bool(good)
    print(f"{'PASS' if good else 'FAIL'}  {text}")


# exact linear algebra
def mul(a, b):
    bt = list(zip(*b))
    return [[sum(x * y for x, y in zip(r, c)) for c in bt] for r in a]


add = lambda a, b: [[x + y for x, y in zip(r, s)] for r, s in zip(a, b)]
scal = lambda c, a: [[c * x for x in r] for r in a]
sub = lambda a, b: add(a, scal(-1, b))
tr = lambda a: [list(r) for r in zip(*a)]
eye = lambda m: [[F(i == j) for j in range(m)] for i in range(m)]
zero = lambda m: [[F(0)] * m for _ in range(m)]


def solve(rows, rhs):
    """Row reduction: (consistent, rank, one solution with free variables zero)."""
    a = [list(r) + [b] for r, b in zip(rows, rhs)]
    n, rank, piv = len(rows[0]), 0, []
    for c in range(n):
        p = next((i for i in range(rank, len(a)) if a[i][c] != 0), None)
        if p is None:
            continue
        a[rank], a[p] = a[p], a[rank]
        d = a[rank][c]
        a[rank] = [x / d for x in a[rank]]
        for i in range(len(a)):
            if i != rank and a[i][c] != 0:
                f = a[i][c]
                a[i] = [x - f * y for x, y in zip(a[i], a[rank])]
        piv.append(c)
        rank += 1
    x = [F(0)] * n
    for i, c in enumerate(piv):
        x[c] = a[i][n]
    return all(r[n] == 0 for r in a[rank:]), rank, x


def det(a):
    a, d = [list(r) for r in a], F(1)
    for c in range(len(a)):
        p = next((i for i in range(c, len(a)) if a[i][c] != 0), None)
        if p is None:
            return F(0)
        if p != c:
            a[c], a[p], d = a[p], a[c], -d
        d *= a[c][c]
        for i in range(c + 1, len(a)):
            f = a[i][c] / a[c][c]
            a[i] = [x - f * y for x, y in zip(a[i], a[c])]
    return d


# circulants with rational spectral projections: m = 3, 4, 6
COS = {(3, 0): 1, (3, 1): F(-1, 2), (3, 2): F(-1, 2), (4, 0): 1, (4, 1): 0, (4, 2): -1, (4, 3): 0,
       (6, 0): 1, (6, 1): F(1, 2), (6, 2): F(-1, 2), (6, 3): -1, (6, 4): F(-1, 2), (6, 5): F(1, 2)}
mult = lambda m, k: 1 if k == 0 or 2 * k == m else 2


def cov(m, spectrum):
    """Covariance with the value spectrum[k] at the frequencies +-2 pi k/m."""
    c = [sum(F(mult(m, k), m) * s * COS[m, k * j % m] for k, s in enumerate(spectrum)) for j in range(m)]
    return [[c[(i - j) % m] for j in range(m)] for i in range(m)]


def spectrum(m, a):
    """Spectrum of a symmetric circulant, or None."""
    if any(a[i][j] != a[(i + 1) % m][(j + 1) % m] or a[i][j] != a[j][i] for i in range(m) for j in range(m)):
        return None
    return [sum(a[0][j] * COS[m, k * j % m] for j in range(m)) for k in range(m // 2 + 1)]


print("== A. cyclic time, exact (KI-X1, X2, H1, H2, I, B, N1, N2)")
for m, signals in ((3, ([2, 5], [0, 3], [4, 0])), (4, ([1, 2, 3], [1, 0, 2], [0, 0, 5], [1, 2, 0])),
                   (6, ([3, 1, 4, 1], [3, 1, 0, 0], [0, 2, 0, 1], [0, 0, 0, 0]))):
    for ss in signals:
        cs, holes = cov(m, ss), sum(mult(m, k) for k, v in enumerate(ss) if v == 0)
        # class L: unknown G, equations (Cs G^T)[i][j] = Cs[i][j]; block diagonal over the rows of G
        r = [solve(cs, [cs[i][j] for i in range(m)]) for j in range(m)]
        dim_l = sum(m - x[1] for x in r)
        g_l = [x[2] for x in r]
        # class T: unknown circulant g, (g * Y)(j) = sum_u g[u] Y(j - u)
        c = solve([[cs[i][-u % m] for u in range(m)] for i in range(m)], [cs[i][0] for i in range(m)])
        unique_t = c[1] == m and c[2] == [F(u == 0) for u in range(m)]
        good = all(x[0] for x in r) and c[0] and dim_l == m * holes and m - c[1] == holes and (holes > 0 or (g_l == eye(m) and unique_t))
        row(good, f"Z_{m}, signal spectrum {ss}: solutions of the cross-covariance equation, dimension {dim_l} (all linear G), "
                  f"{m - c[1]} (time-invariant); zeros of the spectrum {holes}" + ("; G = identity" if holes == 0 else ""))
for m, ss, s1, s2 in ((6, [3, 1, 4, 1], [5, 2, 2, 7], [1, 2, 1, 3]), (4, [1, 2, 3], [1, 1, 1], [1, 2, F(1, 2)]), (3, [2, 5], [F(1, 3), 4], [F(1, 3), 1])):
    n = sub(add(cov(m, ss), cov(m, s1)), add(cov(m, ss), cov(m, s2)))
    d = spectrum(m, n)
    psd = all(v >= 0 for v in d)
    row(d == [F(a) - b for a, b in zip(s1, s2)] and psd == all(a >= b for a, b in zip(s1, s2)),
        f"Z_{m}, G = identity: the added noise needs the spectrum {[str(v) for v in d]} = S1 - S2; a covariance: {psd}")
m, ss, s1, s2, g = 6, [3, 1, 4, 1], [9, 9, 9, 9], [1, 2, 1, 3], [F(1), F(1, 2), F(0), F(0), F(0), F(1, 2)]     # symmetric filter
G = [[g[(i - j) % m] for j in range(m)] for i in range(m)]
h = spectrum(m, G)
rest = sub(add(cov(m, ss), cov(m, s1)), mul(mul(G, add(cov(m, ss), cov(m, s2))), tr(G)))
row(spectrum(m, rest) == [a + b - x * x * (a + c) for a, b, c, x in zip(ss, s1, s2, h)] and G != eye(m),
    "Z_6, a filter H other than 1: spectrum of what is left for n = S_s + S1 - |H|^2 (S_s + S2) (KI-B)")

print("== B. impulses at integer delays, signal covariance q^|t|, exact (KI-M2, KI-P)")
q = F(1, 2)
for lo, hi in ((0, 5), (-3, 3)):
    taus = list(range(lo, hi + 1))
    gram = [[q ** abs(a - b) for b in taus] for a in taus]
    d = det(gram)
    s = solve(gram, [q ** abs(a) for a in taus])
    row(d == (1 - q * q) ** (len(taus) - 1) and s[0] and s[2] == [F(t == 0) for t in taus],
        f"delays {lo}..{hi}: the only weights with Cov(s, h * s) = Cov(s, s) are those of the impulse; determinant {d}")
cos6 = lambda t: COS[6, t % 6]
gram = [[F(cos6(a - b)) for b in range(6)] for a in range(6)]
r = solve(gram, [F(cos6(a)) for a in range(6)])
row(r[0] and r[1] == 2, f"contrast, a signal with one spectral line: rank {r[1]} of 6, so causal weights other than the impulse exist")

print("== C. continuous time, numerical (KI-X1, M1, B, U and the control signal)")


def simpson(f, a, b, n):
    w = (b - a) / n
    return w / 3 * (f(a) + f(b) + 4 * math.fsum(f(a + (i + .5) * w * 2) for i in range(n // 2)) + 2 * math.fsum(f(a + i * w * 2) for i in range(1, n // 2)))


lam, sig = 1.3, .8
r = lambda t: sig / lam * math.exp(-lam * abs(t))
Ss = lambda w: 2 * sig / (lam ** 2 + w * w)
ft = lambda a, b, w: complex(b - a) if w == 0 else (cmath.exp(1j * b * w) - cmath.exp(1j * a * w)) / (1j * w)


def R(a, b):
    """Integral of r over [a, b]."""
    p = lambda t: math.copysign(sig / lam ** 2 * (1 - math.exp(-lam * abs(t))), t)
    return p(b) - p(a)


worst = 0.
for a, b, c, d, tau in ((1, 0, 1, 0, 0), (0, 0, 1, 1, .7), (.5, 1.1, 2., -.4, 1.5), (0, 1, .6, 0, 0), (-1, 0, 1, .3, -2.)):
    # h = a delta + b e^{-cu} du on u >= 0 + d delta_tau (the last case is not causal)
    H = lambda w: a + b / (c + 1j * w) + d * cmath.exp(-1j * w * tau)
    for t, lo, hi in ((0, 0, 1), (.4, -1, .5), (-1.2, .2, 2.2)):
        td = a * R(lo - t, hi - t) + d * R(lo - tau - t, hi - tau - t)
        if b:       # split at the kinks of the integrand
            cuts = sorted({0., 40., *(x for x in (lo - t, hi - t) if 0 < x < 40)})
            td += b * sum(simpson(lambda u: math.exp(-c * u) * R(lo - u - t, hi - u - t), p, z, 4000) for p, z in zip(cuts, cuts[1:]))
        fd = simpson(lambda w: (H(w) * ft(lo, hi, w) * cmath.exp(-1j * t * w)).real * Ss(w), 0, 600, 60000) / math.pi
        worst = max(worst, abs(td - fd))
row(worst < 1e-5, f"cross moments E[s(t) (h*Y)(I)], time domain against Re(H 1_I e^(-itw)) S_s: largest gap {worst:.1e} in 15 cases")
worst, s2 = 0., .9
for a, d, tau, L in ((1, 0, 0, 1), (.6, .7, .3, 1.), (1.2, -.5, 2., 1.5)):
    V = lambda x: simpson(lambda v: (L - abs(v)) * r(v - x), -L, L, 4000) if x == 0 else sum(
        simpson(lambda v: (L - abs(v)) * r(v - x), p, z, 2000) for p, z in zip(*(lambda k: (k, k[1:]))(sorted({-L, 0., L, *([x] if abs(x) < L else [])}))))
    td = (a * a + d * d) * V(0) + 2 * a * d * V(tau) + s2 * ((a * a + d * d) * L + 2 * a * d * max(L - tau, 0))
    # the white part: |H|^2 = a^2 + d^2 + 2ad cos(tau w), constant part in closed form, the rest by quadrature and its tail bound 1/W
    fd = simpson(lambda w: abs(a + d * cmath.exp(-1j * w * tau)) ** 2 * abs(ft(0, L, w)) ** 2 * Ss(w), 0, 400, 40000) / math.pi
    fd += s2 * ((a * a + d * d) * L + simpson(lambda w: 2 * a * d * math.cos(tau * w) * abs(ft(0, L, w)) ** 2, 0, 3000, 300000) / math.pi)
    worst = max(worst, abs(td - fd))
row(worst < 2e-4, f"variance of (h*Y)(I), time domain against |H|^2 |1_I|^2 (S_s + S2): largest gap {worst:.1e} in 3 cases")
K = lambda u: 1. if u == 0 else 2 * (1 - math.cos(u)) / (u * u)
worst = 0.
for w in (0., .25, .5, .75, 1.5, 2.5):
    v = 2 * simpson(lambda u: K(u) * math.cos(u * w), 0, 4000, 400000) + (4 / 4000 if w == 0 else 0)
    worst = max(worst, abs(v - 2 * math.pi * max(1 - abs(w), 0)))
row(worst < 1e-4, f"control signal: transform of 2(1 - cos u)/u^2 is 2 pi (1 - |w|)+, zero outside the band: largest gap {worst:.1e}")
bump = lambda e: simpson(lambda w: abs(ft(0, 1, w)) ** 2 * (Ss(w) + 1), -e, e, 200) / (2 * math.pi)
v = [bump(10. ** -k) for k in (1, 2, 3, 4)]
row(all(y < x / 9 for x, y in zip(v, v[1:])) and v[-1] < 1e-4, f"NC-I06: H changed by 1 on [-e, e] moves Z(I) by {', '.join(f'{x:.0e}' for x in v)} in mean square: nothing for one frequency")

print("== D. registered controls on cyclic time, exact")


def joint(m, cs, G, y2, cn, cns, cny):
    """Covariances (s, Y') and (Y', Y') of Y' = G Y2 + n, with Cov(n), Cov(n, s), Cov(n, Y2) given; Cov(Y2, s) = Cs."""
    cross = add(mul(cs, tr(G)), tr(cns))
    x = mul(G, tr(cny))
    return cross, add(add(mul(mul(G, y2), tr(G)), cn), add(x, tr(x)))


m, O, I6 = 6, zero(6), eye(6)
one, two = cov(m, [1] * 4), cov(m, [2] * 4)
x, y = joint(m, O, O, two, one, O, O)
row(x == O and y == one, "NC-I01: no signal, h = 0, n white of density 1: law of theta_1; S1 - S2 = -1")
ss = [3, 1, 0, 0]
cs, band, off = cov(m, ss), cov(m, [1, 1, 0, 0]), cov(m, [0, 0, 1, 1])
x, y = joint(m, cs, band, add(cs, one), off, O, O)
row(x == cs and y == add(cs, one) and band != I6, "NC-I02: signal in a band, H = 1 there and 0 outside, n outside the band: law of theta_1 with H other than 1, S_n other than S1 - S2 = 0")
cs = cov(m, [3, 1, 4, 1])
y2 = add(cs, one)
x, y = joint(m, cs, O, y2, y2, cs, y2)
row(x == cs and y == y2 and cs != O, "NC-I03: h = 0, n = Y2: law of theta_1; Cov(n, s) = Cs is not zero")
x, y = joint(m, cs, I6, y2, scal(4, one), O, scal(-2, one))
row(x == cs and y == y2, "NC-I04: h = delta, n = -2 N2: law of theta_1; Cov(n, s) = 0, Cov(n, Y2) = -2 S2, S_n = 4 S2 in place of 0")
x, y = joint(m, cs, scal(-1, I6), y2, O, O, O)
row(x == scal(-1, cs) and x != cs and y == y2, "NC-I05: h = -delta, n = 0: Y' has its law, the pair (s, Y') has not")
x, y = joint(m, cs, I6, y2, one, O, O)
row(x == cs and y == add(cs, two) and spectrum(m, one) == [1] * 4 and spectrum(m, sub(one, two)) == [-1] * 4,
    "PC-I and NC-I07: densities 2 and 1, h = delta, S_n = 1 = S1 - S2; the reversed difference is -1, no spectrum")
print("RESULT", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
