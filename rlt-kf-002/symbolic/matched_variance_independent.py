"""RLT-KF-002: independent check of Proposition 6.10 and Counterexample 6.11.

Standard library only: no SymPy, no mpmath, no Lean, and no upstream or earlier RLT code. Formulas are transcribed from
thesis/Thesis_Draft_full.md section 6.2.
Part 1  exact arithmetic in Q(sqrt D): printed closed forms put into the printed equations.
Part 2  exact decisions on random rationals: inequalities with one square root are decided by squaring rationals.
Part 3  high precision (decimal, 120 digits): the two ratio asymptotics, with the ordinary limits shown apart from them.
Part 4  altered formulas (REGISTRATION.md section 5) that must come out wrong.
Part 5  supporting evidence for the PREMISE that this root is the optimal error: a Wiener-filter value derived here from
        the spectra, and the exact Gaussian conditional variance of the state given finitely many samples of y.
        Agreement supports the premise; it proves nothing about the stochastic model, and nothing physical.
Usage: python3 -I matched_variance_independent.py     exit 0 and a last line "RESULT PASS" iff every row is as expected
"""
import math
import random
import sys
from decimal import Decimal, getcontext
from fractions import Fraction as Fr

getcontext().prec = 120
rng = random.Random(62002)
bad = 0


def row(name, good, note=""):
    global bad
    bad += not good
    print(f"{'PASS' if good else 'FAIL'}  {name}{'  ' + note if note else ''}")


class Q:
    """a + b*sqrt(D) with rational a, b and a fixed rational D > 0 (exact; zero test handles a square D)."""

    def __init__(s, a, b, D):
        s.a, s.b, s.D = Fr(a), Fr(b), Fr(D)

    def _c(s, o):
        return o if isinstance(o, Q) else Q(o, 0, s.D)

    def __add__(s, o):
        o = s._c(o)
        return Q(s.a + o.a, s.b + o.b, s.D)

    __radd__ = __add__

    def __neg__(s):
        return Q(-s.a, -s.b, s.D)

    def __sub__(s, o):
        return s + (-s._c(o))

    def __rsub__(s, o):
        return s._c(o) - s

    def __mul__(s, o):
        o = s._c(o)
        return Q(s.a * o.a + s.b * o.b * s.D, s.a * o.b + s.b * o.a, s.D)

    __rmul__ = __mul__

    def inv(s):
        n = s.a ** 2 - s.b ** 2 * s.D
        if n == 0:                       # D is a square and the conjugate vanishes: evaluate rationally
            r = isqrt_fr(s.D)
            return Q(1 / (s.a + s.b * r), 0, s.D)
        return Q(s.a / n, -s.b / n, s.D)

    def __truediv__(s, o):
        return s * s._c(o).inv()

    def __rtruediv__(s, o):
        return s._c(o) * s.inv()

    def sign(s):
        """Sign of a + b*sqrt(D), decided by comparing squares."""
        x, y = s.a, s.b
        if x >= 0 and y >= 0:
            return int(x > 0 or (y > 0 and s.D > 0))
        if x <= 0 and y <= 0:
            return -int(x < 0 or (y < 0 and s.D > 0))
        d = x * x - y * y * s.D
        return 0 if d == 0 else (1 if d > 0 else -1) * (1 if x > 0 else -1)


def isqrt_fr(d):
    n, m = math.isqrt(d.numerator), math.isqrt(d.denominator)
    assert n * n == d.numerator and m * m == d.denominator
    return Fr(n, m)


A = lambda l, t: (1 - l * t) ** 2 / t
B = lambda l, S, v: 4 * (S + l * v)
C = lambda S, v: 4 * S * v
Pmax = lambda l, S, v: S * v / (S + l * v)
AR = lambda l, S, v, r: (C(S, v) - B(l, S, v) * r) / r ** 2


def P(a, b, c, k=4):
    """2C/(B + sqrt(B^2 + 4AC)); k is altered in one control."""
    return 2 * c / Q(b, 1, b * b + k * a * c)


def Pt(l, S, v, t):
    return P(A(l, t), B(l, S, v), C(S, v))


def taus(l, S, v, r, k=4):
    a = AR(l, S, v, r)
    D = a * (k * l + a)
    return Q(2 * l + a, -1, D) / (2 * l * l), Q(2 * l + a, 1, D) / (2 * l * l)


def rnd(lo=-3, hi=3):
    """A random positive rational, log-uniform over the decades given."""
    return Fr(rng.randint(1000, 9999), 1000) * Fr(10) ** rng.randint(lo, hi - 1)


def cmpP(l, S, v, t, r):
    """Sign of P(t) - r from the printed closed form."""
    return (Pt(l, S, v, t) - r).sign()


# ---------------------------------------------------------------- Part 1 and 2
N = 4000
f = dict.fromkeys("Q1 R1 R2 R3 M1 U1 U2 U3 P1 P2 S1 S3 W1 W2 W3 W4 W5 E1 X4".split(), 0)
members = 0
for i in range(N):
    l, S, v, t = rnd(), rnd(), rnd(), rnd()
    if i % 8 == 0:
        t = 1 / l
    a, b, c, pm = A(l, t), B(l, S, v), C(S, v), Pmax(l, S, v)
    p = Pt(l, S, v, t)
    # KT-Q1: -tau R_v (Riccati right-hand side) = quadratic, at a random P
    x, Rv = rnd(), 2 * S + 2 * v / t
    f["Q1"] += -t * Rv * (-2 * l * x + 2 * S - ((1 / t - l) * x + 2 * S) ** 2 / Rv) != a * x * x + b * x - c
    f["R1"] += (a * p * p + b * p - c).sign() != 0 or p.sign() != 1
    # exactly one positive root: the quadratic is negative at 0 and has positive slope 2Ax + B on x >= 0
    f["R2"] += not (-c < 0 and a >= 0 and b > 0)
    if a == 0:
        f["R3"] += (p - c / b).sign() != 0 or t != 1 / l
    else:
        D = b * b + 4 * a * c
        f["R3"] += t == 1 / l or (Q(-b, 1, D) / (2 * a) - p).sign() != 0
    # P compared at two points of A: the quadratic of the larger A is positive at P(A), so its root is smaller
    a2 = a + rnd()
    f["M1"] += (a2 * p * p + b * p - c).sign() != 1
    s = rnd()
    s, u = sorted((s, 1 / (l * l * s) if i % 5 == 0 else rnd()))    # one draw in five is a reciprocal pair
    if s != u:
        if u <= 1 / l:
            f["U1"] += not A(l, s) > A(l, u)
        elif s >= 1 / l:
            f["U1"] += not A(l, s) < A(l, u)
    # KT-U2 through the quadratic: with p1 = P(s), the quadratic of u is negative at p1 iff P(u) > p1
    p1 = Pt(l, S, v, s)
    sg = (A(l, u) * p1 * p1 + b * p1 - c).sign()
    if s != u and u <= 1 / l:
        f["U2"] += sg != -1
    elif s != u and s >= 1 / l:
        f["U2"] += sg != 1
    f["U3"] += (p - pm).sign() != (0 if t == 1 / l else -1)
    f["P1"] += (Pt(l, S, v, 1 / l) - pm).sign() != 0
    F = S / l
    f["P2"] += not (pm == F * v / (F + v) and pm < F and pm < v)
    w = 1 / (l * l * t)
    f["S1"] += A(l, w) != a
    f["S3"] += (sg == 0) != (s == u or s * u == 1 / l ** 2)
    # tolerance: half of the draws within 1e-6 of P_max, some exactly at it, some above the floor
    r = [pm * Fr(rng.randint(1, 1999), 1000), pm * (1 + Fr(rng.randint(-10 ** 3, 10 ** 3), 10 ** 9)), pm, F][i % 4]
    f["W1"] += (AR(l, S, v, r) > 0) != (r < pm)
    if r < pm:
        lo, hi = taus(l, S, v, r)
        f["W2"] += not (lo.sign() == 1 and (lo - 1 / l).sign() == -1 and (hi - 1 / l).sign() == 1)
        f["W3"] += (lo * hi - 1 / l ** 2).sign() != 0
        for e in (lo, hi):
            f["W4"] += (l * l * e * e - (2 * l + AR(l, S, v, r)) * e + 1).sign() != 0
            f["W4"] += ((1 - l * e) * (1 - l * e) / e * r * r + b * r - c).sign() != 0
        # membership: the closed form P(t) > r against the printed interval, near both ends, inside and outside
        mid = [t, 1 / l]
        zhi = Fr(float(hi.a) + float(hi.b) * math.sqrt(float(hi.D)))
        for z in (zhi, 1 / (l * l * zhi)):                  # tau- through the product, so that nothing cancels
            mid += [z * (1 + Fr(j, 10 ** 7)) for j in (-9, -1, 1, 9)]
        for z in mid:
            inside = (z - lo).sign() == 1 and (hi - z).sign() == 1
            f["W5"] += (cmpP(l, S, v, z, r) == 1) != inside
            members += 1
    else:
        f["E1"] += any(cmpP(l, S, v, z, r) == 1 for z in (t, 1 / l, w, (1 + Fr(1, 10 ** 9)) / l))
    f["X4"] += any(cmpP(l, S, v, z, F) != -1 for z in (t, 1 / l))
names = {"Q1": "Riccati right-hand side times -tau R_v is the quadratic", "R1": "closed form is a positive root",
         "R2": "coefficient signs that force one positive root", "R3": "A = 0: P = C/B, only at tau = 1/lam; A > 0: textbook form",
         "M1": "larger A gives a smaller P", "U1": "A falls to 1/lam, then rises", "U2": "P rises to 1/lam, then falls",
         "U3": "P <= P_max, equality only at 1/lam", "P1": "P(1/lam) = P_max", "P2": "P_max = Fv/(F+v) < min(F, v)",
         "S1": "A(1/(lam^2 tau)) = A(tau)", "S3": "equal P only at equal or reciprocal tau", "W1": "A_R > 0 iff R^2 < P_max",
         "W2": "0 < tau- < 1/lam < tau+", "W3": "tau- tau+ = 1/lam^2", "W4": "tau-+ solve the tau-quadratic and give P = R^2",
         "W5": "P(tau) > R^2 iff tau in (tau-, tau+)", "E1": "no failure at R^2 >= P_max", "X4": "P < F = Sig/lam"}
for k, n in f.items():
    row(f"KT-{k} {names[k]}", n == 0, f"[{n} failures, {N} random rational sets]")
row("KT-W5 coverage", members > 10000, f"[{members} membership decisions]")
one = Fr(1)
lo, hi = taus(one, one, one, Fr(4, 9))
row("KT-X2 lam = Sig = v = 1, R^2 = 4/9: window (1/4, 4)", (lo - Fr(1, 4)).sign() == 0 and (hi - 4).sign() == 0)

# ---------------------------------------------------------------- Part 3
D_ = lambda q: Decimal(q.numerator) / Decimal(q.denominator)


def Pd(l, S, v, t):
    a, b, c = (1 - l * t) ** 2 / t, 4 * (S + l * v), 4 * S * v
    return 2 * c / (b + (b * b + 4 * a * c).sqrt())


worst0 = worst8 = worstrate = Decimal(0)
plain = Decimal(0)
for _ in range(300):
    l, S, v = (D_(rnd(-2, 2)) for _ in range(3))
    x = (S + l * v) / (l * S * v).sqrt()                      # x >= 2, by the arithmetic-geometric mean inequality
    e = Decimal(10) ** -40
    r0 = Pd(l, S, v, e / l) / (2 * (S * v * e / l).sqrt())
    r8 = Pd(l, S, v, 1 / (e * l)) / (2 / l * (S * v * e * l).sqrt())
    worst0, worst8 = max(worst0, abs(r0 - 1)), max(worst8, abs(r8 - 1))
    worstrate = max(worstrate, abs((1 - r0) / (x * e.sqrt()) - 1))
    plain = max(plain, Pd(l, S, v, e / l), Pd(l, S, v, 1 / (e * l)))
row("KT-A1 P/(2 sqrt(Sig v tau)) -> 1, at lam tau = 1e-40", worst0 < Decimal("1e-16"), f"[max |ratio - 1| {worst0:.2e}]")
row("KT-A1 P/((2/lam) sqrt(Sig v/tau)) -> 1, at lam tau = 1e40", worst8 < Decimal("1e-16"), f"[max |ratio - 1| {worst8:.2e}]")
row("KT-A3 ordinary limits: P itself -> 0 at both ends", plain < Decimal("1e-15"), f"[max P {plain:.2e}]")
row("      rate: 1 - ratio ~ (Sig + lam v)/sqrt(lam Sig v) * sqrt(lam tau)", worstrate < Decimal("1e-15"),
    "[numerical, not a registered target]")
o = Decimal(1)
q12 = Pd(o, o, o, Decimal("1e-12")) / (o / 2)
row("      T10.6 criterion: P/P_max at lam tau = 1e-12, lam = Sig = v = 1", Decimal("3.99999e-6") < q12 < Decimal("4e-6"),
    f"[{q12:.12e}: above 1e-6, and just below 4e-6]")

# ---------------------------------------------------------------- Part 4
b1, c1, a4 = Fr(8), Fr(4), Fr(9, 4)                           # lam = Sig = v = 1; a4 = A(4)
res = lambda p, a: (a * p * p + b1 * p - c1).sign() if isinstance(p, Q) else a * p * p + b1 * p - c1
alt = {
    "NC-T01 B = 2(Sig + lam v)": res(P(Fr(0), Fr(4), c1), Fr(0)) != 0,
    "NC-T02 C = 2 Sig v": res(P(Fr(0), b1, Fr(2)), Fr(0)) != 0,
    "NC-T03 discriminant B^2 + AC": res(P(a4, b1, c1, k=1), a4) != 0,
    "NC-T04 conjugate root solves the equation but is negative":
        res(2 * c1 / Q(b1, -1, b1 * b1 + 4 * a4 * c1), a4) == 0 and (2 * c1 / Q(b1, -1, b1 * b1 + 4 * a4 * c1)).sign() == -1,
    "NC-T06 -4 is a second real root": res(Fr(-4), a4) == 0,
    "NC-T07 A = -1: roots 1 and 2": all(-p * p + 3 * p - 2 == 0 for p in (1, 2)),
    "NC-T09 lam = -1: P_max = 2 would need A = 0, but A >= 4":
        Pmax(Fr(-1), Fr(2), one) == 2 and min(A(Fr(-1), Fr(k, 100)) for k in range(1, 1000)) == 4,
    "NC-T11 A = (1 - lam tau)/tau": (1 - Fr(1, 4)) / Fr(1, 4) != Fr(1 - 4) / 4,
    "NC-T12 A = (1 - lam tau)^2": (1 - Fr(1, 4)) ** 2 != Fr(1 - 4) ** 2,
    "NC-T13 partner 1/(lam tau)": A(Fr(2), Fr(1, 2)) != A(Fr(2), one),
    "NC-T14 linear symmetry": A(one, Fr(3, 2)) != A(one, Fr(1, 2)),
    "NC-T16 maximum at 1/lam^2": cmpP(Fr(2), one, one, Fr(1, 4), Pmax(Fr(2), one, one)) == -1,
    "NC-T17 P_max = Sig v/(Sig + v)": Pmax(Fr(2), one, one) != Fr(1, 2),
    "NC-T18 P ~ sqrt(Sig v tau): ratio 2": abs(Pd(o, o, o, Decimal("1e-40")) / Decimal("1e-20") - 2) < Decimal("1e-18"),
    "NC-T20 factor 1/lam dropped: ratio 1/lam":
        abs(Pd(2 * o, o, o, Decimal("1e40")) / (2 * Decimal("1e-20")) - Decimal("0.5")) < Decimal("1e-18"),
    "NC-T21 A_R with R^2 for R^4": 
        (lambda z: ((1 - z) * (1 - z) / z * Fr(4, 9) ** 2 + b1 * Fr(4, 9) - c1).sign() != 0)(Q(3, 1, 5) / 2),
    "NC-T22 radicand A_R(2 lam + A_R)": (taus(one, one, one, Fr(4, 9), k=2)[1] - 4).sign() != 0,
    "NC-T23 product 1/lam": (lambda z: (z[0] * z[1] - Fr(1, 2)).sign() != 0)(taus(Fr(2), one, one, Fr(1, 4))),
    "NC-T24 endpoint is not a failure": cmpP(one, one, one, Fr(4), Fr(4, 9)) == 0,
    "NC-T25 weak convention at P_max": cmpP(one, one, one, one, Fr(1, 2)) == 0,
    "NC-T26 R^2 = 3/4 < F = 1, no failure at the maximum": cmpP(one, one, one, one, Fr(3, 4)) == -1,
}
for k, good in alt.items():
    row(k, good, "(refuted as registered)")

# ---------------------------------------------------------------- Part 5
worst = Decimal(0)
for _ in range(2000):
    l, S, v, t = (D_(rnd(-2, 2)) for _ in range(4))
    # S_y = 2S/(l^2 + w^2) + 2vt/(1 + t^2 w^2) = k^2 (beta^2 + w^2)/((l^2 + w^2)(1 + t^2 w^2)); spectral factor
    # psi(s) = k (s + beta)/((s + l)(1 + t s)). The causal part of S_s(s)/psi(-s) is g/(s + l), g = 2S(1 + lt)/(k(beta + l)).
    k = (2 * S * t * t + 2 * v * t).sqrt()
    beta = (2 * S + 2 * v * t * l * l).sqrt() / k
    g = 2 * S * (1 + l * t) / (k * (beta + l))
    worst = max(worst, abs((S / l - g * g / (2 * l)) / Pd(l, S, v, t) - 1))
row("PREMISE (supporting): causal Wiener error equals the root", worst < Decimal("1e-90"), f"[2000 sets, max rel. difference {worst:.1e}]")


def cond_var(l, S, v, t, h, n):
    """Var(s(0) | y(0), y(-h), ..., y(-(n-1)h)) by Cholesky, from the two covariance functions alone."""
    F = S / l
    cov = [F * math.exp(-l * h * j) + v * math.exp(-h * j / t) for j in range(n)]
    L, z, acc = [], [], 0.0
    for i in range(n):
        Li = []
        for j in range(i):
            Lj = L[j]
            Li.append((cov[i - j] - math.fsum(map(float.__mul__, Li, Lj))) / Lj[j])
        d = math.sqrt(cov[0] - math.fsum(x * x for x in Li))
        zi = (F * math.exp(-l * h * i) - math.fsum(map(float.__mul__, Li, z))) / d
        L.append(Li + [d])
        z.append(zi)
        acc += zi * zi
    return F - acc


for t, exact in ((4.0, 4 / 9), (0.25, 4 / 9), (1.0, 0.5)):
    e = [cond_var(1.0, 1.0, 1.0, t, 16 / n, n) - exact for n in (100, 200, 400)]
    good = max(map(abs, e)) < 1e-12 if t == 1.0 else e[0] > e[1] > e[2] > 0 and e[2] < 2e-3
    row(f"PREMISE (supporting): conditional variance given samples of y, lam = Sig = v = 1, tau = {t}", good,
        "[excess over the root at 100, 200, 400 samples: " + ", ".join(f"{x:.2e}" for x in e) + "]")
print("RESULT", "PASS" if not bad else "FAIL")
sys.exit(0 if not bad else 1)
