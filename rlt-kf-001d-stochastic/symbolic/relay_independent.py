"""RLT-KF-001D independent check of the stochastic relay. Python standard library only; imports and reads no thesis, Lean or RLT code.

It starts from the pair (s, r), hidden state and filter output, and never from the reduced error equation:
    ds = -λ s dt + √(2Σ) dWp,    dZ = s dt + dWs/√Π,    dr = -λ r dt + G (dZ - r dt).
A finite computation supports the statements; the Lean proofs establish them.
Usage: python3 -I symbolic/relay_independent.py     exit 0 and a last line "RESULT PASS" iff every row passes"""
import math
import random
import sys
from fractions import Fraction as F
from itertools import product

ok = True


def row(good, text):
    global ok
    ok &= bool(good)
    print(f"{'PASS' if good else 'FAIL'}  {text}", flush=True)


def formula(lam, sig, pi, g):
    return (sig + g * g / (2 * pi)) / (lam + g)


# ---------------------------------------------------------------- the pair: drift matrix and noise intensities
def system(lam, sig, pi, g, cross=F(0)):
    """dX = A X dt + noise with d<X> = Q dt for X = (s, r). `cross` is d<Wp, Ws>/dt times √(2Σ/Π)."""
    return [[-lam, F(0)], [g, -(lam + g)]], [[2 * sig, g * cross], [g * cross, g * g / pi]]


def lyapunov(A, Q):
    """Solve A P + P Aᵀ + Q = 0 for symmetric P by Gaussian elimination over the rationals."""
    (a, b), (c, d) = A
    M = [[2 * a, 2 * b, F(0), -Q[0][0]], [c, a + d, b, -Q[0][1]], [F(0), 2 * c, 2 * d, -Q[1][1]]]
    for i in range(3):
        p = next(j for j in range(i, 3) if M[j][i])
        M[i], M[p] = M[p], M[i]
        M[i] = [x / M[i][i] for x in M[i]]
        for j in range(3):
            if j != i:
                M[j] = [x - M[j][i] * y for x, y in zip(M[j], M[i])]
    return [m[3] for m in M]                                        # Var s, Cov(s, r), Var r


def err_var(p):
    return p[0] - 2 * p[1] + p[2]


# 1. stationary Lyapunov equation of the pair
grid = [F(1, 3), F(1), F(5, 2)]
n = good = floor = 0
for lam, sig, pi in product(grid, repeat=3):
    for g in (F(0), F(1, 4), F(1), F(7, 2)):
        p = lyapunov(*system(lam, sig, pi, g))
        n, good, floor = n + 1, good + (err_var(p) == formula(lam, sig, pi, g)), floor + (p[0] == sig / lam)
row(good == n, f"1. Lyapunov equation of (s, r): Var(r - s) equals the printed formula in {good} of {n} exact cases")
row(floor == n, "1. the hidden state alone has stationary variance Σ/λ")


# 2. finite time: moment equations of the pair by exact Taylor steps
def moments(A, Q, p, t, order=30, parts=8):
    """dP/dt = A P + P Aᵀ + Q, rational Taylor steps rounded to 60 digits."""
    (a, b), (c, d) = A
    h, big = t / parts, 10 ** 60
    for _ in range(parts):
        term, tot, q = p[:], p[:], [Q[0][0], Q[0][1], Q[1][1]]
        for k in range(1, order):
            x, y, z = term
            term = [(2 * a * x + 2 * b * y + q[0]) * h / k, (c * x + (a + d) * y + b * z + q[1]) * h / k,
                    (2 * c * y + 2 * d * z + q[2]) * h / k]
            q = [F(0)] * 3
            tot = [u + v for u, v in zip(tot, term)]
        p = [F(round(u * big), big) for u in tot]
    return p


def exp_q(x):
    """e^x for rational x, 60 digits."""
    k = max(0, math.ceil(math.log2(abs(x) + 1)) + 2)
    y, term, tot = x / 2 ** k, F(1), F(1)
    for i in range(1, 45):
        term = term * y / i
        tot += term
    for _ in range(k):
        tot = F(round(tot * tot * 10 ** 70), 10 ** 70)
    return tot


worst = F(0)
par = [(F(1), F(1), F(2), F(1)), (F(1, 2), F(3), F(1, 4), F(2)), (F(2), F(1, 5), F(5), F(0))]
start = [F(4, 5), F(-1, 3), F(3, 2)]                                                  # Var s0, Cov, Var r0
for lam, sig, pi, g in par:
    for t in (F(1, 10), F(1, 2), F(1), F(3)):
        q = exp_q(-2 * (lam + g) * t)
        want = q * err_var(start) + (1 - q) * formula(lam, sig, pi, g)
        worst = max(worst, abs(err_var(moments(*system(lam, sig, pi, g), start, t)) - want))
row(worst < F(1, 10 ** 25), f"2. finite-time variance of KD-V2, {4 * len(par)} cases, largest difference {float(worst):.1e}")
lam, sig, pi, g = par[0]
gaps = [abs(err_var(moments(*system(lam, sig, pi, g), start, F(t))) - formula(lam, sig, pi, g)) for t in (1, 2, 3, 4)]
row(all(abs(float(b / a) - math.exp(-2 * float(lam + g))) < 1e-9 for a, b in zip(gaps, gaps[1:])),
    "2. convergence to the formula, by the factor e^{-2(λ+G)} per unit of time")

# 3. the mild formula from min(s, t) alone
a, D, t = 1.5, 2.5, 1.2
want = D * (1 - math.exp(-2 * a * t)) / (2 * a)


def riemann(m):
    """Var(M(t) - a Σ e^{-a(t-u)} M(u) Δu) from E M(u)M(v) = D min(u, v), left sums with m cells, exact double sum in O(m)."""
    h = t / m
    k = [math.exp(-a * (t - i * h)) * h for i in range(m)]
    one = sum(k[i] * i * h for i in range(m))                         # Σ kᵢ min(uᵢ, t)
    two, tail = 0.0, 0.0
    for i in reversed(range(m)):
        two += k[i] * i * h * (k[i] + 2 * tail)
        tail += k[i]
    return D * (t - 2 * a * one + a * a * two)


e = [abs(riemann(m) - want) for m in (500, 1000, 2000, 4000)]
row(all(1.9 < x / y < 2.1 for x, y in zip(e, e[1:])) and e[-1] < 1e-3,
    f"3. discretised mild formula converges to D(1 - e^(-2at))/(2a) at first order: {', '.join(f'{x:.1e}' for x in e)}")

# 4. simulation of the integrated model
R = random.Random(20261224)
lam, sig, pi, g, h, N = 1.0, 1.0, 2.0, 1.0, 1 / 200, 20000
marks = {100: 0.5, 200: 1.0, 600: 3.0}
acc = {k: [0.0, 0.0, 0.0] for k in marks}
cp, cs, gauss = math.sqrt(2 * sig * h), math.sqrt(h / pi), R.gauss
for _ in range(N):
    s, r = 0.0, 1.0
    for k in range(1, 601):
        dZ = s * h + cs * gauss(0, 1)
        s, r = s - lam * s * h + cp * gauss(0, 1), r - lam * r * h + g * (dZ - r * h)
        if k in marks:
            x = r - s
            acc[k][0] += x
            acc[k][1] += x * x
sv = formula(lam, sig, pi, g)
for k, t in marks.items():
    m = acc[k][0] / N
    v = acc[k][1] / N - m * m
    q = math.exp(-(lam + g) * t)
    wm, wv = q, (1 - q * q) * sv
    bias = (lam + g) * h                                             # relative first-order bias of the Euler scheme
    row(abs(m - wm) < 5 * math.sqrt(wv / N) + bias * (lam + g) * t * wm and abs(v - wv) < 5 * wv * math.sqrt(2 / N) + bias * max(wv, 1 - q),
        f"4. simulation, {N} paths, t = {t}: mean {m:.4f} (KD-V1 {wm:.4f}), variance {v:.4f} (KD-V2 {wv:.4f})")

# ---------------------------------------------------------------- 5. controls
# NC-D01: Wp = Ws. λ = G = Π = 1, Σ = 1/2: √(2Σ/Π) = 1, so the cross intensity is rational.
p = lyapunov(*system(F(1), F(1, 2), F(1), F(1), cross=F(1)))
row(err_var(p) == 0 and formula(F(1), F(1, 2), F(1), F(1)) == F(1, 2), f"NC-D01 one noise in both places: variance {err_var(p)}, formula 1/2")
for rho in (F(-1), F(-1, 2), F(1, 2)):
    v = err_var(lyapunov(*system(F(1), F(1, 2), F(1), F(1), cross=rho)))
    ok_rho = v == (1 + 1 - 2 * rho) / F(4)                            # (g² + c² - 2ρgc)/(2a), g = c = 1, a = 2
    row(ok_rho, f"KD-N1 correlation {rho}: variance {v}")
for name, f, at in (("NC-D02 D/a", lambda l, s, p, g: (g * g / p + 2 * s) / (l + g), (1, 1, 1, 0)),
                    ("NC-D02 intensity Σ", lambda l, s, p, g: (g * g / p + s) / (2 * (l + g)), (1, 1, 1, 0)),
                    ("NC-D03 G/Π", lambda l, s, p, g: (g / p + 2 * s) / (2 * (l + g)), (1, 1, 1, 2)),
                    ("NC-D03 G²Π", lambda l, s, p, g: (g * g * p + 2 * s) / (2 * (l + g)), (1, 1, 2, 1))):
    x = [F(v) for v in at]
    v = err_var(lyapunov(*system(*x)))
    row(f(*x) != v == formula(*x), f"{name} gives {f(*x)}, the pair gives {v}")
v = [err_var(moments(*system(F(-1), F(1), F(1), F(1, 2)), [F(0)] * 3, F(t))) for t in (1, 2, 4)]
row(v[0] < v[1] < v[2] and all(x >= (F(1, 4) + 2) * t for x, t in zip(v, (1, 2, 4))),
    f"NC-D04 λ + G = -1/2: variance {', '.join(f'{float(x):.1f}' for x in v)} at t = 1, 2, 4, at least D·t")
A, Q = system(F(1), F(1), F(1), F(0))
v0, v1 = (err_var(moments(A, Q, [F(0), F(0), c], F(1))) for c in (F(0), F(1)))
row(v0 < 1 and abs(v1 - v0 - exp_q(F(-2))) < F(1, 10 ** 25), f"NC-D05 variance at t = 1: {float(v0):.4f} from x0 = 0, {float(v1):.4f} from variance 1")


def corr_start(m, a=1.0):
    """Var(e^{-a} W(1) + noise part at t = 1) for x0 = W(1), D = 1, from min(s, t) alone."""
    h = 1 / m
    k = [math.exp(-a * (1 - i * h)) * h for i in range(m)]
    one = sum(k[i] * i * h for i in range(m))
    q = math.exp(-a)
    two, tail = 0.0, 0.0
    for i in reversed(range(m)):
        two += k[i] * i * h * (k[i] + 2 * tail)
        tail += k[i]
    return q * q + 2 * q * (1 - a * one) + (1 - 2 * a * one + a * a * two)


q = math.exp(-1)
row(abs(corr_start(20000) - (q * q + (1 - q * q) / 2 + 2 * q * (1 - q))) < 1e-4,
    f"NC-D06 x0 = W(1): variance {corr_start(20000):.4f} at t = 1, KD-V2 would give {q * q + (1 - q * q) / 2:.4f}")
row(all((t + h - 2 * t + t) / h ** 2 == 1 / h for t in (F(0), F(3)) for h in (F(1, 10), F(1, 1000))),
    "NC-D07 mean square of (W(t+h) - W(t))/h is 1/h")
row(all(C * h * h < h for C in (F(1), F(50)) for h in [1 / (2 * (C + 1))]), "NC-D08 C·h² < h at h = 1/(2(C+1)): no bounded second moment suffices")
row(err_var(lyapunov(*system(F(1), F(1), F(1), F(1)))) != formula(F(1), F(1), F(1), F(1)) + F(1, 10 ** 9), "an altered formula is rejected")
print("RESULT", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
