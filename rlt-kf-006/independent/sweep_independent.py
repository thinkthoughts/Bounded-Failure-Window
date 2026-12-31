"""RLT-KF-006: independent computation of the registered statements and controls. Python 3.10 standard library; no code or data shared
with the Lean files.

Part A, exact: finite processes with random nonlinear garblings, by enumeration in rational arithmetic: errors at every time, given the
observations up to t and before t; chains of garblings and the class of every failure set along them; garblings that look ahead.
Part B, exact: piecewise linear curves with plateaus, every tolerance that matters, every endpoint type.
Part C, exact: periodic step curves with different periods.
Part D, numerical: the sampled models of sections 6.3 and 7.5 of the thesis, as cyclostationary examples, and the latency sweep.
Part E, exact: the remaining controls.
Usage: python3 -I sweep_independent.py     last line "RESULT PASS" iff every row passes"""
import math
import random
import sys
from fractions import Fraction as F
from itertools import product

ok = True
rnd = random.Random(73)


def row(good, text):
    global ok
    ok &= bool(good)
    print(f"{'PASS' if good else 'FAIL'}  {text}")


def pmf(keys):
    w = [rnd.randint(1, 6) for _ in keys]
    return {k: F(x, sum(w)) for k, x in zip(keys, w)}


def error(joint, z, see):
    """Mean-square error of the best estimate of z(s) from see(y); joint is {(s, y): probability}."""
    cells = {}
    for (s, y), p in joint.items():
        c = cells.setdefault(see(y), [F(0)] * 3)
        c[0] += p
        c[1] += p * z(s)
        c[2] += p * z(s) ** 2
    return sum(c[2] - c[1] ** 2 / c[0] for c in cells.values() if c[0])


N = 3
S = list(product((0, 1), repeat=N))
Y = list(product((0, 1, 2), repeat=N))
VAL = (F(-1), F(2))


def garble(joint, causal=True):
    """(s, Y') with Y'_t = g_t(Y(u <= t), U), U a fresh die, the g_t random tables; with causal=False, g_t sees the whole path."""
    pu, tables, new = pmf(range(3)), [{} for _ in range(N)], {}
    for (s, y), p in joint.items():
        for u, q in pu.items():
            out = tuple(tables[t].setdefault((y[:t + 1] if causal else y, u), rnd.randrange(3)) for t in range(N))
            new[s, out] = new.get((s, out), 0) + p * q
    return new


def curves(joint):
    upto = [error(joint, lambda s: VAL[s[t]], lambda y: y[:t + 1]) for t in range(N)]
    before = [error(joint, lambda s: VAL[s[t]], lambda y: y[:t]) for t in range(N)]
    return upto + before


print("== A. finite processes, exact (KJ-O1, O3, C2, C3, C4, C5)")
bad = chains = sets = windows = strict = 0
for _ in range(60):
    joint = pmf(list(product(S, Y)))
    fam = [joint]
    for _ in range(4):
        fam.append(garble(fam[-1]))
    fam.reverse()                                        # information grows along the sweep
    c = [curves(j) for j in fam]
    metrics = [[r[k] for r in c] for k in range(2 * N)]
    metrics += [[max(r[:N]) for r in c], [min(r[:N]) for r in c], [sum(r[:N]) / N for r in c]]
    for m in metrics:
        chains += 1
        bad += any(b > a for a, b in zip(m, m[1:]))
        strict += any(b < a for a, b in zip(m, m[1:]))
        for R in {*m, *(x + F(1, 10 ** 9) for x in m), *(x - F(1, 10 ** 9) for x in m)}:
            f = [x > R for x in m]
            sets += 1
            windows += f != sorted(f, reverse=True)
row(bad == 0 and windows == 0 and strict > chains // 2, f"{chains} curves along chains of 5 (each time, before each time, worst, best, average): {bad} rise, {strict} fall strictly; "
    f"{sets} failure sets, {windows} other than an initial segment")
ahead = whole = 0
for _ in range(60):
    joint = pmf(list(product(S, Y)))
    # a signal readable from the next observation: Y_t = s_(t-1), then a garbling that looks ahead
    late = {}
    for s, p in pmf(S).items():
        late[s, (0,) + s[:-1]] = p
    g = garble(late, causal=False)
    a, b = curves(g), curves(late)
    ahead += any(x < y for x, y in zip(a[:N], b[:N]))
    whole += error(g, lambda s: VAL[s[0]], lambda y: y) < error(late, lambda s: VAL[s[0]], lambda y: y)
row(ahead > 0 and whole == 0, f"garblings that look ahead: the error at some time falls below the original in {ahead} of 60; given the whole path in {whole} of 60")

print("== B. continuous curves, exact (KJ-S3, S5, S7, E1, E2, E4)")


def failure(v, R, lc, rc, strict=True):
    """{x in the domain with ends 0 and n: P(x) > R}, P linear between the vertices v; maximal intervals (lo, lo in, hi, hi in)."""
    n = len(v) - 1
    keep = (lambda x: x > R) if strict else (lambda x: x >= R)
    marks = {F(i) for i in range(n + 1)}
    for i in range(n):
        if (v[i] - R) * (v[i + 1] - R) < 0:
            marks.add(i + (R - v[i]) / F(v[i + 1] - v[i]))
    marks = sorted(marks)
    P = lambda x: v[-1] if x == n else v[int(x)] + (x - int(x)) * (v[int(x) + 1] - v[int(x)])
    inside = lambda x: (0 < x < n or (x == 0 and lc) or (x == n and rc)) and keep(P(x))
    cells = []                                           # points and open gaps in order
    for i, m in enumerate(marks):
        cells.append((m, m, inside(m)))
        if i + 1 < len(marks):
            cells.append((m, marks[i + 1], inside((m + marks[i + 1]) / 2)))
    out, cur = [], None
    for a, b, on in cells:
        if on:
            cur = [a, a == b, b, a == b] if cur is None else [cur[0], cur[1], b, a == b]
        elif cur:
            out.append(tuple(cur))
            cur = None
    return out + ([tuple(cur)] if cur else [])


n, total, wrong, plateau, attained = 4, 0, 0, 0, 0
for v in product(range(4), repeat=n + 1):
    down, up = all(a >= b for a, b in zip(v, v[1:])), all(a <= b for a, b in zip(v, v[1:]))
    if not (down or up):
        continue
    for lc, rc in product((False, True), repeat=2):
        for R in (F(k, 2) for k in range(-1, 8)):
            got, all_ = failure(v, R, lc, rc), [(0, lc, n, rc)]
            total += 1
            plateau += R in v and v.count(R) > 1
            if not got or got == all_:
                sup, inf = max(v), min(v)
                hit = (lambda x: any(v[i] == x for i in range(1, n)) or (lc and v[0] == x) or (rc and v[-1] == x))
                wrong += (not got) != (sup <= R)
                wrong += bool(got) != (R < inf or (R == inf and not hit(R))) if got == all_ else 0
                attained += R == inf and got == all_
                continue
            (a, ain, b, bin_), one = got[0], len(got) == 1
            low = one and (a, ain) == (0, lc) and not bin_ and (b < n or rc)
            high = one and (b, bin_) == (n, rc) and not ain and (a > 0 or lc)
            wrong += not (low if down and not up else high)
row(wrong == 0 and plateau > 0 and attained > 0, f"{total} monotone curves with ends in or out and tolerances on and between their values ({plateau} on a plateau): {wrong} outside the registered forms")
w = sum(any(a > 0 and b < n for a, _, b, _ in failure(v, F(3, 2), False, False)) for v in product(range(4), repeat=n + 1))
row(w > 0, f"the same routine finds windows for {w} of 1024 arbitrary curves")
row(failure((1, 0), F(1, 2), False, False) == [(0, False, F(1, 2), False)] and failure((1, 0), F(1, 2), False, False, False) == [(0, False, F(1, 2), True)]
    and failure((2, 1, 1, 0), 1, False, False) == [(0, False, 1, False)] and failure((2, 1, 1, 0), 1, False, False, False) == [(0, False, 2, True)],
    "NC-J04: P >= R in place of P > R closes the right end, and adds the plateau at height R")
row(failure((1, 0), F(1, 2), True, False)[0][:2] == (0, True), "NC-J03: a domain with its left end keeps it in the failure set")

print("== C. periodic curves with different periods, exact (KJ-C7, NC-J08)")
cases = off = frac = equal = 0
for _ in range(400):
    s, t = rnd.randint(1, 8), rnd.randint(1, 8)
    g = [rnd.randint(0, 9) for _ in range(t)]
    L = s * t // math.gcd(s, t)
    f = [min(g[k % t] for k in range(i, i + L, s)) for i in range(s)]      # the largest s-periodic curve below g
    assert all(f[k % s] <= g[k % t] for k in range(L))
    cases += 1
    off += F(sum(f), s) > F(sum(g), t)
    equal += s != t and F(sum(f), s) == F(sum(g), t)
    frac += any(f[k * s // 12] > g[k * t // 12] for k in range(12))
row(off == 0 and frac > 0, f"{cases} pairs, one curve below the other at every time, each averaged over its own period: {off} averages out of order; read at a fixed fraction of the period, {frac} out of order")

print("== D. the thesis' sampled models and the latency sweep, numerical")
FF, lam, nu = 1., 1., 3.                                                    # F = 1, time in units of 1/lambda, nu = 2 Sigma Pi / lambda^2
Pi = nu / 2


def integrate_dump(x):
    """Posterior error of the filter that sees the interval averages, by iterating its Riccati map."""
    E = math.exp(-x)
    h, q11, g, re = (1 - E) / x, 1 - E * E, 2 * ((1 - E) - (1 - E * E) / 2) / x, 2 * (x - 2 * (1 - E) + (1 - E * E) / 2) / x ** 2 + 1 / (Pi * x)
    p = 1.
    for _ in range(4000):
        p = E * E * p + q11 - (E * h * p + g) ** 2 / (h * h * p + re)
    return p


def point_sampled(x):
    a2, p = math.exp(-2 * x), 1.
    for _ in range(4000):
        m = a2 * p + 1 - a2
        p = m / (1 + m * Pi * x)
    return p


curve = lambda p, x: (lambda t: 1 - (1 - p) * math.exp(-2 * (t % x)))       # the error between samples
avg = lambda p, x: 1 - (1 - p) * (1 - math.exp(-2 * x)) / (2 * x)
closed = lambda x: 2 / (1 + math.sqrt(1 + 2 * nu / ((1 + nu) * x / math.tanh(x / 2) - 2 * nu)))
gap = max(abs(integrate_dump(x) - closed(x)) for x in (.1, .3, 1., 2.5))
row(gap < 1e-9, f"integrate-and-dump, posterior error against the closed form of Theorem 7.15: largest gap {gap:.1e}")
worst = -1.
for x0 in (.05, .2, .7):
    c = [curve(integrate_dump(x0 * 2 ** k), x0 * 2 ** k) for k in range(4)]
    worst = max(worst, max(a(t) - b(t) for a, b in zip(c, c[1:]) for t in (x0 * 8 * i / 4001 for i in range(4001))))
row(worst <= 1e-12, f"nested grids (Corollary 7.14): the finer error is below the coarser one at every time, largest excess {worst:.1e}")
xs = [.1 * 1.3 ** k for k in range(14)]
m = [(integrate_dump(x), 1 - (1 - integrate_dump(x)) * math.exp(-2 * x), avg(integrate_dump(x), x)) for x in xs]
row(all(a < b for u, v in zip(m, m[1:]) for a, b in zip(u, v)), "integrate-and-dump: best phase, worst phase and own-period average all rise with the interval")
num = max(abs(avg(p, x) - sum(curve(p, x)((i + .5) * x / 20000) for i in range(20000)) / 20000) for x in (.3, 1.) for p in (point_sampled(x),))
m = [(point_sampled(x), 1 - (1 - point_sampled(x)) * math.exp(-2 * x), avg(point_sampled(x), x)) for x in xs]
row(num < 1e-8 and all(u[0] > v[0] and u[1] < v[1] and u[2] < v[2] for u, v in zip(m, m[1:])),
    "point samples: the best phase falls while worst phase and average rise, so the sweep has no causal order in either direction (Proposition 7.16)")
F0, sg = .01, .02 / (1 + math.sqrt(1.02))
P = lambda th: F0 - math.exp(-2 * th * math.exp(-th)) * (F0 - sg)
grid = [k / 1000 for k in range(1, 20001)]
up, down = [P(t) for t in grid if t <= 1], [P(t) for t in grid if t >= 1]
R = (sg + P(1)) / 2
f = [t for t in grid if P(t) > R]
row(abs(sg - .0099505) < 5e-8 and abs(P(1) - .0099763) < 5e-8 and up == sorted(up) and down == sorted(down, reverse=True) and f[0] > grid[0] and f[-1] < grid[-1]
    and len(f) == round((f[-1] - f[0]) * 1000) + 1, f"NC-J11: latency sweep, printed values {sg:.7f} and {P(1):.7f} reproduced; ordered on each side of 1; window ({f[0]:.3f}, {f[-1]:.3f})")

print("== E. controls, exact")
bit = lambda b: F(b)


def switched(q, full, poor, atoms, target):
    """Error when a visible coin with P(1) = q chooses between the observations full and poor of the atom."""
    j = {}
    for a, p in atoms.items():
        for c, w in ((1, q), (0, 1 - q)):
            k = (a, (c, full(a) if c else poor(a)))
            j[k] = j.get(k, 0) + p * w
    return error(j, lambda a: bit(target(a)), lambda y: y)


tent = lambda t: max(F(0), 1 - abs(t))
ts = [F(k, 8) for k in range(-12, 13)]
three = {a: F(1, 8) for a in product((0, 1), repeat=3)}
two = {a: F(1, 4) for a in product((0, 1), repeat=2)}
e5 = [switched(1 - tent(t), lambda b: b, lambda b: b[:2], three, lambda b: b[2]) for t in ts]                # bits at -2, -1, 0; late: only up to -1
e6 = [switched(1 - tent(t), lambda a: (a[1], a[0]), lambda a: (a[1], 0), two, lambda a: a[0]) for t in ts]    # signal bit and private bit
for name, e in (("NC-J05", e5), ("NC-J06", e6)):
    f = [t for t, x in zip(ts, e) if x > F(1, 8)]
    row(e == [tent(t) / 4 for t in ts] and f[0] == F(-3, 8) and f[-1] == F(3, 8), f"{name}: error tent/4, failure set at 1/8 is the window (-1/2, 1/2)")
law, us, target = {}, {}, {}
q1, q2 = F(1, 3), F(3, 4)
for (s, k), c, u in product(two, (0, 1), (0, 1)):
    p = two[s, k] * (q2 if c else 1 - q2) * (q1 if u else 1 - q1)
    seen, U = (c, (k, s) if c else (k, 0)), (s ^ k, u)
    made = (U[1], (seen[1][0], (U[0] ^ seen[1][0]) if U[1] else 0))
    law[s, made] = law.get((s, made), 0) + p
    us[s, U] = us.get((s, U), 0) + p
for (s, k), u in product(two, (0, 1)):
    key = (s, (u, (k, s) if u else (k, 0)))
    target[key] = target.get(key, 0) + two[s, k] * (q1 if u else 1 - q1)
row(law == target and all(p == F(1, 2) * sum(us[s2, U] for s2 in (0, 1)) for (s, U), p in us.items()),
    "NC-J06: the manufactured observation has the joint law of the other member, and U is independent of the signal")
row(switched(q1, lambda s: s, lambda s: 0, {0: F(1, 2), 1: F(1, 2)}, lambda s: s) == (1 - q1) / 4, "NC-J07: the member that Y' imitates by its separate law has error (1 - q)/4, any q from any other")
seen = lambda B: [F(0) if t in B else F(1, 4) for t in range(12)]
one, both = seen({t for t in range(12) if t % 4 == 2}), seen({t for t in range(12) if t % 2 == 0})
row(all(b <= a for a, b in zip(one, both)) and one[2] == 0 and both[1] == F(1, 4), "NC-J08: ordered at every time; half way through its own period the poorer member reads 0, the richer 1/4")
one, both = seen({0, 4, 8}), seen({t for t in range(12) if t % 2})
row(sum(both) < sum(one) and one[0] < both[0] and both[1] < one[1], "NC-J09: ordered averages, crossing curves")
inf = lambda th: min(1 - min(F(1), t * max(F(0), th)) for t in (F(4) ** k for k in range(-1, 12)))
row(inf(F(0)) == 1 and inf(F(-1)) == 1 and all(inf(F(1, 4 ** k)) == 0 for k in range(11)), "NC-J10: the infimum over time jumps from 1 to 0 at 0, each curve being continuous")
# in units of an eighth of a turn, the rise 1 - cos on the first half turn replaced by the exact increasing values 0, 1, 2, 3, 4
stair = lambda k: 4 * (k // 8) + min(k % 8, 4)
v = [F(1, 1 + stair(k)) for k in range(1, 8 * 20 + 1)]
flat = sum(a == b and (i == 0 or v[i - 1] != a) for i, (a, b) in enumerate(zip(v, v[1:])))
row(all(b <= a for a, b in zip(v, v[1:])) and flat == 20, f"NC-J01: 1/(1 + staircase) is non-increasing with {flat} plateaus in 20 turns, one more in every turn")
print("RESULT", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
