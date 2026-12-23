"""RLT-KF-003 independent check: exact rational arithmetic on finite probability spaces and finite Gaussian vectors.

Standard library only. No code of the thesis, of the Lean files or of RLT is imported or read. A σ-field on a finite space is
the partition an observation generates; the conditional expectation is the average over the block. The Lean proofs use neither
notion, so the two routes share only the statements of REGISTRATION.md.
A finite check supports the statements; it does not prove them. The refutations of section 8 are complete, because one exact
counterexample decides them.
Usage: python3 -I symbolic/garbling_independent.py        exit 0 and a last line "RESULT PASS" iff every row passes"""
import random
import sys
from fractions import Fraction as F
from itertools import product

ok = True


def row(good, text):
    global ok
    ok &= bool(good)
    print(f"{'PASS' if good else 'FAIL'}  {text}")


# ---------------------------------------------------------------- finite spaces: {atom: probability}, observations are functions
def blocks(P, X):
    out = {}
    for w in P:
        out.setdefault(X(w), []).append(w)
    return out


def cond(P, Z, X):
    """E[Z | X] as a dictionary on atoms."""
    out = {}
    for b in blocks(P, X).values():
        mass = sum(P[w] for w in b)
        v = sum(P[w] * Z(w) for w in b) / mass if mass else F(0)
        out.update({w: v for w in b})
    return out


def mean(P, g):
    return sum(P[w] * g(w) for w in P)


def err(P, Z, X):
    c = cond(P, Z, X)
    return mean(P, lambda w: (Z(w) - c[w]) ** 2)


def law(P, X):
    return {x: m for x, b in blocks(P, X).items() if (m := sum(P[w] for w in b))}


def indep(P, X, Y):
    a, b, j = law(P, X), law(P, Y), law(P, lambda w: (X(w), Y(w)))
    return all(j.get((x, y), 0) == a[x] * b[y] for x in a for y in b)


def determined(P, X, by):
    """X is a function of `by` on the atoms of positive probability."""
    return all(len({X(w) for w in b if P[w]}) <= 1 for b in blocks(P, by).values())


def pair(*X):
    return lambda w: tuple(x(w) for x in X)


const = lambda w: 0
bits2 = {w: F(1, 4) for w in product((0, 1), repeat=2)}
bits3 = {w: F(1, 8) for w in product((0, 1), repeat=3)}

# ---------------------------------------------------------------- 1. enumeration on small alphabets
n = strict = equal = 0
good = dict.fromkeys(("I2", "M1", "P1", "P2", "P3", "L2", "L3", "L4"), True)
grid = [p for p in product(range(5), repeat=4) if sum(p) == 4]                  # joint laws of (s, Y2) in quarters
for q in grid:
    for u1 in (F(1, 2), F(1, 3)):
        P = {(s, y, u): F(q[2 * s + y], 4) * (u1 if u else 1 - u1) for s, y, u in product((0, 1), repeat=3)}
        P = {w: p for w, p in P.items() if p}
        S, Y2, U = (lambda w: w[0]), (lambda w: w[1]), (lambda w: w[2])
        Z = lambda w: F(3 * w[0] - 1)
        e2, e2u = err(P, Z, Y2), err(P, Z, pair(Y2, U))
        good["I2"] &= cond(P, Z, pair(Y2, U)) == cond(P, Z, Y2)
        for h in product((0, 1), repeat=4):
            Yp = lambda w: h[2 * w[1] + w[2]]
            ep, c2, cp = err(P, Z, Yp), cond(P, Z, pair(Y2, U)), cond(P, Z, Yp)
            good["M1"] &= ep == e2u + mean(P, lambda w: (c2[w] - cp[w]) ** 2)
            good["P2"] &= all(mean(P, lambda w: (Z(w) - g[Yp(w)]) ** 2) == ep + mean(P, lambda w: (cp[w] - g[Yp(w)]) ** 2)
                              for g in ((F(0), F(1)), (F(2), F(-1, 3))))
            for g in ((F(0), F(1)), (F(2), F(-1, 3)), tuple({Yp(w): v for w, v in cp.items()}.get(k, F(7)) for k in (0, 1))):
                good["P1"] &= mean(P, lambda w: (Z(w) - cp[w]) * g[Yp(w)]) == 0
                m = mean(P, lambda w: (Z(w) - g[Yp(w)]) ** 2)
                good["P3"] &= m >= ep and (m == ep) == all(g[Yp(w)] == cp[w] for w in P)
            good["L2"] &= ep >= e2
            Q = law(P, pair(S, Yp))                                              # (s, Y1) realised on its own space
            e1 = err(Q, lambda w: F(3 * w[0] - 1), lambda w: w[1])
            good["L3"] &= e1 == ep
            good["L4"] &= e1 >= e2
            n, strict, equal = n + 1, strict + (e1 > e2), equal + (e1 == e2)
for k, v in good.items():
    row(v, f"GL-{k} on {n} enumerated garblings")
row(strict and equal, f"GL-L4 is strict in {strict} cases and an equality in {equal}")

# ---------------------------------------------------------------- 2. pseudo-random spaces, larger alphabets, three times
R = random.Random(7603)
n = 0
c1 = c2 = c3 = c4 = c5 = c6 = True
for _ in range(400):
    ns, ny, nu = R.randint(2, 4), 2, R.randint(2, 3)
    ys = list(product(range(ny), repeat=3))
    wt = {(s, y): R.randint(0, 5) for s in range(ns) for y in ys}
    tot = sum(wt.values())
    ut = [R.randint(1, 4) for _ in range(nu)]
    P = {(s, y, u): F(wt[s, y], tot) * F(ut[u], sum(ut)) for s, y in wt for u in range(nu) if wt[s, y]}
    f = [F(R.randint(-6, 6), R.randint(1, 4)) for _ in range(ns)]
    H = [{(y[:t + 1], u): R.randint(0, 2) for y in ys for u in range(nu)} for t in range(3)]   # causal: uses y up to t
    S, U = (lambda w: w[0]), (lambda w: w[2])
    Y2 = lambda t: (lambda w: w[1][:t + 1])
    Yp = lambda t: (lambda w: tuple(H[r][w[1][:r + 1], w[2]] for r in range(t + 1)))
    Z = lambda w: f[w[0]]
    Q = law(P, pair(S, Yp(2)))
    Z1 = lambda w: f[w[0]]
    c1 &= indep(P, U, pair(S, Y2(2))) and all(determined(P, Yp(t), pair(Y2(t), U)) for t in range(3))
    for t in range(3):
        c2 &= err(P, Z, Yp(t)) >= err(P, Z, Y2(t))                                              # GL-T1
        c3 &= err(Q, Z1, lambda w: w[1][:t + 1]) >= err(P, Z, Y2(t))                              # GL-T2
    c4 &= err(Q, Z1, lambda w: w[1]) >= err(P, Z, Y2(2))                                          # GL-T4
    G = {(y, u): R.randint(0, 2) for y in ys for u in range(nu)}                                   # whole path, one output
    c5 &= err(P, Z, lambda w: G[w[1], w[2]]) >= err(P, Z, Y2(2))                                  # GL-L2
    c6 &= all(sum(p for w, p in P.items() if w[1] == y) == 0 or
              indep({w: p / sum(q for v, q in P.items() if v[1] == y) for w, p in P.items() if w[1] == y}, S, U) for y in ys)
    n += 1
row(c1, f"{n} pseudo-random causal garblings satisfy the registered hypotheses")
row(c2, "GL-T1 at every time")
row(c3, "GL-T2 at every time, with (s, Y1) on its own space")
row(c4, "GL-T3, GL-T4: two-sided inequality from the causal garbling")
row(c5, "GL-L2 for whole-path garblings")
row(c6, "GL-C1: s and U conditionally independent given Y2")


n, good = 0, True
for _ in range(400):                                                # Markov chain s - Y2 - Y' given by a channel, no U
    q = {(s, y): R.randint(0, 4) for s in range(3) for y in range(3)}
    K = [[R.randint(1, 4) for _ in range(3)] for _ in range(3)]
    tot = sum(q.values())
    P = {(s, y, z): F(q[s, y], tot) * F(K[y][z], sum(K[y])) for s, y in q for z in range(3) if q[s, y]}
    if P:
        n, good = n + 1, good and err(P, lambda w: F(w[0] ** 2 - w[0]), lambda w: w[2]) >= err(P, lambda w: F(w[0] ** 2 - w[0]), lambda w: w[1])
row(good, f"GL-C2 on {n} pseudo-random channels, without a noise variable")

# ---------------------------------------------------------------- 3. registered negative controls
def control(name, facts, e1, e2, want=(F(0), F(1, 4))):
    row(all(facts) and (e1, e2) == want, f"{name}: hypotheses as registered {all(facts)}; errors {e1} against {e2}")


a, b = (lambda w: w[0]), (lambda w: w[1])
x = lambda w: w[0] ^ w[1]
B = bits2
control("NC-G01", [indep(B, b, x), indep(B, b, a), not indep(B, b, pair(x, a)), determined(B, x, pair(a, b))], err(B, x, x), err(B, x, a))
row(cond(B, x, pair(a, b)) != cond(B, x, a), "NC-G02: E[Z|Y2,U] differs from E[Z|Y2] in the same example")
control("NC-G03", [indep(B, const, pair(a, const)), not determined(B, a, pair(const, const))], err(B, a, a), err(B, a, const))
control("NC-G04", [law(B, b) == law(B, a), law(B, pair(a, b)) != law(B, pair(a, a))], err(B, a, a), err(B, a, b))
s3, p3, q3 = (lambda w: w[0]), (lambda w: w[1]), (lambda w: w[2])
y1 = [p3, lambda w: w[1] ^ w[0]]
control("NC-G05", [all(law(bits3, pair(s3, y1[t])) == law(bits3, pair(s3, [p3, q3][t])) for t in (0, 1)),
                   law(bits3, pair(s3, *y1)) != law(bits3, pair(s3, p3, q3))], err(bits3, s3, pair(*y1)), err(bits3, s3, pair(p3, q3)))
row(all(law(B, pair(a, [b, x][t])) == law(B, pair(a, b)) for t in (0, 1)) and err(B, a, pair(b, x)) == 0 and err(B, a, pair(b, b)) == F(1, 4),
    "NC-G05 in the two-bit form used in Lean (Y' = Y2 constant in time)")
control("NC-G06", [determined(B, const, a)], err(B, a, const), err(B, a, a), (F(1, 4), F(0)))
control("NC-G07", [determined(B, b, b)], err(B, a, b), err(B, a, b), (F(1, 4), F(1, 4)))
control("NC-G08", [indep(B, b, pair(a, const)), not determined(B, b, a)], err(B, b, b), err(B, b, const))
control("NC-G09", [determined(B, pair(a, const), pair(const, a))], err(B, a, a), err(B, a, const))
control("NC-G10", [not determined(B, a, const)], mean(B, lambda w: F(a(w) - a(w)) ** 2), err(B, a, const))
control("PC-G1", [indep(B, b, pair(a, a)), determined(B, b, pair(a, b))], err(B, a, b), err(B, a, a), (F(1, 4), F(0)))

# the converse of the weakening in NC-G01: enumerate all U on two fair bits and all pairs (s, Y2)
funcs = [lambda w, t=t: t[2 * w[0] + w[1]] for t in product((0, 1), repeat=4)]
bad_joint = bad_pair = 0
for S, Y, U in product(funcs, repeat=3):
    if indep(B, U, S) and indep(B, U, Y):
        worse = err(B, S, pair(Y, U)) < err(B, S, Y)
        if indep(B, U, pair(S, Y)):
            bad_joint += worse
        else:
            bad_pair += worse
row(bad_joint == 0 and bad_pair > 0, f"all triples of bit functions on two fair bits: {bad_joint} violations under joint independence, "
    f"{bad_pair} under separate independence only")

# ---------------------------------------------------------------- 4. PC-G2: binary symmetric channels
P = {(s, m, u): F(1, 2) * (F(1, 4) if m else F(3, 4)) * (F(1, 4) if u else F(3, 4)) for s, m, u in product((0, 1), repeat=3)}
D = {(s, m): F(1, 2) * (F(3, 8) if m else F(5, 8)) for s, m in product((0, 1), repeat=2)}
S, Y2, Yp = (lambda w: w[0]), (lambda w: w[0] ^ w[1]), (lambda w: w[0] ^ w[1] ^ w[2])
row(law(P, pair(S, Yp)) == law(D, pair(S, x)) and (err(P, S, Y2), err(P, S, Yp), err(D, S, x)) == (F(3, 16), F(15, 64), F(15, 64)),
    f"PC-G2: errors {err(P, S, Y2)} given Y2, {err(P, S, Yp)} given Y', {err(D, S, x)} given Y1 on its own space")


# ---------------------------------------------------------------- 5. PC-G3: Gaussian vectors, exact covariance algebra
def solve(A, v):
    """Solve A z = v for a symmetric positive definite rational matrix."""
    n = len(v)
    M = [r[:] + [v[i]] for i, r in enumerate(A)]
    for i in range(n):
        assert M[i][i] > 0
        for j in range(i + 1, n):
            k = M[j][i] / M[i][i]
            M[j] = [p - k * q for p, q in zip(M[j], M[i])]
    z = [F(0)] * n
    for i in reversed(range(n)):
        z[i] = (M[i][n] - sum(M[i][j] * z[j] for j in range(i + 1, n))) / M[i][i]
    return z


def gauss(Cs, Cn, g, idx):
    """Var(g·s | (s + noise)_idx), by the normal equations. For Gaussian vectors this is the error of the conditional mean."""
    N = len(Cs)
    cov = [sum(g[i] * Cs[i][j] for i in range(N)) for j in idx]
    var = sum(g[i] * Cs[i][j] * g[j] for i in range(N) for j in range(N))
    return var - sum(p * q for p, q in zip(cov, solve([[Cs[i][j] + Cn[i][j] for j in idx] for i in idx], cov)))


N = 6
ar = lambda v, r: [[v * r ** abs(i - j) for j in range(N)] for i in range(N)]
add = lambda A, B: [[p + q for p, q in zip(r, t)] for r, t in zip(A, B)]
good, cnt, st = True, 0, 0
for rs, rn, rx in product((F(1, 2), F(4, 5)), (F(0), F(1, 3)), (F(0), F(2, 3), F(-1, 2))):
    Cs, C2 = ar(F(1), rs), ar(F(1, 2), rn)
    C1 = add(C2, ar(F(1, 3), rx))                                   # observation 1 = observation 2 + independent noise
    for t in range(N):
        g = [F(int(i == t)) for i in range(N)]
        for idx in (range(t + 1), range(N)):                        # filtering, smoothing
            d = gauss(Cs, C1, g, list(idx)) - gauss(Cs, C2, g, list(idx))
            good, cnt, st = good and d >= 0, cnt + 1, st + (d > 0)
    for _ in range(10):
        g = [F(R.randint(-3, 3)) for _ in range(N)]
        d = gauss(Cs, C1, g, list(range(N))) - gauss(Cs, C2, g, list(range(N)))
        good, cnt, st = good and d >= 0, cnt + 1, st + (d > 0)
row(good, f"PC-G3: {cnt} exact Gaussian comparisons, filtering and smoothing, {st} strict")
Ca, Cb = ar(F(1), F(1, 5)), ar(F(1), F(9, 10))                      # equal variance, different correlation: no ordering
lo, hi = [F(1)] * N, [F((-1) ** i) for i in range(N)]
d = [gauss(ar(F(1), F(1, 2)), Ca, g, list(range(N))) - gauss(ar(F(1), F(1, 2)), Cb, g, list(range(N))) for g in (lo, hi)]
row(d[0] < 0 < d[1], "matched variance, two noise correlations: the slow target prefers one, the alternating target the other "
    "(illustrates Proposition 7.7(c); not a check of it)")

# ---------------------------------------------------------------- 6. sensitivity of this program
P = {(0, 0): F(1, 2), (0, 1): F(1, 8), (1, 0): F(1, 8), (1, 1): F(1, 4)}
Z, X = (lambda w: F(w[0])), (lambda w: w[1])
unweighted = {w: v for bl in blocks(P, X).values() for v in [sum(Z(w) for w in bl) / len(bl)] for w in bl}
row(mean(P, lambda w: (Z(w) - unweighted[w]) ** 2) > err(P, Z, X), "a wrong conditional expectation (unweighted block average) is detected")
print("RESULT", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
