"""RLT-KF-001A: independent re-verification of Task 14 Part G (G1 to G6) and of the algebra in 3.1 and 3.3.

Standard library only: no SymPy, no mpmath, nothing imported from the upstream repository. A quantity is
an exact quotient of polynomials with rational coefficients, and two quotients are equal iff their cross
products are the same polynomial. A square root is a fresh symbol r with a registered value for r^2.

Formulas are transcribed from thesis/Thesis_Draft_full.md (chapter 3, and section 3.8 for G6).
The controls (C-..) are altered formulas, and must come out unequal.

Usage: python3 -I partg_independent.py        exit 0 and a last line "RESULT PASS" iff all rows are as expected
"""
import random
import sys
from fractions import Fraction

SYMS = ("lam", "Sig", "Pi", "G", "nu", "q", "v", "t", "tau", "r")
N = len(SYMS)


class Poly(dict):
    """Exponent tuple -> nonzero Fraction."""

    @staticmethod
    def make(items):
        out = Poly()
        for m, c in items:
            c = out.get(m, 0) + c
            if c:
                out[m] = c
            else:
                out.pop(m, None)
        return out

    def __add__(self, o):
        return Poly.make([*self.items(), *o.items()])

    def scale(self, k):
        return Poly.make((m, c * k) for m, c in self.items())

    def __mul__(self, o):
        return Poly.make((tuple(a + b for a, b in zip(m, n)), c * d) for m, c in self.items() for n, d in o.items())

    def diff(self, i):
        return Poly.make((m[:i] + (m[i] - 1,) + m[i + 1:], c * m[i]) for m, c in self.items() if m[i])


ONE = Poly({(0,) * N: Fraction(1)})


class Q:
    """num/den, den not the zero polynomial."""

    def __init__(self, num, den=ONE):
        if not den:
            raise ZeroDivisionError("zero polynomial as denominator")
        self.num, self.den = num, den

    @staticmethod
    def of(x):
        return x if isinstance(x, Q) else Q(ONE.scale(Fraction(x)))

    def __add__(self, o):
        o = Q.of(o)
        return Q(self.num * o.den + o.num * self.den, self.den * o.den)

    __radd__ = __add__

    def __neg__(self):
        return Q(self.num.scale(-1), self.den)

    def __sub__(self, o):
        return self + (-Q.of(o))

    def __rsub__(self, o):
        return Q.of(o) - self

    def __mul__(self, o):
        o = Q.of(o)
        return Q(self.num * o.num, self.den * o.den)

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = Q.of(o)
        return Q(self.num * o.den, self.den * o.num)

    def __rtruediv__(self, o):
        return Q.of(o) / self

    def __pow__(self, k):
        out = Q.of(1)
        for _ in range(k):
            out = out * self
        return out

    def diff(self, name):
        i = SYMS.index(name)
        return Q(self.num.diff(i) * self.den + (self.num * self.den.diff(i)).scale(-1), self.den * self.den)

    def is_zero(self):
        return not self.num

    def at(self, **vals):
        def ev(p):
            s = Fraction(0)
            for m, c in p.items():
                for i, e in enumerate(m):
                    if e:
                        c = c * vals[SYMS[i]] ** e
                s += c
            return s
        return ev(self.num) / ev(self.den)


def sym(name):
    return Q(Poly({tuple(int(s == name) for s in SYMS): Fraction(1)}))


def zero_mod_root(e, square):
    """e = 0 given r^2 = square. The numerator is written A + B r with A, B free of r, and A = B = 0 is
    required. This is sufficient for e = 0 wherever the denominator of e is nonzero."""
    i = SYMS.index("r")
    parts = [Q.of(0), Q.of(0)]
    for m, c in e.num.items():
        k = m[i]
        parts[k % 2] = parts[k % 2] + Q(Poly({m[:i] + (0,) + m[i + 1:]: c})) * square ** (k // 2)
    return parts[0].is_zero() and parts[1].is_zero()


lam, Sig, Pi, G, nu, q, v, t, tau, r = map(sym, SYMS)
F = Sig / lam
NU = 2 * Sig * Pi / lam ** 2                         # nu in the relay's parameters
SIG2 = (Sig + G ** 2 / (2 * Pi)) / (lam + G)         # Proposition 3.1


def V(n, x):
    return (1 + n * x ** 2 / 4) / (1 + n * x / 2)    # Theorem 3.2


def rows():
    eq = lambda a, b: (a - b).is_zero()
    qG = G / (F * Pi)

    # Proposition 3.1, algebra only: D/(2a) with a = lam + G, D = G^2/Pi + 2 Sig.
    yield "P31 D/(2a) equals the variance formula", True, eq((G ** 2 / Pi + 2 * Sig) / (2 * (lam + G)), SIG2)
    yield "D   2F Pi/lam = 2 Sig Pi/lam^2", True, eq(2 * F * Pi / lam, NU)

    # Part G, obligation by obligation.
    yield "G1  sigma^2/F = V(nu, q)", True, eq(SIG2 / F, V(NU, qG))
    yield "G2  dV/dq, thesis form", True, eq(V(nu, q).diff("q"), nu * (nu * q ** 2 + 4 * q - 4) / (2 * (nu * q + 2) ** 2))
    yield "G2  dV/dq, Task 14 form", True, eq(V(nu, q).diff("q"), nu * (nu * q ** 2 / 4 + q - 1) / (2 * (1 + nu * q / 2) ** 2))
    yield "G2  dV/dnu, thesis form", True, eq(V(nu, q).diff("nu"), q * (q - 2) / (nu * q + 2) ** 2)
    yield "G2  dV/dnu, Task 14 form", True, eq(V(nu, q).diff("nu"), q * (q - 2) / (4 * (1 + nu * q / 2) ** 2))
    level = v ** 2 + 4 * (v - 1) / nu                # r = sqrt(level)
    yield "G3  V(nu, q+) = v", True, zero_mod_root(V(nu, v + r) - v, level)
    yield "G3  V(nu, q-) = v", True, zero_mod_root(V(nu, v - r) - v, level)
    qs = 2 / (1 + r)                                 # r = sqrt(1 + nu), thesis form of q*
    yield "G4  q* = 2(r - 1)/nu", True, zero_mod_root(qs - 2 * (r - 1) / nu, 1 + nu)
    yield "G4  nu q*^2/4 + q* - 1 = 0", True, zero_mod_root(nu * qs ** 2 / 4 + qs - 1, 1 + nu)
    yield "G4  V(nu, q*) = q*", True, zero_mod_root(V(nu, qs) - qs, 1 + nu)
    ss = 2 * Sig / (lam + r)                         # r = sqrt(lam^2 + 2 Sig Pi); then sqrt(1 + nu) = r/lam
    yield "G4  (r/lam)^2 = 1 + nu", True, zero_mod_root((r / lam) ** 2 - (1 + NU), lam ** 2 + 2 * Sig * Pi)
    yield "G4  q* = sigma*^2/F", True, zero_mod_root(2 / (1 + r / lam) - ss / F, lam ** 2 + 2 * Sig * Pi)
    # G5: the rational parts agree and the squared root parts agree; both roots are >= 0 because F Pi > 0.
    lev = (v / F) ** 2 + 4 * (v / F - 1) / NU        # here v is the variance itself
    yield "G5  rational part of G+", True, eq((v / F) * F * Pi, Pi * v)
    yield "G5  squared root part of G+", True, eq((F * Pi) ** 2 * lev, Pi * (Pi * v ** 2 + 2 * lam * v - 2 * Sig))
    # G6: P/F = 4 lam/(Pi (b + sqrt D)) and 2/(1 + nu t + sqrt E) agree iff the two parts agree after scaling by Pi/(2 lam).
    b = 4 * Sig * tau + 2 * lam / Pi
    D = b ** 2 + 8 * Sig * (1 - lam * tau) ** 2 / Pi
    T = lam * tau
    k = Pi / (2 * lam)
    yield "G6  rational part of P/F", True, eq(k * b, 1 + NU * T)
    yield "G6  squared root part of P/F", True, eq(k ** 2 * D, (1 + NU * T) ** 2 + NU * (1 - T) ** 2)

    # Corollary 3.3. Part G has no row for it; upstream verifies it in T1.8 and T8.1(c).
    yield "C33 V - 1 = nu q (q - 2)/(4 + 2 nu q)", True, eq(V(nu, q) - 1, nu * q * (q - 2) / (4 + 2 * nu * q))
    yield "C33 sigma^2 - F = F nu q (q - 2)/(4 + 2 nu q)", True, eq(SIG2 - F, F * NU * qG * (qG - 2) / (4 + 2 * NU * qG))
    yield "B0  V(nu, 0) = 1", True, eq(V(nu, 0), Q.of(1))
    yield "B2  V(nu, 2) = 1", True, eq(V(nu, 2), Q.of(1))

    # Controls: each altered formula must be reported unequal.
    yield "C-1 numerator nu q^2/2", False, eq(SIG2 / F, (1 + NU * qG ** 2 / 2) / (1 + NU * qG / 2))
    yield "C-2 denominator nu q/4", False, eq(SIG2 / F, (1 + NU * qG ** 2 / 4) / (1 + NU * qG / 4))
    yield "C-3 nu without the factor 2", False, eq(SIG2 / F, V(Sig * Pi / lam ** 2, qG))
    yield "C-4 excess factor (q - 1)", False, eq(V(nu, q) - 1, nu * q * (q - 1) / (4 + 2 * nu * q))
    yield "C-5 excess denominator 2 + 2 nu q", False, eq(V(nu, q) - 1, nu * q * (q - 2) / (2 + 2 * nu * q))
    yield "C-6 wrong radicand in q+", False, zero_mod_root(V(nu, v + r) - v, v ** 2 - 4 * (v - 1) / nu)
    yield "C-7 V(nu, 1) = 1", False, eq(V(nu, 1), Q.of(1))


def grid():
    """The crossing as a sign statement, at exact rational points including both boundaries."""
    rng = random.Random(1001)
    pos = lambda: Fraction(rng.randint(1, 10 ** 6), rng.randint(1, 10 ** 6))
    n = bad = 0
    count = {"below": 0, "at": 0, "above": 0}
    for _ in range(2000):
        L, S, P = pos(), pos(), pos()
        f = S / L
        for x in (Fraction(0), Fraction(2), 2 - Fraction(1, 10 ** 30), 2 + Fraction(1, 10 ** 30), pos(), 2 * pos()):
            g = x * f * P
            s2 = (S + g * g / (2 * P)) / (L + g)
            n2 = 2 * S * P / L ** 2
            surface = (1 + n2 * x * x / 4) / (1 + n2 * x / 2)
            ok = (s2 / f == surface) and ((s2 > f) == (x > 2)) and ((s2 == f) == (x in (0, 2))) and L + g > 0
            n += 1
            bad += not ok
            count["above" if s2 > f else "at" if s2 == f else "below"] += 1
    return n, bad, count


def main():
    ok = True
    for name, expected, got in rows():
        good = got is expected
        ok &= good
        print(f"{'PASS' if good else 'FAIL'}  {name}: {'equal' if got else 'unequal'}")
    n, bad, count = grid()
    ok &= bad == 0 and all(count.values())
    print(f"{'PASS' if bad == 0 else 'FAIL'}  exact rational points: {n} tested, {bad} bad; "
          f"variance below/at/above the floor {count['below']}/{count['at']}/{count['above']}")
    neg = SIG2.at(lam=Fraction(1), Sig=Fraction(1), Pi=Fraction(1), G=Fraction(-1, 2))
    ok &= neg == Fraction(9, 4)
    print(f"{'PASS' if neg == Fraction(9, 4) else 'FAIL'}  negative gain G=-1/2 at lam=Sig=Pi=1: variance {neg} > F = 1 with q = -1/2")
    print("RESULT", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
