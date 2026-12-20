"""RLT-KF-001C: independent exact check of the derivatives, the root q*, the envelope and Proposition 3.5.

Standard library only: no SymPy, no Lean, nothing from the upstream repository. The exact quotient arithmetic
(polynomials with rational coefficients; a square root is a symbol r with a registered value of r^2) is the
accepted 001A/B module rlt-kf-001/symbolic/partg_independent.py, loaded by path and not modified.
Formulas are transcribed from thesis/Thesis_Draft_full.md (sections 3.2, 3.4, Proposition 3.5, section 4.1).
Rows named NC-C.. are altered formulas of REGISTRATION.md section 5 and must come out unequal.

Usage: python3 -I envelope_independent.py     exit 0 and a last line "RESULT PASS" iff every row is as expected
"""
import importlib.util
import random
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
# In the repository the accepted module is at rlt-kf-001/symbolic/; in an RLT-RV asset directory it sits beside this file.
ACCEPTED = next(p for p in (HERE / "partg_independent.py", HERE.parents[1] / "rlt-kf-001/symbolic/partg_independent.py")
                if p.is_file())
spec = importlib.util.spec_from_file_location("partg_independent", ACCEPTED)
A = importlib.util.module_from_spec(spec)
spec.loader.exec_module(A)
Q, V, zero_mod_root = A.Q, A.V, A.zero_mod_root
lam, Sig, Pi, G, nu, q, v, t, r = A.lam, A.Sig, A.Pi, A.G, A.nu, A.q, A.v, A.t, A.r
F, NU, SIG2 = A.F, A.NU, A.SIG2
eq = lambda a, b: (a - b).is_zero()


def dVdq(n, x):
    return n * (n * x ** 2 + 4 * x - 4) / (2 * (n * x + 2) ** 2)


def dVdnu(n, x):
    return x * (x - 2) / (n * x + 2) ** 2


def rows():
    Vq = V(nu, q)
    yield "KF-CD1 dV/dq = thesis form", True, eq(Vq.diff("q"), dVdq(nu, q))
    yield "KF-CD2 dV/dnu = thesis form", True, eq(Vq.diff("nu"), dVdnu(nu, q))
    yield "KF-CD3 dV/dq, Task 14 form", True, eq(dVdq(nu, q), nu * (nu * q ** 2 / 4 + q - 1) / (2 * (1 + nu * q / 2) ** 2))
    yield "KF-CD3 dV/dnu, Task 14 form", True, eq(dVdnu(nu, q), q * (q - 2) / (4 * (1 + nu * q / 2) ** 2))
    qs = 2 / (1 + r)                                   # r^2 = 1 + nu
    yield "KF-CS2 nu q^2 + 4q - 4 = (q - q*)(nu (q + q*) + 4)", True, \
        zero_mod_root(nu * q ** 2 + 4 * q - 4 - (q - qs) * (nu * (q + qs) + 4), 1 + nu)
    yield "KF-CS3 dV/dq(nu, q*) = 0", True, zero_mod_root(dVdq(nu, qs), 1 + nu)
    yield "KF-CS4 q* = 2(r - 1)/nu", True, zero_mod_root(qs - 2 * (r - 1) / nu, 1 + nu)
    yield "KF-CS5 nu q*^2/4 = 1 - q*", True, zero_mod_root(nu * qs ** 2 / 4 - (1 - qs), 1 + nu)
    yield "KF-CE1 V(nu, q*) = q*", True, zero_mod_root(V(nu, qs) - qs, 1 + nu)
    yield "KF-CE2 V(nu, q*) = (2 - q*)/(1 + nu q*/2)", True, zero_mod_root(V(nu, qs) - (2 - qs) / (1 + nu * qs / 2), 1 + nu)
    yield "KF-CM1/2 V(nu,q) - V(nu,v) factorisation", True, \
        eq(V(nu, q) - V(nu, v), nu * (q - v) * (nu * q * v + 2 * (q + v) - 4) / (2 * (nu * q + 2) * (nu * v + 2)))
    yield "KF-CM3 V(nu,q) - V(t,q) factorisation", True, \
        eq(V(nu, q) - V(t, q), q * (nu - t) * (q - 2) / ((nu * q + 2) * (t * q + 2)))
    yield "KF-CB4 dV/dq(nu, 0) = -nu/2", True, eq(dVdq(nu, Q.of(0)), -nu / 2)
    yield "KF-CB4 V - (q/2 - 1/nu) = (1 + 1/nu)/(1 + nu q/2)", True, eq(Vq - (q / 2 - 1 / nu), (1 + 1 / nu) / (1 + nu * q / 2))
    R2 = lam ** 2 + 2 * Sig * Pi                        # r^2 = lam^2 + 2 Sig Pi from here on
    p, gs = 2 * Sig / (lam + r), -lam + r
    yield "KF-CK1 Riccati 2 Sig - 2 lam p - Pi p^2 = 0", True, zero_mod_root(2 * Sig - 2 * lam * p - Pi * p ** 2, R2)
    yield "KF-CK2 G* = p Pi", True, zero_mod_root(gs - p * Pi, R2)
    yield "KF-CK3 (r/lam)^2 = 1 + nu", True, zero_mod_root((r / lam) ** 2 - (1 + NU), R2)
    yield "KF-CK3 q(G*) = 2/(1 + r/lam)", True, zero_mod_root(gs / (F * Pi) - 2 / (1 + r / lam), R2)
    yield "KF-CK3 p/F = 2/(1 + r/lam)", True, zero_mod_root(p / F - 2 / (1 + r / lam), R2)
    yield "KF-CK4 variance(G*) = p", True, zero_mod_root((Sig + gs ** 2 / (2 * Pi)) / (lam + gs) - p, R2)
    yield "KF-CK5 d sigma^2/dG = thesis form", True, \
        eq(SIG2.diff("G"), (G ** 2 + 2 * lam * G - 2 * Sig * Pi) / (2 * Pi * (lam + G) ** 2))
    yield "KF-CK6 G^2 + 2 lam G - 2 Sig Pi = (G - G*)(G + G* + 2 lam)", True, \
        zero_mod_root(G ** 2 + 2 * lam * G - 2 * Sig * Pi - (G - gs) * (G + gs + 2 * lam), R2)
    # Controls.
    Vd = Vq.diff("q")
    yield "NC-C01 dV/dq without the 2", False, eq(Vd, nu * (nu * q ** 2 + 4 * q - 4) / (nu * q + 2) ** 2)
    yield "NC-C02 dV/dq with +4", False, eq(Vd, nu * (nu * q ** 2 + 4 * q + 4) / (2 * (nu * q + 2) ** 2))
    yield "NC-C03 dV/dq sign flipped", False, eq(Vd, -dVdq(nu, q))
    yield "NC-C04 dV/dnu = q(2 - q)/(nu q + 2)^2", False, eq(Vq.diff("nu"), q * (2 - q) / (nu * q + 2) ** 2)
    yield "NC-C05 dV/dnu = q(q - 2)/(1 + nu q/2)^2", False, eq(Vq.diff("nu"), q * (q - 2) / (1 + nu * q / 2) ** 2)
    yield "NC-C06 dV/dq(nu, 2/(1 + sqrt nu)) = 0", False, zero_mod_root(dVdq(nu, 2 / (1 + r)), nu)
    yield "NC-C07 dV/dq(nu, (r - 1)/nu) = 0", False, zero_mod_root(dVdq(nu, (r - 1) / nu), 1 + nu)
    yield "NC-C08 V(nu, q*) = 1 - q*", False, zero_mod_root(V(nu, qs) - (1 - qs), 1 + nu)
    yield "NC-C09 V(nu, q*) = q*^2", False, zero_mod_root(V(nu, qs) - qs ** 2, 1 + nu)
    pw = 2 * Sig / (lam + r)                            # here r^2 = lam^2 + Sig Pi
    yield "NC-C20 Riccati with sqrt(lam^2 + Sig Pi)", False, zero_mod_root(2 * Sig - 2 * lam * pw - Pi * pw ** 2, lam ** 2 + Sig * Pi)


def V_(n, x):
    return (1 + n * x * x / 4) / (1 + n * x / 2)


def above_qstar(n, x):
    """x >= q*(n), for n > 0, x >= 0, exactly: the quadratic is increasing on x >= 0 and vanishes at q*."""
    return n * x * x + 4 * x - 4 >= 0


def value_ge_qstar(n, w):
    """w >= q*(n) = 2/(1 + sqrt(1 + n)), exactly, for w > 0: sqrt(1 + n) >= 2/w - 1."""
    k = 2 / w - 1
    return k <= 0 or 1 + n >= k * k


def grid():
    rng = random.Random(1003)
    pos = lambda: Fraction(rng.randint(1, 10 ** 6), rng.randint(1, 10 ** 6))
    n_pts = bad = 0
    seen = {"below": 0, "above": 0, "rise": 0, "fall": 0}
    for _ in range(4000):
        n = pos()
        xs = [Fraction(0), Fraction(2), pos(), pos(), 4 * pos()]
        for x in xs:
            d, quad = dVdq(Q.of(n), Q.of(x)).at(), n * x * x + 4 * x - 4
            ok = (d > 0) == (quad > 0) and (d == 0) == (quad == 0)          # KF-CS1, KF-CS6
            ok &= value_ge_qstar(n, V_(n, x))                                 # KF-CE3: V(n, x) >= q*(n) = V(n, q*)
            dn = dVdnu(Q.of(n), Q.of(x)).at()
            ok &= (dn > 0) == (x > 2) and (dn == 0) == (x in (0, 2))          # KF-CS7
            n_pts += 1
            bad += not ok
        a, b = sorted((pos(), 2 * pos()))
        if a < b:
            fa, fb = V_(n, a), V_(n, b)
            if not above_qstar(n, b):                                         # a < b <= q*: KF-CM1
                bad += not fa > fb
                seen["below"] += 1
            elif above_qstar(n, a):                                           # q* <= a < b: KF-CM2
                bad += not fa < fb
                seen["above"] += 1
        m1, m2 = sorted((pos(), pos()))
        x = 4 * pos()
        if m1 < m2 and x not in (0, 2):
            up = V_(m2, x) > V_(m1, x)                                        # KF-CM3
            bad += up != (x > 2)
            seen["rise" if x > 2 else "fall"] += 1
    return n_pts, bad, seen


def main():
    ok = True
    for name, expected, got in rows():
        good = got is expected
        ok &= good
        print(f"{'PASS' if good else 'FAIL'}  {name}: {'equal' if got else 'unequal'}")
    n, bad, seen = grid()
    ok &= bad == 0 and all(seen.values())
    print(f"{'PASS' if bad == 0 else 'FAIL'}  exact rational points: {n} sign/envelope tests and "
          f"{sum(seen.values())} monotonicity pairs ({seen}), {bad} bad")
    print("RESULT", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
