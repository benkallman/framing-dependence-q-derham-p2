#!/usr/bin/env python3
"""
Standalone pure-stdlib verifier for the Run 90C Erratum:
  /workspace/run56/run90c_erratum_uniqueness_and_handproof.md

Uses EXACT symbolic univariate rational-function arithmetic over Q(q)
(NOT numeric point sampling) and exact Z[q] polynomial arithmetic.
No third-party dependencies. Runs cleanly under 'python3 -I' from an
empty directory with zero files written and zero stderr.

Parts:
  A. Exact symbolic Q(q) verification of Theta_rat - Phi_all = d_{q,2} H + H d_{q,1}
     in all degrees on A^1 (a <= 8) and A^2 (a + b <= 6), plus exact evaluation at
     q = 1 proving t | H^1 and t | H^2.
  B. Exact symbolic Q(q) verification of the algebraic lemma identities used in the
     all-degrees hand proof of degrees 1 & 2, plus exact t-series identity for h_v.
  C. Exact mod-t^2 match with Run 84's homotopy and uniform p-adic valuation bounds
     at p = 2, 3, 5 for m <= 4 (A^1 up to a <= 40 verifying v_2 = -m stability across
     a <= 20 vs a <= 40; A^2 up to a, b <= 10 verifying sharp theoretical bounds).
  D. Exact Z[q] Bezout certificates U(q)[a]_q + V(q)[b]_q = [gcd(a,b)]_q and
     GL_2(Z[q]) Koszul reduction matrices for all 1 <= a, b <= 16, plus [n]_q(1) = n
     and Phi_{2^k}(1) = 2 (certifying the engine of Hom_D[t] = 0 on A^n).
  E. Genuine non-trivial 1-cell ambiguity test on A^2 in exact symbolic Q(q):
     H' = H + t(d_{q,2} L_1 - L_1 d_{q,1}) for nonzero L_1 in Hom_Q(Omega^2, Omega^0)
     satisfies d_{q,2} H' + H' d_{q,1} = Theta_rat - Phi_all and t | H', while
     (H' - H)/t |_{q=1} != 0 (not a filtered 2-coboundary d_q(t^2 M) - (t^2 M)d_q).
"""

from fractions import Fraction
import math
import sys
import time


# =============================================================================
# 1. Exact polynomial arithmetic in Q[q] and Z[q], and rational functions Q(q)
# =============================================================================

def zpoly_trim(p):
    """Trim trailing zeros from a tuple/list of ints representing Z[q]."""
    i = len(p)
    while i > 0 and p[i - 1] == 0:
        i -= 1
    return tuple(p[:i])


def zpoly_content(p):
    g = 0
    for c in p:
        g = math.gcd(g, abs(c))
    return g


def zpoly_primitive(p):
    p = zpoly_trim(p)
    if not p:
        return ()
    g = zpoly_content(p)
    sign = -1 if p[-1] < 0 else 1
    return tuple((sign * c) // g for c in p)


def zpoly_add(a, b):
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] += b[i]
    return zpoly_trim(res)


def zpoly_sub(a, b):
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] -= b[i]
    return zpoly_trim(res)


def zpoly_mul(a, b):
    if not a or not b:
        return ()
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    res[i + j] += ai * bj
    return zpoly_trim(res)


def zpoly_divmod_exact_q(a, b):
    """Exact polynomial division in Q[q] returning (quot, rem) with Fraction coeffs."""
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    b = list(b)
    while b and b[-1] == 0:
        b.pop()
    if not b:
        raise ZeroDivisionError("Polynomial division by zero")
    da, db = len(a) - 1, len(b) - 1
    if da < db:
        return [], a
    quot = [Fraction(0)] * (da - db + 1)
    rem = [Fraction(c) for c in a]
    lb = Fraction(b[-1])
    for i in range(da - db, -1, -1):
        c = rem[i + db] / lb
        quot[i] = c
        if c:
            for j in range(db + 1):
                rem[i + j] -= c * b[j]
    while rem and rem[-1] == 0:
        rem.pop()
    return quot, rem


def zpoly_gcd(a, b):
    """Exact primitive GCD in Z[q] via primitive Euclidean algorithm."""
    a = zpoly_primitive(a)
    b = zpoly_primitive(b)
    while b:
        # Pseudo-remainder in Z[q]
        if len(a) < len(b):
            a, b = b, a
        rem = list(a)
        db = len(b) - 1
        lb = b[-1]
        while len(rem) - 1 >= db:
            shift = len(rem) - 1 - db
            lr = rem[-1]
            g = math.gcd(abs(lr), abs(lb))
            mult_r = lb // g
            mult_b = lr // g
            rem = [c * mult_r for c in rem]
            for j in range(db + 1):
                rem[shift + j] -= mult_b * b[j]
            while rem and rem[-1] == 0:
                rem.pop()
        a, b = b, zpoly_primitive(rem)
    return a


def zpoly_exact_div(a, b):
    """Exact division a / b in Z[q] assuming b | a in Z[q]."""
    if not a:
        return ()
    quot, rem = zpoly_divmod_exact_q(a, b)
    assert not rem, "Non-exact polynomial division"
    out = []
    for c in quot:
        assert c.denominator == 1, "Non-integer quotient in zpoly_exact_div"
        out.append(c.numerator)
    return zpoly_trim(out)


def zpoly_eval(p, val):
    res = 0
    for c in reversed(p):
        res = res * val + c
    return res


def qint_poly(n):
    """Return [n]_q = 1 + q + ... + q^{n-1} in Z[q]."""
    if n == 0:
        return ()
    return tuple([1] * n)


class RatFunc:
    """Exact element of Q(q), stored as reduced (num, den) in Z[q] x Z[q], den_lc > 0."""
    __slots__ = ("num", "den")

    def __init__(self, num, den=(1,)):
        num = zpoly_trim(num)
        den = zpoly_trim(den)
        if not den:
            raise ZeroDivisionError("Zero denominator in Q(q)")
        if not num:
            self.num = ()
            self.den = (1,)
            return
        if den[-1] < 0:
            num = tuple(-c for c in num)
            den = tuple(-c for c in den)
        g_int = math.gcd(zpoly_content(num), zpoly_content(den))
        if g_int > 1:
            num = tuple(c // g_int for c in num)
            den = tuple(c // g_int for c in den)
        if len(den) > 1 and len(num) > 1:
            g_poly = zpoly_gcd(num, den)
            if len(g_poly) > 1:
                num = zpoly_exact_div(num, g_poly)
                den = zpoly_exact_div(den, g_poly)
                if den[-1] < 0:
                    num = tuple(-c for c in num)
                    den = tuple(-c for c in den)
                g_int2 = math.gcd(zpoly_content(num), zpoly_content(den))
                if g_int2 > 1:
                    num = tuple(c // g_int2 for c in num)
                    den = tuple(c // g_int2 for c in den)
        self.num = num
        self.den = den

    @staticmethod
    def from_int(n):
        return RatFunc((n,), (1,)) if n else RF_ZERO

    @staticmethod
    def from_frac(f):
        return RatFunc((f.numerator,), (f.denominator,)) if f else RF_ZERO

    @staticmethod
    def q_pow(k):
        if k == 0:
            return RF_ONE
        return RatFunc(tuple([0] * k + [1]), (1,))

    @staticmethod
    def qint(n):
        return RatFunc(qint_poly(n), (1,))

    def is_zero(self):
        return not self.num

    def __bool__(self):
        return bool(self.num)

    def __eq__(self, other):
        if isinstance(other, int):
            other = RatFunc.from_int(other)
        return self.num == other.num and self.den == other.den

    def __neg__(self):
        if not self.num:
            return RF_ZERO
        r = RatFunc.__new__(RatFunc)
        r.num = tuple(-c for c in self.num)
        r.den = self.den
        return r

    def __add__(self, other):
        if isinstance(other, int):
            other = RatFunc.from_int(other)
        if not self.num:
            return other
        if not other.num:
            return self
        if self.den == other.den:
            return RatFunc(zpoly_add(self.num, other.num), self.den)
        return RatFunc(
            zpoly_add(zpoly_mul(self.num, other.den), zpoly_mul(other.num, self.den)),
            zpoly_mul(self.den, other.den),
        )

    def __sub__(self, other):
        if isinstance(other, int):
            other = RatFunc.from_int(other)
        return self + (-other)

    def __mul__(self, other):
        if isinstance(other, int):
            other = RatFunc.from_int(other)
        if not self.num or not other.num:
            return RF_ZERO
        return RatFunc(zpoly_mul(self.num, other.num), zpoly_mul(self.den, other.den))

    def __truediv__(self, other):
        if isinstance(other, int):
            other = RatFunc.from_int(other)
        if not other.num:
            raise ZeroDivisionError("Division by zero RatFunc")
        if not self.num:
            return RF_ZERO
        return RatFunc(zpoly_mul(self.num, other.den), zpoly_mul(self.den, other.num))

    def eval_at_1(self):
        """Exact evaluation at q = 1 as a Fraction (raises if pole at q = 1)."""
        d = zpoly_eval(self.den, 1)
        if d == 0:
            raise ZeroDivisionError("Pole at q = 1")
        return Fraction(zpoly_eval(self.num, 1), d)

    def __repr__(self):
        return f"RatFunc({self.num}, {self.den})"


RF_ZERO = RatFunc((), (1,))
RF_ONE = RatFunc((1,), (1,))
RF_Q = RatFunc((0, 1), (1,))
RF_T = RatFunc((-1, 1), (1,))  # t = q - 1

# Cache [n]_q and n/[n]_q and [n]_q/n as RatFunc
_QINT_CACHE = {}
_H_CACHE = {}
_HINV_CACHE = {}


def rf_qint(n):
    if n not in _QINT_CACHE:
        _QINT_CACHE[n] = RatFunc.qint(n)
    return _QINT_CACHE[n]


def rf_h(m):
    """[m+1]_q / (m+1) in Q(q)."""
    if m not in _H_CACHE:
        _H_CACHE[m] = RatFunc(qint_poly(m + 1), (m + 1,))
    return _H_CACHE[m]


def rf_hinv(m):
    """(m+1) / [m+1]_q in Q(q)."""
    if m not in _HINV_CACHE:
        _HINV_CACHE[m] = RatFunc((m + 1,), qint_poly(m + 1))
    return _HINV_CACHE[m]


# =============================================================================
# 2. Multivariate polynomials over Q(q): dict of exponent-tuple -> RatFunc
# =============================================================================

def mp_add(A, B, sign=1):
    out = dict(A)
    for k, v in B.items():
        val = v if sign == 1 else -v
        if k in out:
            s = out[k] + val
            if s.is_zero():
                del out[k]
            else:
                out[k] = s
        else:
            if not val.is_zero():
                out[k] = val
    return out


def mp_scale(A, c):
    if c.is_zero():
        return {}
    out = {}
    for k, v in A.items():
        p = v * c
        if not p.is_zero():
            out[k] = p
    return out


def mp_mul_1d(A, B):
    out = {}
    for i, ai in A.items():
        for j, bj in B.items():
            k = i + j
            p = ai * bj
            if k in out:
                s = out[k] + p
                if s.is_zero():
                    del out[k]
                else:
                    out[k] = s
            elif not p.is_zero():
                out[k] = p
    return out


def mp_mul_2d(A, B):
    out = {}
    for (i1, j1), a1 in A.items():
        for (i2, j2), b1 in B.items():
            k = (i1 + i2, j1 + j2)
            p = a1 * b1
            if k in out:
                s = out[k] + p
                if s.is_zero():
                    del out[k]
                else:
                    out[k] = s
            elif not p.is_zero():
                out[k] = p
    return out


def mp_eval_at_1(A):
    """Evaluate every Q(q) coefficient at q = 1; return dict of nonzero Fraction coeffs."""
    out = {}
    for k, v in A.items():
        ev = v.eval_at_1()
        if ev != 0:
            out[k] = ev
    return out


# 1D operators in u
def P_a_1d(a):
    res = {0: RF_ONE}
    for r in range(a):
        res = mp_mul_1d(res, {1: RF_ONE, 0: -RatFunc.q_pow(r)})
    return res


def u_minus_1_pow(a):
    res = {0: RF_ONE}
    for _ in range(a):
        res = mp_mul_1d(res, {1: RF_ONE, 0: -RF_ONE})
    return res


def qdu_1d(A):
    out = {}
    for du, c in A.items():
        if du > 0:
            out[du - 1] = c * rf_qint(du)
    return out


def hu_1d(A):
    return {du: c * rf_h(du) for du, c in A.items()}


# 2D operators in (u, v)
def P_a_2d(a):
    res = {(0, 0): RF_ONE}
    for r in range(a):
        res = mp_mul_2d(res, {(1, 0): RF_ONE, (0, 1): -RatFunc.q_pow(r)})
    return res


def u_minus_v_pow_vb(a, b):
    res = {(0, b): RF_ONE}
    for _ in range(a):
        res = mp_mul_2d(res, {(1, 0): RF_ONE, (0, 1): -RF_ONE})
    return res


def mul_vb(A, b):
    if b == 0:
        return dict(A)
    return {(du, dv + b): c for (du, dv), c in A.items()}


def qdu_2d(A):
    out = {}
    for (du, dv), c in A.items():
        if du > 0:
            out[(du - 1, dv)] = c * rf_qint(du)
    return out


def qdv_2d(A):
    out = {}
    for (du, dv), c in A.items():
        if dv > 0:
            out[(du, dv - 1)] = c * rf_qint(dv)
    return out


def Tv_2d(A):
    return {(du, dv): c * RatFunc.q_pow(dv) for (du, dv), c in A.items()}


def hu_2d(A):
    return {(du, dv): c * rf_h(du) for (du, dv), c in A.items()}


def hv_2d(A):
    return {(du, dv): c * rf_h(dv) for (du, dv), c in A.items()}


# =============================================================================
# PART A: Exact symbolic Q(q) homotopy check & t | H on A^1 and A^2
# =============================================================================

def part_a():
    # A1: A^1 for a <= 8
    max_a1 = 8
    a1_checks = 0
    for a in range(max_a1 + 1):
        theta0 = u_minus_1_pow(a)
        phi0 = P_a_1d(a)
        if a == 0:
            h1_dq1 = {}
        else:
            h1_val = mp_scale(mp_add(theta0, phi0, -1), RF_ONE / rf_qint(a))
            # Check t | H^1 by exact evaluation at q = 1
            assert not mp_eval_at_1(h1_val), f"A^1 t | H^1 failed at a={a}"
            h1_dq1 = mp_scale(h1_val, rf_qint(a))
        assert not mp_add(mp_add(theta0, phi0, -1), h1_dq1, -1), f"A^1 deg0 failed a={a}"
        a1_checks += 1

    for a in range(1, max_a1 + 1):
        theta1 = hu_1d(mp_scale(u_minus_1_pow(a - 1), RatFunc.from_int(a) / rf_qint(a)))
        phi1 = P_a_1d(a - 1)
        h1_val = mp_scale(mp_add(u_minus_1_pow(a), P_a_1d(a), -1), RF_ONE / rf_qint(a))
        dq2_h1 = qdu_1d(h1_val)
        assert not mp_add(mp_add(theta1, phi1, -1), dq2_h1, -1), f"A^1 deg1 failed a={a}"
        a1_checks += 1

    # A2: A^2 for a + b <= 6
    max_d = 6
    a2_checks = 0

    def H1_dx(a, b):
        # H^1(x^{a-1} y^b dx) = ((u-v)^a - P_a(u,v)) v^b / [a]_q
        return mp_scale(mp_add(u_minus_v_pow_vb(a, b), mul_vb(P_a_2d(a), b), -1), RF_ONE / rf_qint(a))

    def H2_dv(a, b):
        # H^2(x^{a-1} y^{b-1} dx^dy)|_dv = (1/[a]_q) [ (b/[b]_q) h_v((u-v)^a v^{b-1}) - P_a(u,v) v^{b-1} ]
        term1 = mp_scale(hv_2d(u_minus_v_pow_vb(a, b - 1)), RatFunc.from_int(b) / rf_qint(b))
        term2 = mul_vb(P_a_2d(a), b - 1)
        return mp_scale(mp_add(term1, term2, -1), RF_ONE / rf_qint(a))

    # Degree 0: x^a y^b
    for a in range(max_d + 1):
        for b in range(max_d + 1 - a):
            theta0 = u_minus_v_pow_vb(a, b)
            phi0 = mul_vb(P_a_2d(a), b)
            rhs = mp_scale(H1_dx(a, b), rf_qint(a)) if a >= 1 else {}
            assert not mp_add(mp_add(theta0, phi0, -1), rhs, -1), f"A^2 deg0 fail ({a},{b})"
            a2_checks += 1

    # Degree 1, dx-basis: x^{a-1} y^b dx (a >= 1, b >= 0)
    for a in range(1, max_d + 1):
        for b in range(max_d + 1 - a):
            h1 = H1_dx(a, b)
            assert not mp_eval_at_1(h1), f"A^2 t | H^1 failed ({a},{b})"
            c_a = RatFunc.from_int(a) / rf_qint(a)
            # du-component
            theta1_du = hu_2d(mp_scale(u_minus_v_pow_vb(a - 1, b), c_a))
            phi1_du = mul_vb(P_a_2d(a - 1), b)
            rhs_du = qdu_2d(h1)
            assert not mp_add(mp_add(theta1_du, phi1_du, -1), rhs_du, -1), f"A^2 dx du fail ({a},{b})"
            # dv-component
            theta1_dv = mp_scale(hv_2d(u_minus_v_pow_vb(a - 1, b)), -c_a)
            phi1_dv = mp_scale(Tv_2d(mul_vb(P_a_2d(a - 1), b)), -RF_ONE)
            rhs_dv = qdv_2d(h1)
            if b >= 1:
                rhs_dv = mp_add(rhs_dv, mp_scale(H2_dv(a, b), -rf_qint(b)))
            assert not mp_add(mp_add(theta1_dv, phi1_dv, -1), rhs_dv, -1), f"A^2 dx dv fail ({a},{b})"
            a2_checks += 1

    # Degree 1, dy-basis: x^a y^{b-1} dy (a >= 0, b >= 1)
    for a in range(max_d + 1):
        for b in range(1, max_d + 1 - a):
            c_b = RatFunc.from_int(b) / rf_qint(b)
            theta1_dv = hv_2d(mp_scale(u_minus_v_pow_vb(a, b - 1), c_b))
            phi1_dv = mul_vb(P_a_2d(a), b - 1)
            rhs_dv = mp_scale(H2_dv(a, b), rf_qint(a)) if a >= 1 else {}
            assert not mp_add(mp_add(theta1_dv, phi1_dv, -1), rhs_dv, -1), f"A^2 dy dv fail ({a},{b})"
            a2_checks += 1

    # Degree 2: x^{a-1} y^{b-1} dx ^ dy (a >= 1, b >= 1)
    for a in range(1, max_d + 1):
        for b in range(1, max_d + 1 - a):
            h2 = H2_dv(a, b)
            assert not mp_eval_at_1(h2), f"A^2 t | H^2 failed ({a},{b})"
            c_ab = (RatFunc.from_int(a) / rf_qint(a)) * (RatFunc.from_int(b) / rf_qint(b))
            theta2 = hu_2d(hv_2d(mp_scale(u_minus_v_pow_vb(a - 1, b - 1), c_ab)))
            phi2 = mul_vb(P_a_2d(a - 1), b - 1)
            rhs2 = qdu_2d(h2)
            assert not mp_add(mp_add(theta2, phi2, -1), rhs2, -1), f"A^2 deg2 fail ({a},{b})"
            a2_checks += 1

    print(f"[PASS] Part A: Exact symbolic Q(q) homotopy & t|H on A^1 ({a1_checks} checks) and A^2 ({a2_checks} checks)")


# =============================================================================
# PART B: Exact verification of Lemma A identities & h_v t-series formula
# =============================================================================

def part_b():
    max_d = 6
    checks = 0
    for a in range(1, max_d + 1):
        Pa = P_a_2d(a)
        Pam1 = P_a_2d(a - 1)
        # (1) qd_u(P_a) = [a]_q P_{a-1}
        assert not mp_add(qdu_2d(Pa), mp_scale(Pam1, rf_qint(a)), -1)
        # (2) qd_v(P_a) = -[a]_q T_v(P_{a-1})
        assert not mp_add(qdv_2d(Pa), mp_scale(Tv_2d(Pam1), -rf_qint(a)), -1)
        checks += 2

        for b in range(max_d + 1 - a):
            # (3) qd_v(P_a v^b) = -[a]_q T_v(P_{a-1} v^b) + [b]_q P_a v^{b-1}
            lhs3 = qdv_2d(mul_vb(Pa, b))
            rhs3 = mp_scale(Tv_2d(mul_vb(Pam1, b)), -rf_qint(a))
            if b >= 1:
                rhs3 = mp_add(rhs3, mp_scale(mul_vb(Pa, b - 1), rf_qint(b)))
            assert not mp_add(lhs3, rhs3, -1)

            # (4) qd_u((u-v)^a v^b) = a h_u((u-v)^{a-1} v^b)
            f = u_minus_v_pow_vb(a, b)
            assert not mp_add(qdu_2d(f), mp_scale(hu_2d(u_minus_v_pow_vb(a - 1, b)), RatFunc.from_int(a)), -1)

            # (5) qd_v((u-v)^a v^b) = -a h_v((u-v)^{a-1} v^b) + b h_v((u-v)^a v^{b-1})
            rhs5 = mp_scale(hv_2d(u_minus_v_pow_vb(a - 1, b)), RatFunc.from_int(-a))
            if b >= 1:
                rhs5 = mp_add(rhs5, mp_scale(hv_2d(u_minus_v_pow_vb(a, b - 1)), RatFunc.from_int(b)))
            assert not mp_add(qdv_2d(f), rhs5, -1)

            # (6) qd_u o h_v = h_v o qd_u
            assert not mp_add(qdu_2d(hv_2d(f)), hv_2d(qdu_2d(f)), -1)
            checks += 4

    # (7) Exact t-series formula:
    # h_v(x^a y^{b-1}) = sum_{j>=0} (t^j / (j+1)) sum_{r=0}^j (-1)^r C(a,r) C(b-1, j-r) x^{a-r} y^{b-1+r}
    # Verify against exact hv_2d((u-v)^a v^{b-1}) expanded in t = q - 1 and (x, y) = (u - v, v) up to t^5.
    M = 5
    t_checks = 0
    for a in range(max_d + 1):
        for b in range(1, max_d + 1 - a):
            # Exact LHS in (u, v) over Q(q), converted to (x, y) by u = x + y, v = y, then expanded in t up to t^M
            # Compute directly in truncated Q[t]/(t^{M+1})!
            # [n]_q / n = sum_{j=0}^M (1/(j+1)) C(n-1, j) t^j
            lhs_xy = {}  # (dx, dy) -> list of M+1 Fractions
            # Expand (u-v)^a v^{b-1} = sum_{k=0}^a (-1)^k C(a,k) u^{a-k} v^{b-1+k}
            for k in range(a + 1):
                c_k = Fraction((-1) ** k * math.comb(a, k))
                n = b + k  # v-exponent is n - 1
                # h_v(v^{n-1}) = ([n]_q / n) v^{n-1}
                # u^{a-k} = (x + y)^{a-k} = sum_{s=0}^{a-k} C(a-k, s) x^s y^{a-k-s}
                for s in range(a - k + 1):
                    c_ks = c_k * math.comb(a - k, s)
                    dx = s
                    dy = b - 1 + k + (a - k - s)  # = a + b - 1 - s
                    key = (dx, dy)
                    if key not in lhs_xy:
                        lhs_xy[key] = [Fraction(0)] * (M + 1)
                    for j in range(M + 1):
                        lhs_xy[key][j] += c_ks * Fraction(math.comb(n - 1, j), j + 1)

            # RHS from explicit binomial formula
            rhs_xy = {}
            for j in range(M + 1):
                for r in range(min(j, a) + 1):
                    if j - r > b - 1:
                        continue
                    coeff = Fraction((-1) ** r * math.comb(a, r) * math.comb(b - 1, j - r), j + 1)
                    key = (a - r, b - 1 + r)
                    if key not in rhs_xy:
                        rhs_xy[key] = [Fraction(0)] * (M + 1)
                    rhs_xy[key][j] += coeff

            all_keys = set(lhs_xy.keys()) | set(rhs_xy.keys())
            for key in all_keys:
                lv = lhs_xy.get(key, [Fraction(0)] * (M + 1))
                rv = rhs_xy.get(key, [Fraction(0)] * (M + 1))
                assert lv == rv, f"h_v binomial series mismatch at ({a},{b}), key={key}"
            t_checks += 1

    print(f"[PASS] Part B: Exact Lemma A operator identities ({checks} Q(q) checks) & h_v binomial t-series ({t_checks} checks)")


# =============================================================================
# PART C: Run 84 mod-t^2 match & uniform p-adic valuation bounds (p = 2, 3, 5)
# =============================================================================

def ps_mul(a, b, M):
    out = [Fraction(0)] * (M + 1)
    for i in range(M + 1):
        if a[i]:
            for j in range(M + 1 - i):
                if b[j]:
                    out[i + j] += a[i] * b[j]
    return out


def ps_inv(a, M):
    assert a[0] != 0
    inv0 = Fraction(1) / a[0]
    out = [Fraction(0)] * (M + 1)
    out[0] = inv0
    for m in range(1, M + 1):
        s = Fraction(0)
        for k in range(1, m + 1):
            if a[k] and out[m - k]:
                s += a[k] * out[m - k]
        out[m] = -s * inv0
    return out


def qint_over_n_ps(n, M):
    """[n]_q / n as truncated power series in t up to t^M."""
    return [Fraction(math.comb(n - 1, j), j + 1) for j in range(M + 1)]


def v_p(frac, p):
    if frac == 0:
        return 10**9
    num, den = abs(frac.numerator), frac.denominator
    v = 0
    while num % p == 0:
        num //= p
        v += 1
    while den % p == 0:
        den //= p
        v -= 1
    return v


def part_c():
    M = 4
    primes = [2, 3, 5]

    # C1: A^1 uniform p-adic bounds up to a = 40 (comparing a <= 20 vs a <= 40)
    # In x = u - 1 coordinate: (u-1)^a - P_a(u) = x^a - prod_{r=0}^{a-1}(x - ((1+t)^r - 1))
    min_vp_20 = {(p, m): 10**9 for p in primes for m in range(1, M + 1)}
    min_vp_40 = {(p, m): 10**9 for p in primes for m in range(1, M + 1)}

    for a in range(1, 41):
        # Compute P_a(x + 1) = prod_{r=0}^{a-1} (x - ((1+t)^r - 1)) mod t^{M+1}
        # Represent as dict: k (power of y = 1, i.e., x^{a-k}) -> ps(t) of length M+1, only k <= M needed!
        poly = {0: [Fraction(1)] + [Fraction(0)] * M}
        for r in range(a):
            # factor = x - ((1+t)^r - 1), shift k by 0 (for x) or +1 (for -((1+t)^r - 1))
            qr_m1 = [Fraction(0)] + [Fraction(math.comb(r, j)) for j in range(1, M + 1)]
            new_poly = {}
            for k, ps in poly.items():
                # multiply by x (keeps k)
                if k not in new_poly:
                    new_poly[k] = [Fraction(0)] * (M + 1)
                for m in range(M + 1):
                    new_poly[k][m] += ps[m]
                # multiply by -((1+t)^r - 1) (increments k by 1)
                if k + 1 <= M:
                    prod = ps_mul(ps, qr_m1, M)
                    if k + 1 not in new_poly:
                        new_poly[k + 1] = [Fraction(0)] * (M + 1)
                    for m in range(M + 1):
                        new_poly[k + 1][m] -= prod[m]
            poly = new_poly

        # Numerator x^a - P_a(x+1) has k >= 1 terms with negated sign
        inv_qint_a = [c / a for c in ps_inv(qint_over_n_ps(a, M), M)]
        for k in range(1, M + 1):
            if k not in poly:
                continue
            num_ps = [-c for c in poly[k]]
            h1_ps = ps_mul(num_ps, inv_qint_a, M)
            assert h1_ps[0] == 0, f"A^1 t|H^1 failed at a={a}"
            # Check Run 84 mod t^2 match: coeff of t^1 is (a-1)/2 for k=1, 0 for k>1
            if k == 1:
                assert h1_ps[1] == Fraction(a - 1, 2), f"Run 84 A^1 mismatch at a={a}"
            else:
                assert h1_ps[1] == 0
            for m in range(1, M + 1):
                for p in primes:
                    vp = v_p(h1_ps[m], p)
                    assert vp >= -m, f"H^1 bound violated: a={a}, m={m}, p={p}, vp={vp}"
                    if a <= 20 and vp < min_vp_20[(p, m)]:
                        min_vp_20[(p, m)] = vp
                    if vp < min_vp_40[(p, m)]:
                        min_vp_40[(p, m)] = vp

    # Verify sharp v_2 = -m stability across a <= 20 vs a <= 40
    for m in range(1, M + 1):
        assert min_vp_20[(2, m)] == -m and min_vp_40[(2, m)] == -m, (
            f"v_2 stability failed at m={m}: {min_vp_20[(2, m)]} vs {min_vp_40[(2, m)]}"
        )

    # C2: A^2 H^2_m uniform p-adic bounds and Run 84 mod t^2 match for 1 <= a, b <= 10
    min_h2_vp = {(p, m): 10**9 for p in primes for m in range(1, M + 1)}
    for a in range(1, 11):
        inv_qint_a = [c / a for c in ps_inv(qint_over_n_ps(a, M), M)]
        # Precompute x^a - P_a(x+y, y) in x^{a-k} y^k (same poly as A^1!)
        poly = {0: [Fraction(1)] + [Fraction(0)] * M}
        for r in range(a):
            qr_m1 = [Fraction(0)] + [Fraction(math.comb(r, j)) for j in range(1, M + 1)]
            new_poly = {}
            for k, ps in poly.items():
                if k not in new_poly:
                    new_poly[k] = [Fraction(0)] * (M + 1)
                for m in range(M + 1):
                    new_poly[k][m] += ps[m]
                if k + 1 <= M:
                    prod = ps_mul(ps, qr_m1, M)
                    if k + 1 not in new_poly:
                        new_poly[k + 1] = [Fraction(0)] * (M + 1)
                    for m in range(M + 1):
                        new_poly[k + 1][m] -= prod[m]
            poly = new_poly

        for b in range(1, 11):
            beta_b = ps_inv(qint_over_n_ps(b, M), M)
            # Bracket in (x, y) for each r = 1..M (r = 0 cancels identically!):
            # coeff of x^{a-r} y^{b-1+r} in (b/[b]_q) h_v(x^a y^{b-1}) - P_a(x+y, y) y^{b-1}
            for r in range(1, min(M, a) + 1):
                hv_r = [
                    Fraction((-1) ** r * math.comb(a, r) * math.comb(b - 1, j - r), j + 1)
                    if j >= r else Fraction(0)
                    for j in range(M + 1)
                ]
                term1 = ps_mul(beta_b, hv_r, M)
                term2 = poly.get(r, [Fraction(0)] * (M + 1))
                bracket_r = [term1[m] - term2[m] for m in range(M + 1)]
                h2_r = ps_mul(bracket_r, inv_qint_a, M)
                assert h2_r[0] == 0, f"A^2 t|H^2 failed at ({a},{b})"
                # Check Run 84 mod t^2 match: coeff of t^1 is (a-2)/2 for r=1, 0 for r>1
                if r == 1:
                    assert h2_r[1] == Fraction(a - 2, 2), f"Run 84 A^2 H^2 mismatch at ({a},{b}): {h2_r[1]}"
                else:
                    assert h2_r[1] == 0
                for m in range(1, M + 1):
                    for p in primes:
                        vp = v_p(h2_r[m], p)
                        # Theoretical bound: v_p >= -m - floor(log_p(m))
                        bound = -m - int(math.floor(math.log(m, p)))
                        assert vp >= bound, f"H^2 bound violated: ({a},{b}), m={m}, p={p}, vp={vp} < {bound}"
                        if vp < min_h2_vp[(p, m)]:
                            min_h2_vp[(p, m)] = vp

    v2_str = ", ".join(f"m={m}:{min_vp_40[(2, m)]}" for m in range(1, M + 1))
    print(f"[PASS] Part C: Run 84 mod-t^2 match & uniform p-adic bounds (A^1 a<=40 min v_2: {v2_str}; A^2 H^2 bounds hold)")


# =============================================================================
# PART D: Exact Z[q] Bezout certificates & GL_2(Z[q]) Koszul reduction
# =============================================================================

def zpoly_bezout_qint(a, b):
    """
    Construct explicit U, V in Z[q] and M in GL_2(Z[q]) via the q-Euclidean algorithm
    such that M * ([a]_q, [b]_q)^T = ([gcd(a,b)]_q, 0)^T and det(M) in {1, -1}.
    """
    # Track matrix M = [[m00, m01], [m10, m11]] over Z[q]
    m00, m01 = (1,), ()
    m10, m11 = (), (1,)
    x, y = a, b
    while y != 0:
        s, r = divmod(x, y)
        # [x]_q = q^r * ([s*y]_q / [y]_q) * [y]_q + [r]_q
        # where [s*y]_q / [y]_q = 1 + q^y + q^{2y} + ... + q^{(s-1)y} in Z[q]
        c_list = [0] * (r + (s - 1) * y + 1) if s > 0 else []
        for k in range(s):
            c_list[r + k * y] = 1
        c_poly = zpoly_trim(c_list)
        # Row op: (row0, row1) -> (row1, row0 - c_poly * row1)
        new_m00, new_m01 = m10, m11
        new_m10 = zpoly_sub(m00, zpoly_mul(c_poly, m10))
        new_m11 = zpoly_sub(m01, zpoly_mul(c_poly, m11))
        m00, m01, m10, m11 = new_m00, new_m01, new_m10, new_m11
        x, y = y, r
    return m00, m01, m10, m11, x


def part_d():
    bezout_count = 0
    for a in range(1, 17):
        for b in range(1, 17):
            u, v, w, z, g = zpoly_bezout_qint(a, b)
            assert g == math.gcd(a, b)
            qa, qb, qg = qint_poly(a), qint_poly(b), qint_poly(g)
            # Row 0: u [a]_q + v [b]_q = [g]_q
            assert zpoly_add(zpoly_mul(u, qa), zpoly_mul(v, qb)) == qg
            # Row 1: w [a]_q + z [b]_q = 0
            assert zpoly_add(zpoly_mul(w, qa), zpoly_mul(z, qb)) == ()
            # det(M) = u*z - v*w in {+1, -1}
            det = zpoly_sub(zpoly_mul(u, z), zpoly_mul(v, w))
            assert det in ((1,), (-1,)), f"det(M) = {det} not a unit for ({a},{b})"
            bezout_count += 1

    # Verify [n]_q(1) = n != 0 and Phi_{2^k}(1) = 2 != 0
    for n in range(1, 33):
        assert zpoly_eval(qint_poly(n), 1) == n
    for k in range(1, 7):
        # Phi_{2^k}(q) = 1 + q^{2^{k-1}}
        phi_2k = tuple([1] + [0] * (2 ** (k - 1) - 1) + [1])
        assert zpoly_eval(phi_2k, 1) == 2

    print(f"[PASS] Part D: Exact Z[q] Bezout & GL_2(Z[q]) Koszul reduction ({bezout_count} pairs 1<=a,b<=16) & Phi_{{2^k}}(1)=2")


# =============================================================================
# PART E: Genuine non-trivial 1-cell ambiguity on A^2 in exact symbolic Q(q)
# =============================================================================

def part_e():
    """
    Construct an explicit nonzero L_1 in Hom_Q(Omega^2_{A^2}, Omega^0_{A^2}):
      L_1(x^i y^j dx^dy) = (u - v) if (i, j) == (0, 0) else 0,
    and set delta_H = t (d_{q,2} L_1 - L_1 d_{q,1}), i.e.:
      delta_H^1(omega) = -t L_1(d_{q,1}(omega)),
      delta_H^2(eta)   = +t d_{q,2}(L_1(eta)).
    Verify in exact symbolic Q(q) for all a + b <= 5 that H' = H + delta_H:
      1. satisfies d_{q,2} H' + H' d_{q,1} = Theta_rat - Phi_all in all degrees 0, 1, 2;
      2. satisfies t | H' (i.e., H'|_{q=1} = 0);
      3. satisfies (H' - H) / t |_{q=1} != 0 (so H' - H is NOT a filtered 2-coboundary
         d_{q,2}(t^2 M) - (t^2 M) d_{q,1}, which vanishes mod t^2).
    """
    max_d = 5

    # L_1(x^i y^j dx^dy) as a polynomial in (u, v) over Q(q)
    def L1(i, j):
        if i == 0 and j == 0:
            return {(1, 0): RF_ONE, (0, 1): -RF_ONE}  # u - v = x
        return {}

    def H1_dx(a, b):
        return mp_scale(mp_add(u_minus_v_pow_vb(a, b), mul_vb(P_a_2d(a), b), -1), RF_ONE / rf_qint(a))

    def H2_dv(a, b):
        term1 = mp_scale(hv_2d(u_minus_v_pow_vb(a, b - 1)), RatFunc.from_int(b) / rf_qint(b))
        term2 = mul_vb(P_a_2d(a), b - 1)
        return mp_scale(mp_add(term1, term2, -1), RF_ONE / rf_qint(a))

    # delta_H^1 on x^{a-1} y^b dx: d_{q,1}(x^{a-1} y^b dx) = -[b]_q x^{a-1} y^{b-1} dx^dy
    def dH1_dx(a, b):
        if b == 0:
            return {}
        return mp_scale(L1(a - 1, b - 1), RF_T * rf_qint(b))  # -t * (-[b]_q) * L1

    # delta_H^1 on x^a y^{b-1} dy: d_{q,1}(x^a y^{b-1} dy) = +[a]_q x^{a-1} y^{b-1} dx^dy
    def dH1_dy(a, b):
        if a == 0:
            return {}
        return mp_scale(L1(a - 1, b - 1), -RF_T * rf_qint(a))  # -t * (+[a]_q) * L1

    # delta_H^2 on x^{a-1} y^{b-1} dx^dy = +t d_{q,2}(L_1) = (t qd_u(L1)) du + (t qd_v(L1)) dv
    def dH2_du(a, b):
        return mp_scale(qdu_2d(L1(a - 1, b - 1)), RF_T)

    def dH2_dv(a, b):
        return mp_scale(qdv_2d(L1(a - 1, b - 1)), RF_T)

    # 1. Verify d_{q,2} H' + H' d_{q,1} = Theta_rat - Phi_all across degrees 0, 1, 2
    checks = 0
    # Deg 0: x^a y^b
    for a in range(max_d + 1):
        for b in range(max_d + 1 - a):
            theta0 = u_minus_v_pow_vb(a, b)
            phi0 = mul_vb(P_a_2d(a), b)
            rhs = {}
            if a >= 1:
                rhs = mp_add(rhs, mp_scale(mp_add(H1_dx(a, b), dH1_dx(a, b)), rf_qint(a)))
            if b >= 1:
                rhs = mp_add(rhs, mp_scale(dH1_dy(a, b), rf_qint(b)))
            assert not mp_add(mp_add(theta0, phi0, -1), rhs, -1), f"Part E deg0 fail ({a},{b})"
            checks += 1

    # Deg 1, dx-basis
    for a in range(1, max_d + 1):
        for b in range(max_d + 1 - a):
            h1p = mp_add(H1_dx(a, b), dH1_dx(a, b))
            assert not mp_eval_at_1(h1p), f"Part E t|H'^1(dx) fail ({a},{b})"
            c_a = RatFunc.from_int(a) / rf_qint(a)
            # du-component
            theta1_du = hu_2d(mp_scale(u_minus_v_pow_vb(a - 1, b), c_a))
            phi1_du = mul_vb(P_a_2d(a - 1), b)
            rhs_du = qdu_2d(h1p)
            if b >= 1:
                rhs_du = mp_add(rhs_du, mp_scale(dH2_du(a, b), -rf_qint(b)))
            assert not mp_add(mp_add(theta1_du, phi1_du, -1), rhs_du, -1), f"Part E dx du fail ({a},{b})"
            # dv-component
            theta1_dv = mp_scale(hv_2d(u_minus_v_pow_vb(a - 1, b)), -c_a)
            phi1_dv = mp_scale(Tv_2d(mul_vb(P_a_2d(a - 1), b)), -RF_ONE)
            rhs_dv = qdv_2d(h1p)
            if b >= 1:
                rhs_dv = mp_add(rhs_dv, mp_scale(mp_add(H2_dv(a, b), dH2_dv(a, b)), -rf_qint(b)))
            assert not mp_add(mp_add(theta1_dv, phi1_dv, -1), rhs_dv, -1), f"Part E dx dv fail ({a},{b})"
            checks += 1

    # Deg 1, dy-basis
    for a in range(max_d + 1):
        for b in range(1, max_d + 1 - a):
            h1p = dH1_dy(a, b)
            assert not mp_eval_at_1(h1p), f"Part E t|H'^1(dy) fail ({a},{b})"
            c_b = RatFunc.from_int(b) / rf_qint(b)
            # du-component (Theta - Phi has 0 du-component on dy)
            rhs_du = qdu_2d(h1p)
            if a >= 1:
                rhs_du = mp_add(rhs_du, mp_scale(dH2_du(a, b), rf_qint(a)))
            assert not rhs_du, f"Part E dy du fail ({a},{b})"
            # dv-component
            theta1_dv = hv_2d(mp_scale(u_minus_v_pow_vb(a, b - 1), c_b))
            phi1_dv = mul_vb(P_a_2d(a), b - 1)
            rhs_dv = qdv_2d(h1p)
            if a >= 1:
                rhs_dv = mp_add(rhs_dv, mp_scale(mp_add(H2_dv(a, b), dH2_dv(a, b)), rf_qint(a)))
            assert not mp_add(mp_add(theta1_dv, phi1_dv, -1), rhs_dv, -1), f"Part E dy dv fail ({a},{b})"
            checks += 1

    # Deg 2: x^{a-1} y^{b-1} dx^dy
    for a in range(1, max_d + 1):
        for b in range(1, max_d + 1 - a):
            h2p_du = dH2_du(a, b)
            h2p_dv = mp_add(H2_dv(a, b), dH2_dv(a, b))
            assert not mp_eval_at_1(h2p_du) and not mp_eval_at_1(h2p_dv), f"Part E t|H'^2 fail ({a},{b})"
            c_ab = (RatFunc.from_int(a) / rf_qint(a)) * (RatFunc.from_int(b) / rf_qint(b))
            theta2 = hu_2d(hv_2d(mp_scale(u_minus_v_pow_vb(a - 1, b - 1), c_ab)))
            phi2 = mul_vb(P_a_2d(a - 1), b - 1)
            # d_{q,2}(F du + G dv) = (qd_u(G) - qd_v(F)) du^dv
            rhs2 = mp_add(qdu_2d(h2p_dv), qdv_2d(h2p_du), -1)
            assert not mp_add(mp_add(theta2, phi2, -1), rhs2, -1), f"Part E deg2 fail ({a},{b})"
            checks += 1

    # 3. Verify non-triviality mod t^2: (delta_H / t)|_{q=1} != 0
    # On y dx (a=1, b=1): delta_H^1(y dx) / t = u - v != 0 at q = 1
    dh1_mod_t = mp_eval_at_1(mp_scale(dH1_dx(1, 1), RF_ONE / RF_T))
    assert dh1_mod_t == {(1, 0): Fraction(1), (0, 1): Fraction(-1)}, f"Unexpected dh1_mod_t: {dh1_mod_t}"
    # On dx^dy (a=1, b=1): delta_H^2(dx^dy) / t = 1*du - 1*dv != 0 at q = 1
    dh2_du_mod_t = mp_eval_at_1(mp_scale(dH2_du(1, 1), RF_ONE / RF_T))
    dh2_dv_mod_t = mp_eval_at_1(mp_scale(dH2_dv(1, 1), RF_ONE / RF_T))
    assert dh2_du_mod_t == {(0, 0): Fraction(1)} and dh2_dv_mod_t == {(0, 0): Fraction(-1)}

    print(f"[PASS] Part E: Genuine 1-cell ambiguity on A^2 ({checks} Q(q) checks; (H'-H)/t|_{{q=1}} = (u-v) on y dx and (du-dv) on dx^dy)")


def main():
    t0 = time.monotonic()
    part_a()
    part_b()
    part_c()
    part_d()
    part_e()
    dt = time.monotonic() - t0
    print(f"ALL 5/5 PARTS PASSED in {dt:.3f}s (exact symbolic Q(q) & Z[q], pure Python 3 stdlib)")


if __name__ == "__main__":
    main()
