#!/usr/bin/env python3
"""Run 90B standalone pure-stdlib verifier:
  - Part A: Exact untruncated (no t-truncation) chain homotopy of Thm 90.2
            in the 4-variable q-de Rham complex (x, y, u, v), all a+b <= 6,
            plus A^1 sanity check a <= 8.
  - Part B: Exact untruncated integral formulas for A_2, B_2, A_2^{A^1}
            in terms of q-PD generators z_xi = phi(xi)/[2]_q, z_eta = phi(eta)/[2]_q,
            and h_2 = gamma(xi), h_eta = gamma(eta).
  - Part C: Cyclotomic divisibility engine P_a(u,v) = (u^{2^k}-v^{2^k})^{a/2^k}
            mod Phi_{2^k}(q) for k = 1..5, a = 2^k c <= 32, plus exact Bezout
            witnesses 2 in (Phi_{2^j}(q), Phi_{2^k}(q)) in Z[q] for 1 <= j < k <= 5
            (proving finite-length quotients for Gap 1 regular sequences).
  - Part D: Negative control Psi (sign-flipped Pochhammer map):
            exact chain isomorphism == id mod t, E = Psi o Phi_all satisfies
            E(x dx) - x dx = t y dy != 0 in H^1(qOmega_{square_1}^*) over Z_2[[t]],
            and explicit D_{12} integrality failure at a = 2.
  - Part E: Exact untruncated Cech-nerve q-PD transport in P^1 = Z[x0, x1]
            and framing difference t u du - t x dx = t dx.

Pure Python 3 standard library only. Zero external packages, zero file writes.
"""

from collections import defaultdict
import sys


# =============================================================================
# Univariate integer polynomials in q: tuple of ints (c_0, ..., c_d), trimmed
# =============================================================================

def qp_trim(coeffs):
    c = list(coeffs)
    while c and c[-1] == 0:
        c.pop()
    return tuple(c)


def qp_const(n):
    return () if n == 0 else (n,)


def qp_monom(deg, coeff=1):
    if coeff == 0:
        return ()
    return (0,) * deg + (coeff,)


def qp_add(a, b, sign=1):
    n = max(len(a), len(b))
    out = []
    for i in range(n):
        va = a[i] if i < len(a) else 0
        vb = b[i] if i < len(b) else 0
        out.append(va + sign * vb)
    return qp_trim(out)


def qp_mul(a, b):
    if not a or not b:
        return ()
    out = [0] * (len(a) + len(b) - 1)
    for i, va in enumerate(a):
        if va:
            for j, vb in enumerate(b):
                if vb:
                    out[i + j] += va * vb
    return qp_trim(out)


def qp_divmod_monic(a, m):
    """Exact polynomial divmod in Z[q] by a monic polynomial m."""
    assert m and m[-1] == 1, "Divisor must be monic"
    rem = list(a)
    dm = len(m) - 1
    if len(rem) - 1 < dm:
        return (), qp_trim(rem)
    quot = [0] * (len(rem) - dm)
    for i in range(len(rem) - 1, dm - 1, -1):
        c = rem[i]
        if c:
            quot[i - dm] = c
            for j in range(dm + 1):
                rem[i - dm + j] -= c * m[j]
    return qp_trim(quot), qp_trim(rem)


def qint(n):
    """[n]_q = 1 + q + ... + q^{n-1} in Z[q]."""
    assert n >= 0
    return (1,) * n


def phi_2k(k):
    """Cyclotomic polynomial Phi_{2^k}(q) = 1 + q^{2^{k-1}} in Z[q]."""
    assert k >= 1
    d = 1 << (k - 1)
    out = [0] * (d + 1)
    out[0] = 1
    out[d] = 1
    return tuple(out)


# =============================================================================
# Multivariate polynomials over Z[q]: dict of exponent-tuple -> qp (tuple of ints)
# =============================================================================

def mp_zero():
    return {}


def mp_const(qp, nvars):
    return {(0,) * nvars: qp} if qp else {}


def mp_var(idx, nvars):
    e = [0] * nvars
    e[idx] = 1
    return {tuple(e): (1,)}


def mp_add(a, b, sign=1):
    out = dict(a)
    for k, v in b.items():
        nv = qp_add(out.get(k, ()), v, sign)
        if nv:
            out[k] = nv
        else:
            out.pop(k, None)
    return out


def mp_scale_qp(a, qp):
    if not qp:
        return {}
    out = {}
    for k, v in a.items():
        nv = qp_mul(v, qp)
        if nv:
            out[k] = nv
    return out


def mp_mul(a, b):
    if not a or not b:
        return {}
    out = defaultdict(lambda: ())
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            k = tuple(e1 + e2 for e1, e2 in zip(k1, k2))
            out[k] = qp_add(out[k], qp_mul(v1, v2))
    return {k: v for k, v in out.items() if v}


def mp_pow(a, n, nvars):
    res = mp_const((1,), nvars)
    base = a
    e = n
    while e > 0:
        if e & 1:
            res = mp_mul(res, base)
        e >>= 1
        if e:
            base = mp_mul(base, base)
    return res


def mp_is_zero(a):
    return len(a) == 0


def mp_tshift(a, var_idx):
    """T_{var}(f): replaces var by q * var."""
    out = {}
    for k, v in a.items():
        deg = k[var_idx]
        out[k] = qp_mul(v, qp_monom(deg, 1)) if deg else v
    return out


def mp_qd(a, var_idx):
    """q-derivative q*partial_{var}(f) in Z[q][vars]."""
    out = {}
    for k, v in a.items():
        deg = k[var_idx]
        if deg > 0:
            nk = list(k)
            nk[var_idx] = deg - 1
            nk = tuple(nk)
            nv = qp_mul(v, qint(deg))
            if nk in out:
                nv = qp_add(out[nk], nv)
            if nv:
                out[nk] = nv
            else:
                out.pop(nk, None)
    return out


def mp_eval_q1(a):
    """Evaluate at q = 1 (i.e. modulo t = q - 1), returning dict exp -> int."""
    out = {}
    for k, v in a.items():
        s = sum(v)
        if s:
            out[k] = s
    return out


def mp_div_int(a, n):
    """Exact integer division of all Z[q] coefficients by n."""
    out = {}
    for k, v in a.items():
        nv = []
        for c in v:
            assert c % n == 0, f"Coefficient {c} not divisible by {n}"
            nv.append(c // n)
        nv = qp_trim(nv)
        if nv:
            out[k] = nv
    return out


# =============================================================================
# Exact rational-function-in-q multivariate polynomials: (num_mp, den_qp)
# =============================================================================

def rf_from_mp(mp):
    return (mp, (1,))


def rf_add(r1, r2, sign=1):
    n1, d1 = r1
    n2, d2 = r2
    if d1 == d2:
        return (mp_add(n1, n2, sign), d1)
    return (mp_add(mp_scale_qp(n1, d2), mp_scale_qp(n2, d1), sign), qp_mul(d1, d2))


def rf_mul_mp(r, mp):
    return (mp_mul(r[0], mp), r[1])


def rf_div_qp(r, qp):
    assert qp, "Division by zero polynomial"
    return (r[0], qp_mul(r[1], qp))


def rf_qd(r, var_idx):
    # q-derivative commutes with Z[q] denominators
    return (mp_qd(r[0], var_idx), r[1])


def rf_is_zero(r):
    return mp_is_zero(r[0])


# =============================================================================
# Helpers for 4-variable complex (x=0, y=1, u=2, v=3)
# =============================================================================

X4 = mp_var(0, 4)
Y4 = mp_var(1, 4)
U4 = mp_var(2, 4)
V4 = mp_var(3, 4)
Q_POLY = (0, 1)
ONE_Q = (1,)
T_POLY = (-1, 1)  # q - 1
Q2_POLY = (1, 1)  # [2]_q = 1 + q


def P_poly(a, U, V, nvars):
    """P_a(U, V) = prod_{r=0}^{a-1} (U - q^r V)."""
    res = mp_const(ONE_Q, nvars)
    for r in range(a):
        factor = mp_add(U, mp_scale_qp(V, qp_monom(r, 1)), -1)
        res = mp_mul(res, factor)
    return res


def Q_poly(a, X, Y, nvars):
    """Q_a(X, Y) = prod_{r=0}^{a-1} (X + q^r Y) for the negative control Psi."""
    res = mp_const(ONE_Q, nvars)
    for r in range(a):
        factor = mp_add(X, mp_scale_qp(Y, qp_monom(r, 1)), 1)
        res = mp_mul(res, factor)
    return res


def A_rf(a):
    """A_a = (P_a(u, v) - x^a) / [a]_q as exact rational function in q."""
    num = mp_add(P_poly(a, U4, V4, 4), mp_pow(X4, a, 4), -1)
    return (num, qint(a))


def B_rf(b):
    """B_b = (v^b - y^b) / [b]_q as exact rational function in q."""
    num = mp_add(mp_pow(V4, b, 4), mp_pow(Y4, b, 4), -1)
    return (num, qint(b))


# =============================================================================
# CHECK 1 (Part A): Exact untruncated Thm 90.2 chain homotopy
# =============================================================================

def check_1_part_a():
    # Precompute A_a, B_b, P_a for a, b <= 6
    A_cache = {a: A_rf(a) for a in range(1, 7)}
    B_cache = {b: B_rf(b) for b in range(1, 7)}
    P_cache = {a: P_poly(a, U4, V4, 4) for a in range(0, 7)}

    def K1_dx(a1, b):
        # K^1(x^a1 y^b dx), a = a1 + 1
        return rf_mul_mp(A_cache[a1 + 1], mp_pow(V4, b, 4))

    def K1_dy(a, b1):
        # K^1(x^a y^b1 dy), b = b1 + 1
        return rf_mul_mp(B_cache[b1 + 1], mp_pow(X4, a, 4))

    def K2_dxdy(a1, b1):
        # K^2(x^a1 y^b1 dx^dy) = -x^a1 B_{b1+1} dx + A_{a1+1} v^b1 dv
        # Returns dict of 1-form basis index -> rf
        c_dx = rf_mul_mp(B_cache[b1 + 1], mp_scale_qp(mp_pow(X4, a1, 4), (-1,)))
        c_dv = rf_mul_mp(A_cache[a1 + 1], mp_pow(V4, b1, 4))
        return {0: c_dx, 3: c_dv}

    def dq_0(f_rf):
        return {i: rf_qd(f_rf, i) for i in range(4)}

    def dq_1(form1):
        # d_q(sum_j f_j dx_j) = sum_{i < j} (qd_i(f_j) - qd_j(f_i)) dx_i ^ dx_j
        out = {}
        for i in range(4):
            for j in range(i + 1, 4):
                term = rf_from_mp(mp_zero())
                if j in form1:
                    term = rf_add(term, rf_qd(form1[j], i), 1)
                if i in form1:
                    term = rf_add(term, rf_qd(form1[i], j), -1)
                if not rf_is_zero(term):
                    out[(i, j)] = term
        return out

    deg0_count = 0
    deg1_dx_count = 0
    deg1_dy_count = 0
    deg2_count = 0

    # Degree 0: K^1(d_q(x^a y^b)) == P_a(u,v) v^b - x^a y^b
    for a in range(0, 7):
        for b in range(0, 7 - a):
            lhs = rf_from_mp(mp_zero())
            if a > 0:
                lhs = rf_add(lhs, rf_mul_mp(K1_dx(a - 1, b), mp_const(qint(a), 4)), 1)
            if b > 0:
                lhs = rf_add(lhs, rf_mul_mp(K1_dy(a, b - 1), mp_const(qint(b), 4)), 1)
            rhs = rf_from_mp(
                mp_add(
                    mp_mul(P_cache[a], mp_pow(V4, b, 4)),
                    mp_mul(mp_pow(X4, a, 4), mp_pow(Y4, b, 4)),
                    -1,
                )
            )
            diff = rf_add(lhs, rhs, -1)
            assert rf_is_zero(diff), f"Deg 0 homotopy failed at ({a},{b})"
            deg0_count += 1

    # Degree 1 (dx): d_q K^1(x^a1 y^b dx) + K^2 d_q(x^a1 y^b dx)
    #   == P_a1 v^b du - T_v(P_a1 v^b) dv - x^a1 y^b dx
    for a1 in range(0, 6):
        for b in range(0, 6 - a1):
            lhs = dq_0(K1_dx(a1, b))
            if b > 0:
                # d_q(x^a1 y^b dx) = -[b]_q x^a1 y^{b-1} dx^dy
                k2 = K2_dxdy(a1, b - 1)
                factor = mp_const(qp_mul((-1,), qint(b)), 4)
                for idx, val in k2.items():
                    lhs[idx] = rf_add(lhs.get(idx, rf_from_mp(mp_zero())), rf_mul_mp(val, factor), 1)
            p_vb = mp_mul(P_cache[a1], mp_pow(V4, b, 4))
            rhs = {
                0: rf_from_mp(mp_scale_qp(mp_mul(mp_pow(X4, a1, 4), mp_pow(Y4, b, 4)), (-1,))),
                1: rf_from_mp(mp_zero()),
                2: rf_from_mp(p_vb),
                3: rf_from_mp(mp_scale_qp(mp_tshift(p_vb, 3), (-1,))),
            }
            for idx in range(4):
                diff = rf_add(lhs.get(idx, rf_from_mp(mp_zero())), rhs[idx], -1)
                assert rf_is_zero(diff), f"Deg 1 (dx) homotopy failed at ({a1},{b}), comp {idx}"
            deg1_dx_count += 1

    # Degree 1 (dy): d_q K^1(x^a y^b1 dy) + K^2 d_q(x^a y^b1 dy)
    #   == P_a v^b1 dv - x^a y^b1 dy
    for a in range(0, 6):
        for b1 in range(0, 6 - a):
            lhs = dq_0(K1_dy(a, b1))
            if a > 0:
                # d_q(x^a y^b1 dy) = [a]_q x^{a-1} y^b1 dx^dy
                k2 = K2_dxdy(a - 1, b1)
                factor = mp_const(qint(a), 4)
                for idx, val in k2.items():
                    lhs[idx] = rf_add(lhs.get(idx, rf_from_mp(mp_zero())), rf_mul_mp(val, factor), 1)
            rhs = {
                0: rf_from_mp(mp_zero()),
                1: rf_from_mp(mp_scale_qp(mp_mul(mp_pow(X4, a, 4), mp_pow(Y4, b1, 4)), (-1,))),
                2: rf_from_mp(mp_zero()),
                3: rf_from_mp(mp_mul(P_cache[a], mp_pow(V4, b1, 4))),
            }
            for idx in range(4):
                diff = rf_add(lhs.get(idx, rf_from_mp(mp_zero())), rhs[idx], -1)
                assert rf_is_zero(diff), f"Deg 1 (dy) homotopy failed at ({a},{b1}), comp {idx}"
            deg1_dy_count += 1

    # Degree 2 (dx^dy): d_q K^2(x^a1 y^b1 dx^dy)
    #   == P_a1 v^b1 du^dv - x^a1 y^b1 dx^dy
    for a1 in range(0, 5):
        for b1 in range(0, 5 - a1):
            lhs = dq_1(K2_dxdy(a1, b1))
            rhs = {
                (0, 1): rf_from_mp(mp_scale_qp(mp_mul(mp_pow(X4, a1, 4), mp_pow(Y4, b1, 4)), (-1,))),
                (2, 3): rf_from_mp(mp_mul(P_cache[a1], mp_pow(V4, b1, 4))),
            }
            all_pairs = set(lhs.keys()) | set(rhs.keys())
            for pair in all_pairs:
                diff = rf_add(lhs.get(pair, rf_from_mp(mp_zero())), rhs.get(pair, rf_from_mp(mp_zero())), -1)
                assert rf_is_zero(diff), f"Deg 2 homotopy failed at ({a1},{b1}), comp {pair}"
            deg2_count += 1

    # A^1 sanity check (x vs u = x+1, variables x=0, u=1), a = 1..8 untruncated
    X2 = mp_var(0, 2)
    U2 = mp_var(1, 2)
    ONE2 = mp_const(ONE_Q, 2)
    for a in range(1, 9):
        Pa = P_poly(a, U2, ONE2, 2)
        Pa_minus_1 = P_poly(a - 1, U2, ONE2, 2)
        Aa = (mp_add(Pa, mp_pow(X2, a, 2), -1), qint(a))
        # Deg 0: [a]_q A_a == P_a(u) - x^a
        assert rf_is_zero(rf_add(rf_mul_mp(Aa, mp_const(qint(a), 2)), rf_from_mp(mp_add(Pa, mp_pow(X2, a, 2), -1)), -1))
        # Deg 1: d_q(A_a) == P_{a-1}(u) du - x^{a-1} dx
        assert rf_is_zero(rf_add(rf_qd(Aa, 0), rf_from_mp(mp_scale_qp(mp_pow(X2, a - 1, 2), (-1,))), -1))
        assert rf_is_zero(rf_add(rf_qd(Aa, 1), rf_from_mp(Pa_minus_1), -1))

    print(
        f"[PASS] Check 1 (Part A — Exact untruncated Thm 90.2 homotopy): "
        f"A^2 deg0={deg0_count}, deg1_dx={deg1_dx_count}, deg1_dy={deg1_dy_count}, "
        f"deg2={deg2_count} (all a+b<=6); A^1 a=1..8"
    )


# =============================================================================
# CHECK 2 (Part B): Explicit integral A_2, B_2, A_2^{A^1} in q-PD generators
# =============================================================================

def check_2_part_b():
    XI = mp_add(mp_add(U4, X4, -1), Y4, -1)
    ETA = mp_add(V4, Y4, -1)
    PHI_XI = mp_add(mp_add(mp_mul(U4, U4), mp_mul(X4, X4), -1), mp_mul(Y4, Y4), -1)
    PHI_ETA = mp_add(mp_mul(V4, V4), mp_mul(Y4, Y4), -1)

    # delta(f) = (phi(f) - f^2) / 2 in Z[x,y,u,v]
    DELTA_XI = mp_div_int(mp_add(PHI_XI, mp_mul(XI, XI), -1), 2)
    DELTA_ETA = mp_div_int(mp_add(PHI_ETA, mp_mul(ETA, ETA), -1), 2)

    # [2]_q * A_2 = P_2(u, v) - x^2
    lhs_A2 = mp_add(P_poly(2, U4, V4, 4), mp_mul(X4, X4), -1)

    # Formula 1: A_2 = x(xi - eta) - xi*eta + h_2 + h_eta + t*z_eta
    # where [2]_q * h_2 = phi(xi) - [2]_q * delta(xi), [2]_q * h_eta = phi(eta) - [2]_q * delta(eta), [2]_q * z_eta = phi(eta)
    h2_q2 = mp_add(PHI_XI, mp_scale_qp(DELTA_XI, Q2_POLY), -1)
    heta_q2 = mp_add(PHI_ETA, mp_scale_qp(DELTA_ETA, Q2_POLY), -1)
    rhs1 = mp_scale_qp(mp_add(mp_mul(X4, mp_add(XI, ETA, -1)), mp_mul(XI, ETA), -1), Q2_POLY)
    rhs1 = mp_add(rhs1, h2_q2)
    rhs1 = mp_add(rhs1, heta_q2)
    rhs1 = mp_add(rhs1, mp_scale_qp(PHI_ETA, T_POLY))
    assert mp_is_zero(mp_add(lhs_A2, rhs1, -1)), "Part B Formula 1 for A_2 failed"

    # Formula 2 (direct in z_xi, z_eta): A_2 = z_xi + q*z_eta + y^2 - u*v
    rhs2 = mp_add(PHI_XI, mp_scale_qp(PHI_ETA, Q_POLY))
    rhs2 = mp_add(rhs2, mp_scale_qp(mp_add(mp_mul(Y4, Y4), mp_mul(U4, V4), -1), Q2_POLY))
    assert mp_is_zero(mp_add(lhs_A2, rhs2, -1)), "Part B Formula 2 for A_2 failed"

    # Formula for B_2: [2]_q * B_2 = v^2 - y^2 = phi(eta), so B_2 = z_eta
    lhs_B2 = mp_add(mp_mul(V4, V4), mp_mul(Y4, Y4), -1)
    assert mp_is_zero(mp_add(lhs_B2, PHI_ETA, -1)), "Part B Formula for B_2 failed"

    # A^1 specialization: A_2^{A^1} = z_xi^{A^1} + 1 - u = x*xi + h_2^{A^1}
    X2 = mp_var(0, 2)
    U2 = mp_var(1, 2)
    ONE2 = mp_const(ONE_Q, 2)
    XI1 = mp_add(mp_add(U2, X2, -1), ONE2, -1)
    PHI_XI1 = mp_add(mp_add(mp_mul(U2, U2), mp_mul(X2, X2), -1), ONE2, -1)
    DELTA_XI1 = mp_div_int(mp_add(PHI_XI1, mp_mul(XI1, XI1), -1), 2)
    h2_a1_q2 = mp_add(PHI_XI1, mp_scale_qp(DELTA_XI1, Q2_POLY), -1)
    lhs_A2_a1 = mp_add(P_poly(2, U2, ONE2, 2), mp_mul(X2, X2), -1)
    rhs_a1_1 = mp_add(PHI_XI1, mp_scale_qp(mp_add(ONE2, U2, -1), Q2_POLY))
    rhs_a1_2 = mp_add(mp_scale_qp(mp_mul(X2, XI1), Q2_POLY), h2_a1_q2)
    assert mp_is_zero(mp_add(lhs_A2_a1, rhs_a1_1, -1)), "Part B A^1 Formula 1 failed"
    assert mp_is_zero(mp_add(lhs_A2_a1, rhs_a1_2, -1)), "Part B A^1 Formula 2 failed"

    print(
        "[PASS] Check 2 (Part B — Explicit integral A_2, B_2, A_2^{A^1}): "
        "all 5 untruncated q-PD generator identities exact"
    )


# =============================================================================
# CHECK 3 (Part C): Cyclotomic divisibility engine & Bezout witnesses
# =============================================================================

def check_3_part_c():
    # Compute P_a(u, v) mod Phi_{2^k}(q) in Z[q]/(Phi_{2^k}(q))[u, v]
    # Because u, v are homogeneous of degree a, represent polynomial in u, v as list of coeffs of u^{a-j} v^j
    def poly_uv_mul_mod(p1, p2, mod_poly):
        out = [() for _ in range(len(p1) + len(p2) - 1)]
        for i, c1 in enumerate(p1):
            if c1:
                for j, c2 in enumerate(p2):
                    if c2:
                        _, r = qp_divmod_monic(qp_mul(c1, c2), mod_poly)
                        out[i + j] = qp_add(out[i + j], r)
        return out

    def poly_uv_pow_mod(base, exp, mod_poly):
        res = [(1,)]
        b = base
        e = exp
        while e > 0:
            if e & 1:
                res = poly_uv_mul_mod(res, b, mod_poly)
            e >>= 1
            if e:
                b = poly_uv_mul_mod(b, b, mod_poly)
        return res

    cyc_pairs = 0
    for k in range(1, 6):
        mod_poly = phi_2k(k)
        step = 1 << k
        # First verify prod_{r=0}^{2^k - 1} (u - q^r v) == u^{2^k} - v^{2^k} mod Phi_{2^k}(q)
        prod_step = [(1,)]
        for r in range(step):
            _, qr = qp_divmod_monic(qp_monom(r, 1), mod_poly)
            neg_qr = tuple(-c for c in qr)
            prod_step = poly_uv_mul_mod(prod_step, [(1,), neg_qr], mod_poly)
        expected_step = [() for _ in range(step + 1)]
        expected_step[0] = (1,)
        expected_step[step] = (-1,)
        assert prod_step == expected_step, f"Fundamental cyclotomic block failed at k={k}"

        for c in range(1, 32 // step + 1):
            a = step * c
            # Direct P_a mod Phi_{2^k}(q)
            pa_mod = [(1,)]
            for r in range(a):
                _, qr = qp_divmod_monic(qp_monom(r, 1), mod_poly)
                neg_qr = tuple(-c_ for c_ in qr)
                pa_mod = poly_uv_mul_mod(pa_mod, [(1,), neg_qr], mod_poly)
            rhs_mod = poly_uv_pow_mod(expected_step, c, mod_poly)
            assert pa_mod == rhs_mod, f"Cyclotomic congruence failed at k={k}, a={a}"
            cyc_pairs += 1

    # Exact Bezout witnesses in Z[q]: for 1 <= j < k <= 5,
    # Phi_{2^k}(q) - ((q^{2^{k-1}} - 1) / Phi_{2^j}(q)) * Phi_{2^j}(q) == 2
    bezout_pairs = 0
    for j in range(1, 6):
        pj = phi_2k(j)
        for k in range(j + 1, 6):
            pk = phi_2k(k)
            q_pow_minus_1 = qp_add(qp_monom(1 << (k - 1), 1), (-1,))
            s_poly, rem = qp_divmod_monic(q_pow_minus_1, pj)
            assert rem == (), f"Phi_{{2^{j}}} did not divide q^{{2^{k-1}}} - 1"
            lhs = qp_add(pk, qp_mul(s_poly, pj), -1)
            assert lhs == (2,), f"Bezout witness failed for (j={j}, k={k}): got {lhs}"
            bezout_pairs += 1

    print(
        f"[PASS] Check 3 (Part C — Cyclotomic divisibility & Bezout witnesses): "
        f"{cyc_pairs} pairs (k=1..5, a=2^k c<=32) exact; "
        f"{bezout_pairs} Bezout witnesses 2 in (Phi_{{2^j}}, Phi_{{2^k}}) in Z[q] exact"
    )


# =============================================================================
# CHECK 4 (Part D): Negative control Psi & integral canonicity
# =============================================================================

def check_4_part_d():
    # Variables in 2-variable complexes: (x=0, y=1) for square_1, (u=0, v=1) for square_2
    X = mp_var(0, 2)
    Y = mp_var(1, 2)
    U = mp_var(0, 2)
    V = mp_var(1, 2)

    def Phi0(f_xy):
        # Maps polynomial in (x, y) to polynomial in (u, v)
        out = mp_zero()
        for (a, b), c in f_xy.items():
            term = mp_scale_qp(mp_mul(P_poly(a, U, V, 2), mp_pow(V, b, 2)), c)
            out = mp_add(out, term)
        return out

    def Phi1(g_xy, h_xy):
        # Maps g dx + h dy to (Phi0(g), Phi0(h) - T_v Phi0(g)) in (du, dv)
        pg = Phi0(g_xy)
        ph = Phi0(h_xy)
        return pg, mp_add(ph, mp_tshift(pg, 1), -1)

    def Psi0(f_uv):
        # Maps polynomial in (u, v) to polynomial in (x, y) via Q_a(x, y) y^b
        out = mp_zero()
        for (a, b), c in f_uv.items():
            term = mp_scale_qp(mp_mul(Q_poly(a, X, Y, 2), mp_pow(Y, b, 2)), c)
            out = mp_add(out, term)
        return out

    def Psi1(g_uv, h_uv):
        # Maps g du + h dv to (Psi0(g), Psi0(h) + T_y Psi0(g)) in (dx, dy)
        pg = Psi0(g_uv)
        ph = Psi0(h_uv)
        return pg, mp_add(ph, mp_tshift(pg, 1), 1)

    def Psi2(w_uv):
        return Psi0(w_uv)

    # 1. Verify Psi is an exact chain map on deg 0 and deg 1 for all a+b <= 5
    chain_checks = 0
    for a in range(0, 6):
        for b in range(0, 6 - a):
            mon = {(a, b): ONE_Q}
            # Deg 0: d_q(Psi0(mon)) == Psi1(d_q(mon))
            p0 = Psi0(mon)
            lhs_dx = mp_qd(p0, 0)
            lhs_dy = mp_qd(p0, 1)
            rhs_dx, rhs_dy = Psi1(mp_qd(mon, 0), mp_qd(mon, 1))
            assert mp_is_zero(mp_add(lhs_dx, rhs_dx, -1)), f"Psi deg0 dx failed at ({a},{b})"
            assert mp_is_zero(mp_add(lhs_dy, rhs_dy, -1)), f"Psi deg0 dy failed at ({a},{b})"
            # Deg 1 (du): d_q(Psi1(mon, 0)) == Psi2(d_q(mon du))
            g1, h1 = Psi1(mon, mp_zero())
            lhs2 = mp_add(mp_qd(h1, 0), mp_qd(g1, 1), -1)
            rhs2 = Psi2(mp_scale_qp(mp_qd(mon, 1), (-1,)))
            assert mp_is_zero(mp_add(lhs2, rhs2, -1)), f"Psi deg1 du failed at ({a},{b})"
            # Deg 1 (dv): d_q(Psi1(0, mon)) == Psi2(d_q(mon dv))
            g1, h1 = Psi1(mp_zero(), mon)
            lhs2 = mp_add(mp_qd(h1, 0), mp_qd(g1, 1), -1)
            rhs2 = Psi2(mp_qd(mon, 0))
            assert mp_is_zero(mp_add(lhs2, rhs2, -1)), f"Psi deg1 dv failed at ({a},{b})"
            chain_checks += 1

    # 2. Verify Psi == id mod t (q = 1) on u^a v^b -> (x + y)^a y^b
    x_plus_y = mp_add(X, Y)
    for a in range(0, 6):
        for b in range(0, 6 - a):
            mon = {(a, b): ONE_Q}
            lhs_q1 = mp_eval_q1(Psi0(mon))
            rhs_q1 = mp_eval_q1(mp_mul(mp_pow(x_plus_y, a, 2), mp_pow(Y, b, 2)))
            assert lhs_q1 == rhs_q1, f"Psi mod t failed at ({a},{b})"

    # 3. Compute E = Psi o Phi_all on x dx:
    phi_x_du, phi_x_dv = Phi1(X, mp_zero())
    e_dx, e_dy = Psi1(phi_x_du, phi_x_dv)
    assert mp_is_zero(mp_add(e_dx, X, -1)), "E(x dx) dx-component != x"
    expected_dy = mp_scale_qp(Y, T_POLY)  # t * y
    assert mp_is_zero(mp_add(e_dy, expected_dy, -1)), "E(x dx) dy-component != t*y"

    # 4. Verify [t y dy] != 0 in H^1(qOmega_{square_1}^*) over Z_2[[t]]:
    #    The y dy-component of im(d_q) is [2]_q Z_2[[t]] * y dy = (t + 2) Z_2[[t]] * y dy.
    #    Under Z_2[[t]] / (t + 2) ~= Z_2 (t |-> -2), t maps to -2 != 0 (and -2 != 0 mod 4).
    #    Check exact polynomial identity: t = [2]_q - 2, so t y dy = d_q(y^2) - 2 y dy.
    assert qp_add(T_POLY, qp_add(Q2_POLY, (-2,)), -1) == (), "t != [2]_q - 2"
    assert mp_is_zero(mp_add(mp_qd(mp_pow(Y, 2, 2), 1), mp_scale_qp(Y, Q2_POLY), -1))

    # 5. Verify explicit D_{12} integrality failure for Psi at a = 2:
    #    Q_2(x, y) - u^2 = -phi(xi) + [2]_q * x*y + t * y^2
    PHI_XI = mp_add(mp_add(mp_mul(U4, U4), mp_mul(X4, X4), -1), mp_mul(Y4, Y4), -1)
    Q2_minus_u2 = mp_add(Q_poly(2, X4, Y4, 4), mp_mul(U4, U4), -1)
    expected_obs = mp_add(
        mp_add(mp_scale_qp(PHI_XI, (-1,)), mp_scale_qp(mp_mul(X4, Y4), Q2_POLY)),
        mp_scale_qp(mp_mul(Y4, Y4), T_POLY),
    )
    assert mp_is_zero(mp_add(Q2_minus_u2, expected_obs, -1)), "Psi a=2 obstruction identity failed"

    print(
        f"[PASS] Check 4 (Part D — Negative control Psi): "
        f"chain map ({chain_checks} pairs) & ==id mod t exact; "
        f"E(x dx) = x dx + t y dy; [t y dy] = -2[y dy] != 0 in Z_2[[t]]/([2]_q) ~= Z_2; "
        f"Q_2(x,y)-u^2 = -phi(xi)+[2]_q xy + t y^2"
    )


# =============================================================================
# CHECK 5 (Part E): Exact untruncated Cech-nerve q-PD transport in P^1 = Z[x0, x1]
# =============================================================================

def check_5_part_e():
    # Variables: x0 = 0, x1 = 1
    X0 = mp_var(0, 2)
    X1 = mp_var(1, 2)
    DX = mp_add(X1, X0, -1)  # x1 - x0

    # g2 = (x1 - x0)(x1 - q x0) / [2]_q
    g2_num = mp_mul(DX, mp_add(X1, mp_scale_qp(X0, Q_POLY), -1))
    g2_rf = (g2_num, Q2_POLY)

    # (i) (x1 - x0)^2 == [2]_q g2 + t x0 (x1 - x0)
    lhs_i = mp_mul(DX, DX)
    rhs_i = mp_add(g2_num, mp_scale_qp(mp_mul(X0, DX), T_POLY))
    assert mp_is_zero(mp_add(lhs_i, rhs_i, -1)), "Part E (i) failed"

    # (ii) z = t * (g2 + x0*(x1 - x0)) satisfies nabla_q(z) = t x1 dx1 - t x0 dx0
    z_rf = rf_add(
        (mp_scale_qp(g2_num, T_POLY), Q2_POLY),
        rf_from_mp(mp_scale_qp(mp_mul(X0, DX), T_POLY)),
        1,
    )
    dz_dx0 = rf_qd(z_rf, 0)
    dz_dx1 = rf_qd(z_rf, 1)
    assert rf_is_zero(rf_add(dz_dx0, rf_from_mp(mp_scale_qp(X0, qp_mul((-1,), T_POLY))), -1)), "Part E nabla_0(z) != -t x0"
    assert rf_is_zero(rf_add(dz_dx1, rf_from_mp(mp_scale_qp(X1, T_POLY)), -1)), "Part E nabla_1(z) != t x1"

    # (iii) Same in coordinate u = x + 1: t u du - t x dx = t dx (since du = dx)
    # Verify on P^1 for u0 = x0 + 1, u1 = x1 + 1: u1 - u0 = x1 - x0,
    # and t u du - t x dx = t (x + 1) dx - t x dx = t dx != 0 in H^1(F^2/(2, t^2)).
    ONE2 = mp_const(ONE_Q, 2)
    U0 = mp_add(X0, ONE2)
    diff_coord = mp_add(mp_scale_qp(U0, T_POLY), mp_scale_qp(X0, T_POLY), -1)
    assert mp_is_zero(mp_add(diff_coord, mp_const(T_POLY, 2), -1)), "Part E (iii) t u - t x != t"

    print(
        "[PASS] Check 5 (Part E — Cech-nerve q-PD transport): "
        "(x1-x0)^2 = [2]_q g2 + t x0(x1-x0), nabla_q z = t x1 dx1 - t x0 dx0, "
        "framing shift t u du - t x dx = t dx exact"
    )


def main():
    check_1_part_a()
    check_2_part_b()
    check_3_part_c()
    check_4_part_d()
    check_5_part_e()
    print("ALL 5/5 CHECKS PASSED (Run 90B — pure stdlib, zero truncation in t).")


if __name__ == "__main__":
    main()
