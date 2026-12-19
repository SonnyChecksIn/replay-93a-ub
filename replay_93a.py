#!/usr/bin/env python3
"""Independent zero-float stdlib verifier for Tao Row 93a upper bound."""

import ast
from fractions import Fraction
import hashlib
import json
import sys
import time

AUTHOR = "Sonny (GoCheckYourself.org)"

# Fixed-point scales: P=140 primary bits, G=172 guard bits for trig/exp tables, PI_BITS=204.
P = 140
ONE = 1 << P
G_EXTRA = 32
G = P + G_EXTRA
ONE_G = 1 << G
PI_BITS = 204
ONE_PI = 1 << PI_BITS

# Polynomial degree for Taylor jets on [r, Y].
JET_DEG = 12

# Gaussian truncation threshold: exp(-52) < 2.61e-23.
EXP_CUTOFF = 52

# Exact rational step grid denominator: 40000 * 2^48.
X_DEN = 40000 << 48


def reject_float(val_str):
    raise ValueError("Floating-point literal forbidden in certificate: " + val_str)


def self_audit_ast(script_path):
    """Verify zero float literals, zero true divisions, zero asserts, and safe imports."""
    with open(script_path, "r", encoding="utf-8") as fh:
        source = fh.read()
    tree = ast.parse(source, filename=script_path)
    allowed_imports = {"ast", "fractions", "hashlib", "json", "sys", "time"}
    forbidden_names = {"float", "complex", "math", "cmath", "decimal", "numpy", "scipy", "mpmath", "flint"}
    assert_count = 0
    float_count = 0
    div_count = 0
    bad_imports = []
    bad_calls = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            assert_count += 1
        elif isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            float_count += 1
        elif isinstance(node, ast.Div):
            div_count += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] not in allowed_imports:
                    bad_imports.append(alias.name)
        elif isinstance(node, ast.ImportFrom):
            mod = (node.module or "").split(".")[0]
            if mod not in allowed_imports:
                bad_imports.append(mod)
        elif isinstance(node, ast.Name) and node.id in forbidden_names:
            bad_calls.append(node.id)
        elif isinstance(node, ast.Attribute) and node.attr in {"monotonic", "time", "perf_counter", "process_time"}:
            bad_calls.append(node.attr)

    if assert_count or float_count or div_count or bad_imports or bad_calls:
        raise RuntimeError(
            "AST audit failed: asserts=%d floats=%d divs=%d bad_imports=%s bad_names=%s"
            % (assert_count, float_count, div_count, bad_imports, bad_calls)
        )
    return hashlib.sha256(source.encode("utf-8")).hexdigest()


def int_sqrt_floor(n):
    """Exact floor(sqrt(n)) for integer n >= 0."""
    if n < 0:
        raise ValueError("Negative argument to int_sqrt_floor")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            break
        x = y
    if not (x * x <= n < (x + 1) * (x + 1)):
        raise RuntimeError("int_sqrt_floor verification failed")
    return x


def inv_sqrt_rat_iv(p_num, p_den, scale_bits):
    """Return (lo, hi) enclosing 2^scale_bits / sqrt(p_num / p_den) = 2^scale_bits * sqrt(p_den / p_num)."""
    target_num = p_den << (2 * scale_bits)
    q_floor = target_num // p_num
    lo = int_sqrt_floor(q_floor)
    while (lo + 1) * (lo + 1) * p_num <= target_num:
        lo += 1
    while lo * lo * p_num > target_num:
        lo -= 1
    hi = lo if lo * lo * p_num == target_num else lo + 1
    if not (lo * lo * p_num <= target_num <= hi * hi * p_num):
        raise RuntimeError("inv_sqrt_rat_iv verification failed")
    return (lo, hi)


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_abs_ub(a):
    lo, hi = a
    m1 = -lo
    return m1 if m1 > hi else hi


def iv_mul(a, b, shift=P):
    a0, a1 = a
    b0, b1 = b
    p0 = a0 * b0
    p1 = a0 * b1
    p2 = a1 * b0
    p3 = a1 * b1
    pmin = p0 if p0 < p1 else p1
    if p2 < pmin:
        pmin = p2
    if p3 < pmin:
        pmin = p3
    pmax = p0 if p0 > p1 else p1
    if p2 > pmax:
        pmax = p2
    if p3 > pmax:
        pmax = p3
    return (pmin >> shift, -((-pmax) >> shift))


def iv_scale_rat(a, num, den, shift_extra=0):
    """Multiply interval a by num / (den * 2^shift_extra), den > 0."""
    if num == 0:
        return (0, 0)
    a0, a1 = a
    if shift_extra:
        d = den << shift_extra
    else:
        d = den
    if num > 0:
        return ((a0 * num) // d, -((-a1 * num) // d))
    n = -num
    return ((-a1 * n) // d, -((a0 * n) // d))


def rat_to_iv(num, den, bits=P):
    return ((num << bits) // den, -(((-num) << bits) // den))


def ub_mul(u, v, shift=P):
    return -((-(u * v)) >> shift)


def compute_pi_iv(bits):
    """Rigorous Machin enclosure of pi * 2^bits."""
    guard = 40
    w_bits = bits + guard
    W = 1 << w_bits

    def atan_inv_q(q, terms):
        lo = 0
        hi = 0
        q_pow = q
        q2 = q * q
        for m in range(terms):
            d = (2 * m + 1) * q_pow
            t_lo = W // d
            t_hi = (W + d - 1) // d
            if (m & 1) == 0:
                lo += t_lo
                hi += t_hi
            else:
                lo -= t_hi
                hi -= t_lo
            q_pow *= q2
        # Alternating tail bound at m = terms
        d_tail = (2 * terms + 1) * q_pow
        rem_hi = (W + d_tail - 1) // d_tail
        if (terms & 1) == 0:
            hi += rem_hi
        else:
            lo -= rem_hi
        return (lo, hi)

    a5 = atan_inv_q(5, 80)
    a239 = atan_inv_q(239, 30)
    lo = 16 * a5[0] - 4 * a239[1]
    hi = 16 * a5[1] - 4 * a239[0]
    return (lo >> guard, -((-hi) >> guard))


def compute_ln2_iv(bits):
    """Rigorous enclosure of ln(2) * 2^bits via 2 * sum 1 / ((2m+1) 3^(2m+1))."""
    guard = 40
    w_bits = bits + guard
    W = 2 << w_bits
    lo = 0
    hi = 0
    p3 = 3
    terms = 90
    for m in range(terms):
        d = (2 * m + 1) * p3
        lo += W // d
        hi += (W + d - 1) // d
        p3 *= 9
    # Tail <= (9/8) * 2 / ((2*terms+1)*p3) = 9 / (4*(2*terms+1)*p3)
    d_tail = 4 * (2 * terms + 1) * p3
    tail_num = 9 << w_bits
    hi += (tail_num + d_tail - 1) // d_tail
    return (lo >> guard, -((-hi) >> guard))


class MathEngine:
    """Zero-float fixed-point interval math tables and evaluators."""

    def __init__(self):
        self.pi_high = compute_pi_iv(PI_BITS)
        self.pi_p = (self.pi_high[0] >> (PI_BITS - P), -((-self.pi_high[1]) >> (PI_BITS - P)))
        self.two_pi_p = (self.pi_p[0] << 1, self.pi_p[1] << 1)
        self.pi_half_high = (self.pi_high[0] >> 1, -((-self.pi_high[1]) >> 1))

        self.ln2_g = compute_ln2_iv(G)
        # Step size ln2 / 256 at G bits
        self.ln2_sub_lo = self.ln2_g[0] >> 8
        self.ln2_sub_hi = -((-self.ln2_g[1]) >> 8)

        # Precompute exp(-j * ln2 / 256) at G bits for j = 0..255
        self.exp_tbl_lo = [0] * 256
        self.exp_tbl_hi = [0] * 256
        self.exp_tbl_lo[0] = ONE_G
        self.exp_tbl_hi[0] = ONE_G
        for j in range(1, 256):
            t_lo = j * self.ln2_sub_lo
            t_hi = j * self.ln2_sub_hi
            self.exp_tbl_lo[j] = self._exp_neg_small_lo(t_hi, G, 20)
            self.exp_tbl_hi[j] = self._exp_neg_small_hi(t_lo, G, 20)

    def _exp_neg_small_lo(self, r_hi, bits, odd_deg):
        """Lower bound on exp(-r) for 0 <= r <= r_hi < 0.72, scaled by 2^bits."""
        one = 1 << bits
        # Alternating sum 1 - r + r^2/2! - ... - r^odd_deg / odd_deg! (odd_deg is odd)
        # Using term_hi for subtracted odd terms, term_lo for added even terms.
        s = one
        term_lo = one
        term_hi = one
        for m in range(1, odd_deg + 1):
            d = m << bits
            term_lo = (term_lo * r_hi) // d
            term_hi = (term_hi * r_hi + d - 1) // d
            if (m & 1) == 1:
                s -= term_hi
            else:
                s += term_lo
        return 0 if s < 0 else s

    def _exp_neg_small_hi(self, r_lo, bits, even_deg):
        """Upper bound on exp(-r) for r >= r_lo >= 0, r_lo < 0.72, scaled by 2^bits."""
        one = 1 << bits
        s = one
        term_lo = one
        term_hi = one
        for m in range(1, even_deg + 1):
            d = m << bits
            term_lo = (term_lo * r_lo) // d
            term_hi = (term_hi * r_lo + d - 1) // d
            if (m & 1) == 1:
                s -= term_lo
            else:
                s += term_hi
        return s

    def exp_neg_point_lo(self, t_hi):
        """Lower bound on exp(-t_hi / 2^P), scaled by 2^P."""
        if t_hi >= (105 << P):
            return 0
        if t_hi <= 0:
            return ONE
        tg = t_hi << G_EXTRA
        k = tg // self.ln2_sub_hi
        r_hi = tg - k * self.ln2_sub_lo
        q = k >> 8
        j = k & 255
        if q >= P:
            return 0
        # r_hi <= ~0.003, odd_deg=15 gives error < 2^-175
        y_lo = self._exp_neg_small_lo(r_hi, G, 15)
        return (self.exp_tbl_lo[j] * y_lo) >> (G + G_EXTRA + q)

    def exp_neg_point_hi(self, t_lo):
        """Upper bound on exp(-t_lo / 2^P), scaled by 2^P."""
        if t_lo <= 0:
            return ONE
        if t_lo >= (105 << P):
            return 1
        tg = t_lo << G_EXTRA
        k = tg // self.ln2_sub_hi
        r_lo = tg - k * self.ln2_sub_hi
        q = k >> 8
        j = k & 255
        if q >= P:
            return 1
        y_hi = self._exp_neg_small_hi(r_lo, G, 16)
        prod = self.exp_tbl_hi[j] * y_hi
        sh = G + G_EXTRA + q
        return -((-prod) >> sh)

    def exp_neg_iv(self, t_iv):
        """Interval enclosure of exp(-t) for t in t_iv >= 0."""
        lo = self.exp_neg_point_lo(t_iv[1])
        hi = self.exp_neg_point_hi(t_iv[0])
        if lo > hi:
            lo = hi
        return (lo, hi)

    def sin_cos_high(self, theta_lo_pi, theta_hi_pi):
        """Given theta in [theta_lo_pi, theta_hi_pi] at PI_BITS, return (cos_iv, sin_iv) at G bits."""
        q = theta_lo_pi // self.pi_half_high[1]
        r_lo = theta_lo_pi - q * self.pi_half_high[1]
        r_hi = theta_hi_pi - q * self.pi_half_high[0]
        # Shift down to G + 16 guard bits for Taylor series on [0, ~1.6]
        t_bits = G + 16
        sh = PI_BITS - t_bits
        r_iv = (r_lo >> sh, -((-r_hi) >> sh))
        r2 = iv_mul(r_iv, r_iv, t_bits)

        # Evaluate cos(r) = sum (-1)^m r^(2m) / (2m)! and sin(r) = r * sum (-1)^m r^(2m) / (2m+1)!
        # With 30 terms (degree 60), |r|^60 / 60! < 1.6^60 / 60! < 2^-230.
        one_t = 1 << t_bits
        cos_iv = (one_t, one_t)
        sin_sum = (one_t, one_t)
        term_c = (one_t, one_t)
        term_s = (one_t, one_t)
        for m in range(1, 32):
            d_c = (2 * m - 1) * (2 * m)
            term_c = iv_scale_rat(iv_mul(term_c, r2, t_bits), -1, d_c)
            cos_iv = iv_add(cos_iv, term_c)
            d_s = (2 * m) * (2 * m + 1)
            term_s = iv_scale_rat(iv_mul(term_s, r2, t_bits), -1, d_s)
            sin_sum = iv_add(sin_sum, term_s)
        sin_iv = iv_mul(r_iv, sin_sum, t_bits)
        # Rigorous Taylor remainder bound for |r| <= 1.7 at m=32 (order 64): < 1 in t_bits
        cos_iv = (cos_iv[0] - 2, cos_iv[1] + 2)
        sin_iv = (sin_iv[0] - 2, sin_iv[1] + 2)

        # Shift from t_bits to G bits
        c_g = (cos_iv[0] >> 16, -((-cos_iv[1]) >> 16))
        s_g = (sin_iv[0] >> 16, -((-sin_iv[1]) >> 16))
        quad = q & 3
        if quad == 0:
            return c_g, s_g
        if quad == 1:
            return (-s_g[1], -s_g[0]), c_g
        if quad == 2:
            return (-c_g[1], -c_g[0]), (-s_g[1], -s_g[0])
        return s_g, (-c_g[1], -c_g[0])


def alpha_max_ub(p_ub, q_ub, order, shift=P):
    """Upper bound on alpha_{order}(p, q) >= 0 for p <= p_ub, q <= q_ub."""
    a0 = 1 << shift
    a1 = p_ub
    for k in range(1, order):
        num = p_ub * a1 + 2 * q_ub * a0
        den = (k + 1) << shift
        a_next = (num + den - 1) // den
        a0, a1 = a1, a_next
    return a1


def gcd(a, b):
    while b:
        a, b = b, a % b
    return a


def lcm(a, b):
    return (a // gcd(a, b)) * b


def load_and_validate_cert(cert_path):
    """Load cert_c93a_v3.json, reject any floats, validate schema and exact bounds."""
    with open(cert_path, "rb") as fh:
        raw = fh.read()
    cert_sha256 = hashlib.sha256(raw).hexdigest()
    data = json.loads(raw.decode("utf-8"), parse_float=reject_float)

    if data.get("schema") != "c93a-self-fourier-gaussian-v3-grouped":
        raise ValueError("Unexpected schema")

    r_pair = data["radius_r"]
    ub_pair = data["claimed_ub_r2"]
    Y_pair = data["tail_threshold_Y"]
    coeff_shift = data["coeff_shift"]
    num_pairs = data["num_pairs"]

    if not (isinstance(coeff_shift, int) and coeff_shift > 0):
        raise ValueError("Invalid coeff_shift")

    r_frac = Fraction(r_pair[0], r_pair[1])
    ub_frac = Fraction(ub_pair[0], ub_pair[1])
    Y_frac = Fraction(Y_pair[0], Y_pair[1])
    readme_frac = Fraction(3032980257, 10000000000)

    if r_frac <= 0 or Y_frac <= r_frac:
        raise ValueError("Invalid radius_r or tail_threshold_Y")
    if r_frac * r_frac != ub_frac:
        raise ValueError("claimed_ub_r2 != radius_r^2")
    if ub_frac > readme_frac:
        raise ValueError("claimed_ub_r2 exceeds README rounded value")

    groups = []
    total_pairs = 0
    for g in data["groups"]:
        a = Fraction(g["a"][0], g["a"][1])
        s0 = Fraction(g["s0"][0], g["s0"][1])
        ds = Fraction(g["ds"][0], g["ds"][1])
        c_num = g["c_num"]
        if a <= 0 or s0 < 0 or ds <= 0 or not isinstance(c_num, list) or len(c_num) == 0:
            raise ValueError("Invalid group parameters")
        for cn in c_num:
            if not isinstance(cn, int) or isinstance(cn, bool):
                raise ValueError("Non-integer coefficient")
        total_pairs += len(c_num)
        groups.append((a, s0, ds, c_num))

    tp = data["tail_pair"]
    a_T = Fraction(tp["a"][0], tp["a"][1])
    s_T = Fraction(tp["s"][0], tp["s"][1])
    c_T_num = tp["c_num"]
    if a_T <= 0 or s_T < 0 or not isinstance(c_T_num, int) or c_T_num <= 0:
        raise ValueError("Invalid tail_pair")
    total_pairs += 1

    if total_pairs != num_pairs:
        raise ValueError("num_pairs mismatch")

    # Verify tail-dominance structural hypotheses for [Y, inf):
    # s_T < Y, and for every non-tail pair j: s_j <= s_T and a_T < a_j < 1/a_T.
    if s_T >= Y_frac:
        raise ValueError("Tail pair s_T >= Y")
    if a_T >= Fraction(1, 1):
        raise ValueError("Tail pair a_T >= 1 violates tail dominance")
    inv_aT = Fraction(a_T.denominator, a_T.numerator)
    for a, s0, ds, c_num in groups:
        s_max = s0 + (len(c_num) - 1) * ds
        if s_max > s_T:
            raise ValueError("Non-tail pair has s > s_T")
        if not (a_T < a < inv_aT):
            raise ValueError("Non-tail pair violates a_T < a < 1/a_T")

    return {
        "sha256": cert_sha256,
        "r": r_frac,
        "ub": ub_frac,
        "readme_ub": readme_frac,
        "Y": Y_frac,
        "coeff_shift": coeff_shift,
        "num_pairs": num_pairs,
        "groups": groups,
        "tail_pair": (a_T, s_T, c_T_num),
    }


def prepare_groups(cert, eng):
    """Precompute exact scaled integer parameters and remainder constants per group."""
    shift = cert["coeff_shift"]
    all_groups = list(cert["groups"]) + [(cert["tail_pair"][0], cert["tail_pair"][1], Fraction(1, 1), [cert["tail_pair"][2]])]

    fact = [1] * (JET_DEG + 2)
    for k in range(1, JET_DEG + 2):
        fact[k] = fact[k - 1] * k

    # Precompute (2*pi)^k / k! at P bits
    two_pi_k_iv = [(ONE, ONE)]
    for k in range(1, JET_DEG + 1):
        two_pi_k_iv.append(iv_scale_rat(iv_mul(two_pi_k_iv[-1], eng.two_pi_p), 1, k))

    two_pi_kp1_ub = eng.two_pi_p[1]
    for _ in range(JET_DEG):
        two_pi_kp1_ub = ub_mul(two_pi_kp1_ub, eng.two_pi_p[1])
    two_pi_kp1_ub = (two_pi_kp1_ub + fact[JET_DEG + 1] - 1) // fact[JET_DEG + 1]

    prepared = []
    for a, s0, ds, c_num in all_groups:
        s_den = lcm(s0.denominator, ds.denominator)
        s0_int = (s0 * s_den).numerator
        ds_int = (ds * s_den).numerator
        m = len(c_num)

        inv_sqrt_a_iv = inv_sqrt_rat_iv(a.numerator, a.denominator, P)
        pa_iv = iv_scale_rat(eng.pi_p, a.numerator, a.denominator)
        pa_inv_iv = iv_scale_rat(eng.pi_p, a.denominator, a.numerator)

        # L1 norm of coefficients in P bits (rounded up)
        abs_sum_c_num = sum(-c if c < 0 else c for c in c_num)
        l1_ub = ((abs_sum_c_num << P) + (1 << shift) - 1) // (1 << shift)

        # Precompute Wsum[k] = sum_j |c_num[j]| * s_int_j^k for cosine error bounds
        wsum = [0] * (JET_DEG + 1)
        mc_sum_int = 0
        for j, cn in enumerate(c_num):
            if cn == 0:
                continue
            acn = -cn if cn < 0 else cn
            sj_int = s0_int + j * ds_int
            sp = 1
            for k in range(JET_DEG + 1):
                wsum[k] += acn * sp
                sp *= sj_int
            mc_sum_int += acn * sp  # sp is sj_int^(JET_DEG + 1)

        # MC_ub = (2*pi)^(K+1)/(K+1)! * sum |c_j| * s_j^(K+1) in P bits
        s_den_kp1 = s_den ** (JET_DEG + 1)
        mc_denom = s_den_kp1 << shift
        mc_ub = -((-two_pi_kp1_ub * mc_sum_int) // mc_denom)

        # Active radius sqrt(EXP_CUTOFF / (pi * a)) in P bits:
        rad_sq_p = (EXP_CUTOFF << (3 * P)) // pa_iv[0]
        rad_base_ub = int_sqrt_floor(rad_sq_p) + 1

        # Precompute s_x_den_iv? Even simpler: keep exact Fractions s0, ds, a, and scaled integers
        prepared.append({
            "a": a,
            "a_num": a.numerator,
            "a_den": a.denominator,
            "s0": s0,
            "ds": ds,
            "s_den": s_den,
            "s0_int": s0_int,
            "ds_int": ds_int,
            "c_num": c_num,
            "m": m,
            "inv_sqrt_a_iv": inv_sqrt_a_iv,
            "pa_iv": pa_iv,
            "pa_inv_iv": pa_inv_iv,
            "l1_ub": l1_ub,
            "wsum": wsum,
            "mc_ub": mc_ub,
            "rad_base_ub": rad_base_ub,
            "s_max": s0 + (m - 1) * ds,
        })
    return prepared, two_pi_k_iv, fact


def eval_g_point_iv(x_frac, groups, eng, shift):
    """Evaluate rigorous interval enclosure of g(x_frac) at exact rational x_frac."""
    tot = (0, 0)
    two_pi_high = (eng.pi_high[0] << 1, eng.pi_high[1] << 1)
    for grp in groups:
        pa = grp["pa_iv"]
        pa_inv = grp["pa_inv_iv"]
        s0_int = grp["s0_int"]
        ds_int = grp["ds_int"]
        s_den = grp["s_den"]
        c_num = grp["c_num"]

        # Direct + mirror Gaussian terms
        x_num = x_frac.numerator
        x_den = x_frac.denominator
        com_den = x_den * s_den
        x_scaled = x_num * s_den

        for j, cn in enumerate(c_num):
            if cn == 0:
                continue
            sj_scaled = (s0_int + j * ds_int) * x_den
            d1_num = x_scaled - sj_scaled
            d1_iv = rat_to_iv(d1_num, com_den)
            e1 = eng.exp_neg_iv(iv_mul(pa, iv_mul(d1_iv, d1_iv)))

            d2_num = x_scaled + sj_scaled
            d2_iv = rat_to_iv(d2_num, com_den)
            e2 = eng.exp_neg_iv(iv_mul(pa, iv_mul(d2_iv, d2_iv)))

            tot = iv_add(tot, iv_scale_rat(iv_add(e1, e2), cn, 1, shift))

        # Cosine sum term
        x_iv = rat_to_iv(x_num, x_den)
        pxa_iv = iv_mul(pa_inv, iv_mul(x_iv, x_iv))
        if pxa_iv[0] < (105 << P):
            pref = iv_scale_rat(iv_mul(grp["inv_sqrt_a_iv"], eng.exp_neg_iv(pxa_iv)), 2, 1)
            th0_num = x_num * s0_int
            th0_den = x_den * s_den
            th0_lo = (two_pi_high[0] * th0_num) // th0_den
            th0_hi = -((-two_pi_high[1] * th0_num) // th0_den)
            c0_iv, _ = eng.sin_cos_high(th0_lo, th0_hi)
            # Only small x_frac (e.g. x=0): compute direct or rotation
            if x_num == 0:
                csum = sum(c_num)
                tot = iv_add(tot, iv_scale_rat(pref, csum, 1, shift))
            else:
                # Direct per-j high-precision cos
                csum_lo = 0
                csum_hi = 0
                for j, cn in enumerate(c_num):
                    if cn == 0:
                        continue
                    th_num = x_num * (s0_int + j * ds_int)
                    th_lo = (two_pi_high[0] * th_num) // th0_den
                    th_hi = -((-two_pi_high[1] * th_num) // th0_den)
                    cj_g, _ = eng.sin_cos_high(th_lo, th_hi)
                    cj_p = (cj_g[0] >> G_EXTRA, -((-cj_g[1]) >> G_EXTRA))
                    term = iv_scale_rat(cj_p, cn, 1, shift)
                    csum_lo += term[0]
                    csum_hi += term[1]
                tot = iv_add(tot, iv_mul(pref, (csum_lo, csum_hi)))
    return tot


def verify_tail_dominance(cert, groups, eng):
    """Verify g(x) > 0 for all x in [Y, inf) using exact monotone ratio dominance."""
    Y = cert["Y"]
    shift = cert["coeff_shift"]
    tp_grp = groups[-1]
    aT_iv = tp_grp["pa_iv"]
    sT = tp_grp["s_max"]
    cT_num = tp_grp["c_num"][0]
    # Base exponent at Y: pi * a_T * (Y - s_T)^2
    dT = Y - sT
    dT2_iv = rat_to_iv((dT * dT).numerator, (dT * dT).denominator)
    base_exp_iv = iv_mul(aT_iv, dT2_iv)
    # Use upper bound on base_exp_iv so exp(base - term_exp) is upper-bounded!
    base_hi = base_exp_iv[1]

    max_neg_ub = 0
    for gi, grp in enumerate(groups):
        pa = grp["pa_iv"]
        pa_inv = grp["pa_inv_iv"]
        s0 = grp["s0"]
        ds = grp["ds"]
        c_num = grp["c_num"]
        is_tail = (gi == len(groups) - 1)

        # Cosine term ratio at Y: 2/sqrt(a) * sum|c_j| * exp(base_hi - pi * Y^2 / a)
        Y2_iv = rat_to_iv((Y * Y).numerator, (Y * Y).denominator)
        pxa_lo = iv_mul(pa_inv, Y2_iv)[0]
        diff_cos = pxa_lo - base_hi
        if diff_cos <= 0:
            raise RuntimeError("Tail dominance failed on cosine term")
        cos_ratio_hi = eng.exp_neg_point_hi(diff_cos)
        cos_term_ub = ub_mul(ub_mul(2 * grp["inv_sqrt_a_iv"][1], cos_ratio_hi), grp["l1_ub"])
        max_neg_ub += cos_term_ub

        if is_tail:
            # Direct term of tail_pair is cT > 0; mirror term is positive too.
            continue

        # Direct and mirror Gaussians for non-tail pairs
        for j, cn in enumerate(c_num):
            if cn == 0:
                continue
            s = s0 + j * ds
            # Mirror term is always positive if cn > 0, negative if cn < 0
            if cn < 0:
                acn = -cn
                d1 = Y - s
                d1_sq = rat_to_iv((d1 * d1).numerator, (d1 * d1).denominator)
                e1_lo = iv_mul(pa, d1_sq)[0]
                if e1_lo <= base_hi:
                    raise RuntimeError("Tail dominance failed on direct term")
                r1_hi = eng.exp_neg_point_hi(e1_lo - base_hi)

                d2 = Y + s
                d2_sq = rat_to_iv((d2 * d2).numerator, (d2 * d2).denominator)
                e2_lo = iv_mul(pa, d2_sq)[0]
                if e2_lo <= base_hi:
                    raise RuntimeError("Tail dominance failed on mirror term")
                r2_hi = eng.exp_neg_point_hi(e2_lo - base_hi)

                c_ub = ((acn << P) + (1 << shift) - 1) // (1 << shift)
                max_neg_ub += ub_mul(c_ub, r1_hi + r2_hi)

    cT_lo = (cT_num << P) // (1 << shift)
    margin_lo = cT_lo - max_neg_ub
    if margin_lo <= 0:
        raise RuntimeError("Tail dominance margin non-positive")
    return cT_lo, max_neg_ub, margin_lo


def poly_iv_min(jet, rem_ub, u_lo, u_hi):
    """Rigorous lower bound on P(u) +- rem on [u_lo, u_hi] via Ruffini-Horner center shift."""
    mid = (u_lo + u_hi) >> 1
    d1 = mid - u_lo
    d2 = u_hi - mid
    rad = d1 if d1 > d2 else d2

    p = list(jet)
    mid_iv = (mid, mid)
    for j in range(JET_DEG):
        for i in range(JET_DEG - 1, j - 1, -1):
            p[i] = iv_add(p[i], iv_mul(p[i + 1], mid_iv))

    # Precompute powers of rad
    rad_pows = [0] * (JET_DEG + 1)
    rad_pows[0] = ONE
    for k in range(1, JET_DEG + 1):
        rad_pows[k] = ub_mul(rad_pows[k - 1], rad)

    higher_from_1 = 0
    for k in range(1, JET_DEG + 1):
        higher_from_1 += ub_mul(iv_abs_ub(p[k]), rad_pows[k])
    lb = p[0][0] - higher_from_1 - rem_ub

    c2_lo = p[2][0]
    if c2_lo > 0:
        A = iv_abs_ub(p[1])
        higher_from_3 = higher_from_1 - ub_mul(A, rad) - ub_mul(iv_abs_ub(p[2]), rad_pows[2])
        # min_{|v|<=rad} (-A |v| + c2_lo v^2)
        if A * ONE <= 2 * c2_lo * rad:
            # Vertex at |v| = A / (2 c2_lo) <= rad: min = -A^2 / (4 c2_lo)
            qmin = -(((A * A) // (4 * c2_lo)) + 1)
        else:
            rad2_lo = (rad * rad) >> P
            c2_rad2_lo = (c2_lo * rad2_lo) >> P
            qmin = -ub_mul(A, rad) + c2_rad2_lo
        lb2 = p[0][0] + qmin - higher_from_3 - rem_ub
        if lb2 > lb:
            lb = lb2
    return lb


def certify_poly_recursive(jet, rem_ub, u_lo, u_hi, depth=0):
    lb = poly_iv_min(jet, rem_ub, u_lo, u_hi)
    if lb > 0:
        return lb, 1
    if depth >= 10:
        return lb, 1
    mid = (u_lo + u_hi) >> 1
    if mid <= u_lo or mid >= u_hi:
        return lb, 1
    lb1, n1 = certify_poly_recursive(jet, rem_ub, u_lo, mid, depth + 1)
    if lb1 <= 0:
        return lb1, n1
    lb2, n2 = certify_poly_recursive(jet, rem_ub, mid, u_hi, depth + 1)
    return (lb1 if lb1 < lb2 else lb2), n1 + n2


def compute_jet_and_rem(x0_num, h_num, groups, two_pi_k_iv, eng, shift):
    """Compute rigorous degree-JET_DEG Taylor jet at x0 = x0_num / X_DEN and remainder on [x0-h, x0+h]."""
    jet = [(0, 0)] * (JET_DEG + 1)
    rem_ub = 0

    x0_iv = rat_to_iv(x0_num, X_DEN)
    h_iv = rat_to_iv(h_num, X_DEN)
    h_hi = h_iv[1]
    x0_lo, x0_hi = x0_iv

    two_pi_high = (eng.pi_high[0] << 1, eng.pi_high[1] << 1)
    exp_cut_ub = eng.exp_neg_point_hi(EXP_CUTOFF << P)
    exp_neg_point_hi = eng.exp_neg_point_hi
    exp_neg_iv = eng.exp_neg_iv
    sin_cos_high = eng.sin_cos_high
    jet_lo = [0] * (JET_DEG + 1)
    jet_hi = [0] * (JET_DEG + 1)
    rem_direct_abs = 0

    for grp in groups:
        pa = grp["pa_iv"]
        pa_lo, pa_hi = pa
        pa_mid = (pa_lo + pa_hi) >> 1
        pa_err = ((pa_hi - pa_lo + 1) >> 1) + 1
        two_q_mid = -(pa_mid << 1)
        two_q_err = pa_err << 1
        pa_inv = grp["pa_inv_iv"]
        s0_int = grp["s0_int"]
        ds_int = grp["ds_int"]
        s_den = grp["s_den"]
        c_num = grp["c_num"]
        m = grp["m"]
        rad_ub = grp["rad_base_ub"] + h_hi

        # Active index range for direct Gaussian: s in [x0 - rad, x0 + rad]
        rad_x = ((rad_ub * X_DEN) >> P) + 2
        lo_num = (x0_num - rad_x) * s_den
        hi_num = (x0_num + rad_x) * s_den
        s0_x = s0_int * X_DEN
        ds_x = ds_int * X_DEN

        j_lo = (lo_num - s0_x) // ds_x
        if j_lo < 0:
            j_lo = 0
        j_hi = (hi_num - s0_x + ds_x - 1) // ds_x
        if j_hi >= m:
            j_hi = m - 1

        # 1. Direct Gaussian terms (ball arithmetic for fast inner k-recurrence)
        for j in range(j_lo, j_hi + 1):
            cn = c_num[j]
            if cn == 0:
                continue
            sj_x = s0_x + j * ds_x
            d_num = x0_num * s_den - sj_x
            com_den = X_DEN * s_den
            d_lo = (d_num << P) // com_den
            d_hi = -(((-d_num) << P) // com_den)
            d_mid = (d_lo + d_hi) >> 1
            d_err = ((d_hi - d_lo + 1) >> 1) + 1
            d2_iv = iv_mul((d_lo, d_hi), (d_lo, d_hi))
            e0 = exp_neg_iv(iv_mul(pa, d2_iv))
            f0_lo, f0_hi = iv_scale_rat(e0, cn, 1, shift)

            fp_m = (f0_lo + f0_hi) >> 1
            fp_e = ((f0_hi - f0_lo + 1) >> 1) + 1
            # p = -2 * pa * delta
            p_m = (-((pa_mid * d_mid) >> P)) << 1
            abs_d_ub = (-d_mid if d_mid < 0 else d_mid) + d_err
            p_e = ((((pa_mid * d_err + pa_err * abs_d_ub) >> P) + 1) << 1) + 2

            abs_pm = -p_m if p_m < 0 else p_m
            abs_fpm = -fp_m if fp_m < 0 else fp_m
            fc_m = (p_m * fp_m) >> P
            fc_e = ((abs_pm * fp_e + p_e * (abs_fpm + fp_e)) >> P) + 2

            jet_lo[0] += fp_m - fp_e
            jet_hi[0] += fp_m + fp_e
            jet_lo[1] += fc_m - fc_e
            jet_hi[1] += fc_m + fc_e

            abs_2qm = -two_q_mid if two_q_mid < 0 else two_q_mid
            for k in range(1, JET_DEG):
                kp1 = k + 1
                num_m = p_m * fc_m + two_q_mid * fp_m
                fn_m = (num_m >> P) // kp1
                abs_fcm = -fc_m if fc_m < 0 else fc_m
                abs_fpm = -fp_m if fp_m < 0 else fp_m
                num_e = (
                    abs_pm * fc_e + p_e * (abs_fcm + fc_e)
                    + abs_2qm * fp_e + two_q_err * (abs_fpm + fp_e)
                )
                fn_e = ((num_e >> P) // kp1) + 3
                jet_lo[kp1] += fn_m - fn_e
                jet_hi[kp1] += fn_m + fn_e
                fp_m, fp_e = fc_m, fc_e
                fc_m, fc_e = fn_m, fn_e

            d_abs_lo = d_lo if d_lo > 0 else (-d_hi if d_hi < 0 else 0)
            dmin = d_abs_lo - h_hi
            if dmin < 0:
                dmin = 0
            dmin2_lo = (dmin * dmin) >> P
            emax_ub = exp_neg_point_hi((pa_lo * dmin2_lo) >> P)
            d_abs_hi = (-d_lo if d_lo > d_hi else (d_hi if -d_lo < d_hi else -d_lo)) + h_hi
            p_rem_ub = 2 * ((-((-pa_hi * d_abs_hi) >> P)))
            amax_ub = alpha_max_ub(p_rem_ub, pa_hi, JET_DEG + 1)
            acn = -cn if cn < 0 else cn
            c_ub = ((acn << P) + (1 << shift) - 1) // (1 << shift)
            rem_ub += -((-(c_ub * (-((-(emax_ub * amax_ub)) >> P)))) >> P)

        # Neglected direct Gaussians have pa * dmin^2 >= EXP_CUTOFF, so |f(x)| <= l1 * exp(-EXP_CUTOFF).
        rem_direct_abs += ub_mul(grp["l1_ub"], exp_cut_ub)

        # 2. Mirror Gaussian terms: x0 + s_0 - h <= rad_ub
        xmin_lo = x0_lo - h_hi
        if xmin_lo < 0:
            xmin_lo = 0
        s0_p = (s0_int << P) // s_den
        if xmin_lo + s0_p <= rad_ub:
            hi_m_num = (rad_x - x0_num) * s_den
            j_m = (hi_m_num - s0_x + ds_x - 1) // ds_x
            if j_m >= m:
                j_m = m - 1
            for j in range(0, j_m + 1):
                cn = c_num[j]
                if cn == 0:
                    continue
                sj_x = s0_x + j * ds_x
                delta_iv = rat_to_iv(x0_num * s_den + sj_x, X_DEN * s_den)
                d2_iv = iv_mul(delta_iv, delta_iv)
                e0 = exp_neg_iv(iv_mul(pa, d2_iv))
                f0 = iv_scale_rat(e0, cn, 1, shift)
                p_iv = iv_scale_rat(iv_mul(pa, delta_iv), -2, 1)
                q_iv = (-pa_hi, -pa_lo)

                f_prev = f0
                f_cur = iv_mul(p_iv, f0)
                jet_lo[0] += f_prev[0]
                jet_hi[0] += f_prev[1]
                jet_lo[1] += f_cur[0]
                jet_hi[1] += f_cur[1]
                for k in range(1, JET_DEG):
                    t1 = iv_mul(p_iv, f_cur)
                    t2 = iv_scale_rat(iv_mul(q_iv, f_prev), 2, 1)
                    f_next = iv_scale_rat(iv_add(t1, t2), 1, k + 1)
                    jet_lo[k + 1] += f_next[0]
                    jet_hi[k + 1] += f_next[1]
                    f_prev, f_cur = f_cur, f_next

                dmin = delta_iv[0] - h_hi
                if dmin < 0:
                    dmin = 0
                dmin2_lo = (dmin * dmin) >> P
                emax_ub = exp_neg_point_hi((pa_lo * dmin2_lo) >> P)
                p_rem_ub = 2 * ub_mul(pa_hi, delta_iv[1] + h_hi)
                amax_ub = alpha_max_ub(p_rem_ub, pa_hi, JET_DEG + 1)
                acn = -cn if cn < 0 else cn
                c_ub = ((acn << P) + (1 << shift) - 1) // (1 << shift)
                rem_ub += ub_mul(c_ub, ub_mul(emax_ub, amax_ub))
            # Neglected mirror Gaussians also have pa * dmin^2 >= EXP_CUTOFF.
            rem_direct_abs += ub_mul(grp["l1_ub"], exp_cut_ub)
        else:
            rem_direct_abs += ub_mul(grp["l1_ub"], exp_cut_ub)

        # 3. Cosine terms: E(x) * C(x)
        xmin2_lo = (xmin_lo * xmin_lo) >> P
        pxmin_lo = (pa_inv[0] * xmin2_lo) >> P
        if pxmin_lo < (EXP_CUTOFF << P):
            x0_2_iv = iv_mul(x0_iv, x0_iv)
            e_x0 = exp_neg_iv(iv_mul(pa_inv, x0_2_iv))
            pref0 = iv_scale_rat(iv_mul(grp["inv_sqrt_a_iv"], e_x0), 2, 1)
            pe_iv = iv_scale_rat(iv_mul(pa_inv, x0_iv), -2, 1)
            qe_iv = (-pa_inv[1], -pa_inv[0])

            E_jet = [(0, 0)] * (JET_DEG + 1)
            E_jet[0] = pref0
            E_jet[1] = iv_mul(pe_iv, pref0)
            for k in range(1, JET_DEG):
                t1 = iv_mul(pe_iv, E_jet[k])
                t2 = iv_scale_rat(iv_mul(qe_iv, E_jet[k - 1]), 2, 1)
                E_jet[k + 1] = iv_scale_rat(iv_add(t1, t2), 1, k + 1)

            pref_max_ub = 2 * ub_mul(grp["inv_sqrt_a_iv"][1], exp_neg_point_hi(pxmin_lo))
            me_ub = ub_mul(pref_max_ub, alpha_max_ub(2 * ub_mul(pa_inv[1], x0_hi + h_hi), pa_inv[1], JET_DEG + 1))

            com_den = X_DEN * s_den
            th0_num = x0_num * s0_int
            dth_num = x0_num * ds_int
            th0_lo = (two_pi_high[0] * th0_num) // com_den
            th0_hi = -((-two_pi_high[1] * th0_num) // com_den)
            dth_lo = (two_pi_high[0] * dth_num) // com_den
            dth_hi = -((-two_pi_high[1] * dth_num) // com_den)

            c0_iv, s0_iv = sin_cos_high(th0_lo, th0_hi)
            cd_iv, sd_iv = sin_cos_high(dth_lo, dth_hi)

            c_cur = (c0_iv[0] + c0_iv[1]) >> 1
            s_cur = (s0_iv[0] + s0_iv[1]) >> 1
            cd_mid = (cd_iv[0] + cd_iv[1]) >> 1
            sd_mid = (sd_iv[0] + sd_iv[1]) >> 1

            delta0 = ((c0_iv[1] - c0_iv[0] + 1) >> 1) + 1
            delta_s0 = ((s0_iv[1] - s0_iv[0] + 1) >> 1) + 1
            if delta_s0 > delta0:
                delta0 = delta_s0
            delta1 = ((cd_iv[1] - cd_iv[0] + 1) >> 1) + 1
            delta_sd = ((sd_iv[1] - sd_iv[0] + 1) >> 1) + 1
            if delta_sd > delta1:
                delta1 = delta_sd

            err_max_g = 2 * delta0 + m * (4 * delta1 + 2)
            if err_max_g >= (1 << (G - 1)):
                raise RuntimeError("Rotation error bound exceeded limit")

            sc = [0] * (JET_DEG + 1)
            for j in range(m):
                cn = c_num[j]
                if cn != 0:
                    sj_int = s0_int + j * ds_int
                    cv = cn * c_cur
                    sv = cn * s_cur
                    sp = 1
                    sj2 = sj_int * sj_int
                    for k in range(0, JET_DEG + 1, 2):
                        sc[k] += cv * sp
                        if k + 1 <= JET_DEG:
                            sc[k + 1] += sv * (sp * sj_int)
                        sp *= sj2
                c_next = (c_cur * cd_mid - s_cur * sd_mid) >> G
                s_next = (s_cur * cd_mid + c_cur * sd_mid) >> G
                c_cur, s_cur = c_next, s_next

            wsum = grp["wsum"]
            C_jet = [(0, 0)] * (JET_DEG + 1)
            s_den_k = 1
            for k in range(JET_DEG + 1):
                err_k = err_max_g * wsum[k]
                raw_lo = sc[k] - err_k
                raw_hi = sc[k] + err_k
                if (k & 1) == 0:
                    sgn = 1 if ((k >> 1) & 1) == 0 else -1
                else:
                    sgn = -1 if (((k - 1) >> 1) & 1) == 0 else 1
                denom_k = s_den_k << (G_EXTRA + shift)
                if sgn > 0:
                    r_k_iv = (raw_lo // denom_k, -((-raw_hi) // denom_k))
                else:
                    r_k_iv = ((-raw_hi) // denom_k, -((raw_lo) // denom_k))
                C_jet[k] = iv_mul(two_pi_k_iv[k], r_k_iv)
                s_den_k *= s_den

            h_pows = [ONE] * (JET_DEG + 1)
            for k in range(1, JET_DEG + 1):
                h_pows[k] = ub_mul(h_pows[k - 1], h_hi)

            tail_prod_ub = 0
            for i in range(JET_DEG + 1):
                ei = E_jet[i]
                for k2 in range(JET_DEG + 1):
                    prod_ik = iv_mul(ei, C_jet[k2])
                    if i + k2 <= JET_DEG:
                        ik = i + k2
                        jet_lo[ik] += prod_ik[0]
                        jet_hi[ik] += prod_ik[1]
                    else:
                        excess = i + k2 - (JET_DEG + 1)
                        tail_prod_ub += ub_mul(iv_abs_ub(prod_ik), h_pows[excess])

            pe_max_ub = 0
            pc_max_ub = 0
            for k in range(JET_DEG + 1):
                pe_max_ub += ub_mul(iv_abs_ub(E_jet[k]), h_pows[k])
                pc_max_ub += ub_mul(iv_abs_ub(C_jet[k]), h_pows[k])
            mc_ub = grp["mc_ub"]
            h_kp1 = ub_mul(h_pows[JET_DEG], h_hi)
            rem_ub += tail_prod_ub + ub_mul(pe_max_ub, mc_ub) + ub_mul(pc_max_ub, me_ub) + ub_mul(ub_mul(me_ub, mc_ub), h_kp1)

    jet = [(jet_lo[k], jet_hi[k]) for k in range(JET_DEG + 1)]
    h_kp1 = ONE
    for _ in range(JET_DEG + 1):
        h_kp1 = ub_mul(h_kp1, h_hi)
    rem_abs = ub_mul(rem_ub, h_kp1) + rem_direct_abs

    for grp in groups:
        xmin_lo = x0_lo - h_hi
        if xmin_lo < 0:
            xmin_lo = 0
        xmin2_lo = (xmin_lo * xmin_lo) >> P
        pxmin_lo = (grp["pa_inv_iv"][0] * xmin2_lo) >> P
        if pxmin_lo >= (EXP_CUTOFF << P):
            pref_max_ub = 2 * ub_mul(grp["inv_sqrt_a_iv"][1], exp_cut_ub)
            rem_abs += ub_mul(pref_max_ub, grp["l1_ub"])

    return jet, rem_abs


def verify_certificate(cert_path):
    t0 = time.monotonic_ns()
    script_sha256 = self_audit_ast(__file__)
    cert = load_and_validate_cert(cert_path)
    eng = MathEngine()
    groups, two_pi_k_iv, _ = prepare_groups(cert, eng)

    # 1. Check g(0) < 0
    g0_iv = eval_g_point_iv(Fraction(0, 1), groups, eng, cert["coeff_shift"])
    if g0_iv[1] >= 0:
        raise RuntimeError("Origin check failed: g(0) upper bound >= 0")

    # 2. Check g(r) > 0 directly
    gr_iv = eval_g_point_iv(cert["r"], groups, eng, cert["coeff_shift"])
    if gr_iv[0] <= 0:
        raise RuntimeError("Cutoff check failed: g(r) lower bound <= 0")

    # 3. Check tail dominance on [Y, inf)
    cT_lo, neg_ub, tail_margin_lo = verify_tail_dominance(cert, groups, eng)

    # 4. Certify g(x) > 0 on [r, Y]
    r_x = (cert["r"] * X_DEN).numerator
    if (cert["r"] * X_DEN).denominator != 1:
        raise RuntimeError("r not representable on X_DEN grid")
    Y_x = (cert["Y"] * X_DEN).numerator
    if (cert["Y"] * X_DEN).denominator != 1:
        raise RuntimeError("Y not representable on X_DEN grid")

    x_x = r_x
    # Initial half-width h = 0.004 -> 160 << 48
    h_x = 160 << 48
    steps = 0
    subcells = 0
    min_lb = None

    while x_x < Y_x:
        while True:
            if x_x + 2 * h_x > Y_x:
                rem_x = Y_x - x_x
                # Ensure exact cover: (rem_x + 1) >> 1 covers [x_x, x_x + 2*h_x] >= Y_x
                h_x = (rem_x + 1) >> 1
                if h_x < 1:
                    h_x = 1
            x0_x = x_x + h_x
            jet, rem_abs = compute_jet_and_rem(x0_x, h_x, groups, two_pi_k_iv, eng, cert["coeff_shift"])
            h_hi = rat_to_iv(h_x, X_DEN)[1]
            lb, nsub = certify_poly_recursive(jet, rem_abs, -h_hi, h_hi)
            if lb > 0:
                if min_lb is None or lb < min_lb:
                    min_lb = lb
                x_x += 2 * h_x
                steps += 1
                subcells += nsub
                if nsub <= 4:
                    h_next = (h_x * 5) >> 2
                    max_h = 20000 << 48
                    h_x = h_next if h_next < max_h else max_h
                break
            else:
                h_x >>= 1
                if h_x < (1 << 8):
                    raise RuntimeError("Interval bisection stalled near x_x=%d" % x_x)

    elapsed_ns = time.monotonic_ns() - t0
    return {
        "script_sha256": script_sha256,
        "cert_sha256": cert["sha256"],
        "r": str(cert["r"]),
        "ub_exact": str(cert["ub"]),
        "readme_ub": str(cert["readme_ub"]),
        "Y": str(cert["Y"]),
        "num_pairs": cert["num_pairs"],
        "g0_hi": g0_iv[1],
        "gr_lo": gr_iv[0],
        "tail_cT_lo": cT_lo,
        "tail_neg_ub": neg_ub,
        "tail_margin_lo": tail_margin_lo,
        "steps": steps,
        "subcells": subcells,
        "min_lb": min_lb,
        "elapsed_ns": elapsed_ns,
    }


def format_scaled(val, scale_shift=P):
    """Exact decimal formatting to 12 significant digits using pure integer math."""
    if val == 0:
        return "0"
    neg = val < 0
    v = -val if neg else val
    # Compute v * 10^15 // 2^scale_shift
    scaled = (v * 1000000000000000) >> scale_shift
    whole = scaled // 1000000000000000
    frac = scaled % 1000000000000000
    s = "%d.%015d" % (whole, frac)
    return ("-" + s) if neg else s


def main():
    cert_path = sys.argv[1] if len(sys.argv) > 1 else "cert_c93a_v3.json"
    res = verify_certificate(cert_path)
    ms = res["elapsed_ns"] // 1000000
    print("PASS: 93a UB [Tir2026-93a-v2] zero-float pure-stdlib replay")
    print("  author:          %s" % AUTHOR)
    print("  verifier_sha256: %s" % res["script_sha256"])
    print("  cert_sha256:     %s" % res["cert_sha256"])
    print("  num_pairs:       %d" % res["num_pairs"])
    print("  radius_r:        %s" % res["r"])
    print("  claimed_ub_r2:   %s" % res["ub_exact"])
    print("  readme_ub:       %s (exact <= readme verified)" % res["readme_ub"])
    print("  g(0) <=          %s (< 0)" % format_scaled(res["g0_hi"]))
    print("  g(r) >=          %s (> 0)" % format_scaled(res["gr_lo"]))
    print("  tail [Y, inf):   Y=%s, margin >= %s (> 0)" % (res["Y"], format_scaled(res["tail_margin_lo"])))
    print("  compact [r, Y]:  steps=%d, subcells=%d, min_lb >= %s (> 0)" % (res["steps"], res["subcells"], format_scaled(res["min_lb"])))
    print("  elapsed_ms:      %d" % ms)


if __name__ == "__main__":
    main()
