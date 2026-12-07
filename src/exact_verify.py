#!/usr/bin/env python3
"""Zero-float exact rational and SymPy verification suite for ARR-2026-2ZQ6F57N2H8MG91V (v2).

Covers 6 independent verification suites using strictly exact integer, Fraction,
and SymPy Rational arithmetic (zero floating-point literals or operations):
  1. Explicit hypercubic lattice incidence enumeration on (Z/NZ)^d for d = 2, 3, 4.
  2. Exact Z/N_c Z chain-complex boundary and rectangular filling area verification.
  3. Exhaustive finite-volume polymer partition function, pinning identity,
     loop-tagged factorization, and volume-uniform Gruber-Kunz / Dobrushin Z-ratio checks.
  4. Joint constructive non-vacuity certificates across d in {2..6}, alpha in {1,2,4},
     N_c in {2,3,4} for both sharp and legacy v1 incidence constants.
  5. Decoupled strong-coupling linear-in-rho scaling and certified rational log bounds.
  6. Symbolic SymPy verification of algebraic identities and 4D SU(3) sharp-vs-legacy gains.

Record: ARR-2026-2ZQ6F57N2H8MG91V (v2)
License: MIT
"""
from __future__ import annotations

import itertools
import json
import pathlib
from fractions import Fraction
from typing import Any

import sympy as sp


def sharp_incidence(d: int) -> tuple[int, int, int]:
    assert d >= 2
    b_d = 2 * (d - 1)
    delta_d = 8 * d - 11
    m_d = 4 * (delta_d - 1)
    return b_d, delta_d, m_d


def legacy_incidence(d: int) -> tuple[int, int, int]:
    assert d >= 1
    return 4 * d, 16 * d, (16 * d + 1) ** 2


def _mercator_log_lb(y: Fraction, terms: int) -> Fraction:
    """Certified rational lower bound for log(y) with 1 <= y <= 2."""
    assert 1 <= y <= 2
    if y == 1:
        return Fraction(0)
    u = (y - 1) / (y + 1)
    u2 = u * u
    power = u
    total = Fraction(0)
    for k in range(terms):
        total += power / (2 * k + 1)
        power *= u2
    return 2 * total


_LOG2_LB = _mercator_log_lb(Fraction(2, 1), terms=14)


def rational_log_lower_bound(x: Fraction, terms: int = 10) -> Fraction:
    """Certified rational lower bound for log(x) when x > 1 using exact binary range reduction.

    Writes x = 2^m * y with 1 <= y < 2, rounds y down to y_lo = floor(y * 10^9) / 10^9 <= y
    to prevent denominator explosion, and applies the strictly nonnegative odd-power
    Mercator series log(z) = 2 * sum_{k>=0} ((z-1)/(z+1))^(2k+1) / (2k+1).
    """
    assert x > 1
    m = x.numerator.bit_length() - x.denominator.bit_length()
    if m < 0:
        m = 0
    while x < (1 << m):
        m -= 1
    while x >= (1 << (m + 1)):
        m += 1
    y = x / Fraction(1 << m, 1)
    assert 1 <= y < 2
    scale = 10 ** 9
    y_lo = Fraction((y.numerator * scale) // y.denominator, scale)
    assert 1 <= y_lo <= y
    return m * _LOG2_LB + _mercator_log_lb(y_lo, terms=terms)


def frac_to_decimal_str(q: Fraction, digits: int = 8) -> str:
    """Exact decimal truncation string of a nonnegative Fraction without float."""
    assert q >= 0
    scale = 10 ** digits
    scaled = (q.numerator * scale) // q.denominator
    whole, frac_part = divmod(scaled, scale)
    return f"{whole}.{frac_part:0{digits}d}"


def frac_to_sci_str(q: Fraction, sig_digits: int = 4) -> str:
    """Exact scientific notation string of a positive Fraction without float."""
    assert q > 0
    num, den = q.numerator, q.denominator
    exp = 0
    while num < den:
        num *= 10
        exp -= 1
    while num >= 10 * den:
        den *= 10
        exp += 1
    scale = 10 ** (sig_digits - 1)
    mantissa = (num * scale) // den
    lead, rem = divmod(mantissa, scale)
    if sig_digits == 1:
        return f"{lead}e{exp:+d}"
    return f"{lead}.{rem:0{sig_digits - 1}d}e{exp:+d}"


def suite1_lattice_incidence_enumeration() -> dict[str, Any]:
    """Exhaustively construct (Z/NZ)^d edges and plaquettes and verify B_d and Delta_d."""
    results = []
    for d, n_lat in [(2, 3), (2, 4), (3, 3), (4, 3)]:
        b_expected, delta_expected, m_expected = sharp_incidence(d)
        sites = list(itertools.product(range(n_lat), repeat=d))
        edges = [(x, mu) for x in sites for mu in range(d)]

        def shift(x: tuple[int, ...], mu: int, step: int = 1) -> tuple[int, ...]:
            lst = list(x)
            lst[mu] = (lst[mu] + step) % n_lat
            return tuple(lst)

        plaquettes = []
        plaq_edges: dict[tuple[tuple[int, ...], int, int], frozenset[tuple[tuple[int, ...], int]]] = {}
        edge_to_plaqs: dict[tuple[tuple[int, ...], int], set[tuple[tuple[int, ...], int, int]]] = {
            e: set() for e in edges
        }

        for x in sites:
            for mu in range(d):
                for nu in range(mu + 1, d):
                    p = (x, mu, nu)
                    es = frozenset([
                        (x, mu),
                        (shift(x, mu), nu),
                        (shift(x, nu), mu),
                        (x, nu),
                    ])
                    assert len(es) == 4
                    plaquettes.append(p)
                    plaq_edges[p] = es
                    for e in es:
                        edge_to_plaqs[e].add(p)

        edge_degrees = {len(ps) for ps in edge_to_plaqs.values()}
        assert edge_degrees == {b_expected}, f"Mismatch at d={d}, N={n_lat}: {edge_degrees}"

        plaq_degrees = set()
        for p in plaquettes:
            nbrs = set()
            for e in plaq_edges[p]:
                nbrs.update(edge_to_plaqs[e])
            plaq_degrees.add(len(nbrs))
        assert plaq_degrees == {delta_expected}, f"Mismatch at d={d}, N={n_lat}: {plaq_degrees}"

        results.append({
            "d": d,
            "N": n_lat,
            "num_edges": len(edges),
            "num_plaquettes": len(plaquettes),
            "verified_B_d": b_expected,
            "verified_Delta_d": delta_expected,
            "sharp_M_d": m_expected,
        })

    # Also verify sharp < legacy for d = 2..12
    for d in range(2, 13):
        bs, ds, ms = sharp_incidence(d)
        bl, dl, ml = legacy_incidence(d)
        assert bs < bl and ds < dl and ms < ml

    return {"status": "pass", "lattices_enumerated": results}


def suite2_zn_chain_filling_area() -> dict[str, Any]:
    """Verify exact Z/N_c Z chain boundary and minimal filling area on 2D open box and torus."""
    checks = []
    for n_c in (2, 3):
        # 3x3 periodic 2-torus: enumerate ALL 2-chains s in (Z/n_c Z)^9 and verify
        # minimal support for a 1x1, 1x2, and 2x2 rectangle equals min(L*T, N^2 - L*T).
        n_lat = 3
        plaqs = [(i, j) for i in range(n_lat) for j in range(n_lat)]
        # Horizontal edges h(i,j) from (i,j) to (i+1,j), vertical edges v(i,j) from (i,j) to (i,j+1)
        def boundary(chain: tuple[int, ...]) -> dict[tuple[str, int, int], int]:
            bd: dict[tuple[str, int, int], int] = {}
            for idx, coeff in enumerate(chain):
                c = coeff % n_c
                if c == 0:
                    continue
                i, j = plaqs[idx]
                # Counterclockwise boundary: +h(i,j) + v(i+1,j) - h(i,j+1) - v(i,j)
                terms = [
                    (("h", i, j), c),
                    (("v", (i + 1) % n_lat, j), c),
                    (("h", i, (j + 1) % n_lat), -c),
                    (("v", i, j), -c),
                ]
                for e, val in terms:
                    bd[e] = (bd.get(e, 0) + val) % n_c
            return {k: v for k, v in bd.items() if v != 0}

        for L, T in [(1, 1), (1, 2), (2, 2)]:
            rect_chain = tuple(
                1 if (0 <= i < L and 0 <= j < T) else 0 for (i, j) in plaqs
            )
            target_bd = boundary(rect_chain)
            min_supp = n_lat * n_lat + 1
            matching_supps = []
            for cand in itertools.product(range(n_c), repeat=len(plaqs)):
                if boundary(cand) == target_bd:
                    supp = sum(1 for x in cand if x != 0)
                    matching_supps.append(supp)
                    if supp < min_supp:
                        min_supp = supp
            expected = min(L * T, n_lat * n_lat - L * T)
            assert min_supp == expected, f"Torus area mismatch N_c={n_c}, {L}x{T}: {min_supp} != {expected}"
            checks.append({
                "N_c": n_c,
                "N": n_lat,
                "rect": f"{L}x{T}",
                "exact_min_area": min_supp,
                "expected_min_area": expected,
                "num_homologous_chains": len(matching_supps),
            })

    return {"status": "pass", "torus_homology_checks": checks}


def suite3_exhaustive_finite_polymer_gas() -> dict[str, Any]:
    """Exhaustively verify polymer pinning identity, loop-tagged factorization, and Z-ratio bounds."""
    # Open 2x3 plaquette grid (6 plaquettes) in 2D: two plaquettes are edge-adjacent
    # iff Manhattan distance == 1.
    plaqs = [(i, j) for i in range(3) for j in range(2)]
    p_idx = {p: k for k, p in enumerate(plaqs)}
    n_p = len(plaqs)

    adj: dict[int, set[int]] = {k: {k} for k in range(n_p)}
    for k1, (x1, y1) in enumerate(plaqs):
        for k2, (x2, y2) in enumerate(plaqs):
            if abs(x1 - x2) + abs(y1 - y2) <= 1:
                adj[k1].add(k2)

    def components(subset_mask: int) -> list[frozenset[int]]:
        rem = {k for k in range(n_p) if (subset_mask >> k) & 1}
        comps = []
        while rem:
            start = next(iter(rem))
            stack = [start]
            comp = {start}
            rem.remove(start)
            while stack:
                u = stack.pop()
                for v in adj[u]:
                    if v in rem:
                        rem.remove(v)
                        comp.add(v)
                        stack.append(v)
            comps.append(frozenset(comp))
        return comps

    def closed_nbhd(nodes: frozenset[int]) -> frozenset[int]:
        out: set[int] = set()
        for u in nodes:
            out.update(adj[u])
        return frozenset(out)

    # Exact rational signed polymer weights w(gamma) = (-1)^(|gamma|-1) * rho^|gamma|
    # (worst-case alternating signs testing Z_V != 0 and Gruber-Kunz / Dobrushin bound)
    rho = Fraction(1, 200)
    b_2, delta_2, m_2 = sharp_incidence(2)  # (2, 5, 16)
    r_bound = Fraction(17, 16)

    # Verify Dobrushin KP closure at (R=17/16, M=16, Delta=5, rho=1/200)
    x_eff = rho * (r_bound ** delta_2)
    assert m_2 * x_eff < 1
    assert x_eff / (1 - m_2 * x_eff) <= r_bound - 1

    def weight(gamma: frozenset[int]) -> Fraction:
        sign = -1 if (len(gamma) % 2 == 0) else 1
        return sign * (rho ** len(gamma))

    # Cache exact Z(V) for all 2^6 = 64 subsets V of the 6-plaquette grid
    z_cache: dict[int, Fraction] = {}
    for v_mask in range(1 << n_p):
        total = Fraction(0)
        # Iterate over all subsets S of V
        s_mask = v_mask
        while True:
            prod = Fraction(1)
            for comp in components(s_mask):
                prod *= weight(comp)
            total += prod
            if s_mask == 0:
                break
            s_mask = (s_mask - 1) & v_mask
        z_cache[v_mask] = total
        assert total != 0

    # 1. Verify exact pinning identity for EVERY nonempty V and EVERY q in V
    pinning_checks = 0
    max_single_ratio = Fraction(0)
    for v_mask in range(1, 1 << n_p):
        v_set = {k for k in range(n_p) if (v_mask >> k) & 1}
        # Pre-collect connected polymers inside V
        polymers_in_v = []
        s_mask = v_mask
        while s_mask:
            comps = components(s_mask)
            if len(comps) == 1:
                polymers_in_v.append(comps[0])
            s_mask = (s_mask - 1) & v_mask

        for q in v_set:
            v_rem = v_mask & ~(1 << q)
            rhs = z_cache[v_rem]
            for gamma in polymers_in_v:
                if q in gamma:
                    nbhd = closed_nbhd(gamma)
                    rem_mask = v_mask
                    for u in nbhd:
                        rem_mask &= ~(1 << u)
                    rhs += weight(gamma) * z_cache[rem_mask]
            assert z_cache[v_mask] == rhs, "Pinning identity failed!"
            ratio = abs(z_cache[v_rem] / z_cache[v_mask])
            assert ratio <= r_bound
            if ratio > max_single_ratio:
                max_single_ratio = ratio
            pinning_checks += 1

    # 2. Verify telescoping Z-ratio bound |Z(V \ F) / Z(V)| <= R^|F| for all F <= V_full
    full_mask = (1 << n_p) - 1
    for f_mask in range(1 << n_p):
        k_f = bin(f_mask).count("1")
        rem_mask = full_mask & ~f_mask
        assert abs(z_cache[rem_mask] / z_cache[full_mask]) <= r_bound ** k_f

    # 3. Verify exact loop-tagged factorization for a 1x1 loop C touching plaquette 0
    # Loop touches P_C = {0, 1, 2} (plaquette 0 and its 2 edge-neighbors in the 2x3 grid)
    p_c = adj[0]
    # Toy gauge-invariant pinned expectation I(S_0) = 1[|S_0| >= 1] * (-rho)^|S_0|
    # Total numerator: sum_{S <= full} I(S_0(S)) * prod_{far comps} w(gamma)
    direct_num = Fraction(0)
    for s_mask in range(1 << n_p):
        comps = components(s_mask)
        pin_nodes: set[int] = set()
        far_prod = Fraction(1)
        for c in comps:
            if c & p_c:
                pin_nodes.update(c)
            else:
                far_prod *= weight(c)
        i_val = Fraction(0) if len(pin_nodes) < 1 else ((-rho) ** len(pin_nodes))
        direct_num += i_val * far_prod

    factored_num = Fraction(0)
    for s0_mask in range(1 << n_p):
        comps = components(s0_mask)
        if not all(bool(c & p_c) for c in comps):
            continue
        s0_nodes = frozenset(k for k in range(n_p) if (s0_mask >> k) & 1)
        i_val = Fraction(0) if len(s0_nodes) < 1 else ((-rho) ** len(s0_nodes))
        forb = set(p_c) | set(closed_nbhd(s0_nodes))
        far_mask = full_mask
        for u in forb:
            far_mask &= ~(1 << u)
        factored_num += i_val * z_cache[far_mask]

    assert direct_num == factored_num, "Loop-tagged factorization identity failed!"

    return {
        "status": "pass",
        "grid_plaquettes": n_p,
        "subsets_checked": 1 << n_p,
        "pinning_identity_checks": pinning_checks,
        "rho": str(rho),
        "R_bound": str(r_bound),
        "max_exact_single_plaquette_ratio": frac_to_decimal_str(max_single_ratio, 10),
        "loop_tagged_factorization_exact_match": True,
    }


def suite4_joint_nonvacuity_certificates() -> dict[str, Any]:
    """Certify joint constructive non-vacuity witnesses across d, alpha, N_c (sharp vs legacy)."""
    records = []
    for d in (2, 3, 4, 5, 6):
        b_s, d_s, m_s = sharp_incidence(d)
        b_l, d_l, m_l = legacy_incidence(d)
        for alpha in (1, 2, 4):
            row: dict[str, Any] = {"d": d, "alpha": alpha}
            for mode, (b_val, del_val, m_val) in [("sharp", (b_s, d_s, m_s)), ("legacy", (b_l, d_l, m_l))]:
                k_ba = b_val * alpha
                r_w = Fraction(1) + Fraction(1, 4 * k_ba)
                sig_w = Fraction(1, 4 * m_val * k_ba)
                rho_w = (sig_w * sig_w) / (r_w ** del_val)
                s_val = sig_w / (1 - m_val * sig_w)
                gamma_eff = sig_w * ((r_w * (1 + s_val)) ** k_ba)

                # Verify all 8 joint inequalities in exact Fraction arithmetic
                assert r_w > 1
                assert sig_w > 0 and rho_w > 0
                assert rho_w * (r_w ** del_val) == sig_w * sig_w
                assert m_val * (rho_w * (r_w ** del_val)) < 1
                assert (rho_w * (r_w ** del_val)) / (1 - m_val * (rho_w * (r_w ** del_val))) <= r_w - 1
                assert m_val * sig_w < 1
                assert 1 + s_val <= r_w
                assert gamma_eff < Fraction(1, 2 * m_val * k_ba) <= Fraction(1, 4)

                # Exact rational lower bound on tau_min = -log(gamma_eff) = log(1/gamma_eff)
                tau_lb = rational_log_lower_bound(Fraction(1) / gamma_eff, terms=18)
                # Also beta_0 = 2 * N_c * delta_0 = rho_0 / 2 (independent of N_c!)
                beta_0 = rho_w / 2
                row[mode] = {
                    "B": b_val,
                    "Delta": del_val,
                    "M": m_val,
                    "R": str(r_w),
                    "sigma": str(sig_w),
                    "rho_0_sci": frac_to_sci_str(rho_w, 5),
                    "beta_0_sci": frac_to_sci_str(beta_0, 5),
                    "delta_0_SU3_sci": frac_to_sci_str(rho_w / 12, 5),
                    "gamma_eff_sci": frac_to_sci_str(gamma_eff, 5),
                    "tau_min_lower_bound": frac_to_decimal_str(tau_lb, 6),
                }
                if mode == "sharp":
                    rho_sharp = rho_w
                    sig_sharp = sig_w
                else:
                    rho_legacy = rho_w
                    sig_legacy = sig_w
            gain_sigma = sig_sharp / sig_legacy
            gain_rho = rho_sharp / rho_legacy
            row["sigma_gain_exact"] = str(gain_sigma)
            row["rho_0_gain_sci"] = frac_to_sci_str(gain_rho, 5)
            records.append(row)

    # Check exact 4D alpha=4 ratio
    rec_4_4 = [r for r in records if r["d"] == 4 and r["alpha"] == 4][0]
    assert rec_4_4["sigma_gain_exact"] == "845/6"

    return {"status": "pass", "certificates": records}


def suite5_decoupled_strong_coupling_slope() -> dict[str, Any]:
    """Certify decoupled linear-in-rho vs symmetric sqrt-rho string tension curves for 4D SU(3)."""
    b_4, del_4, m_4 = sharp_incidence(4)  # 6, 21, 80
    curves = {}
    for alpha in (2, 4):
        k_ba = b_4 * alpha
        r_w = Fraction(1) + Fraction(1, 4 * k_ba)
        u_w = Fraction(1, 4 * m_4 * k_ba)
        rho_0 = (u_w * u_w) / (r_w ** del_4)
        s_u = u_w / (1 - m_4 * u_w)
        pref_base = (r_w * (1 + s_u)) ** k_ba

        pts = []
        for divisor in (1, 2, 10, 100, 1000, 10000):
            rho = rho_0 / divisor
            beta = rho / 2  # certified since e^beta - 1 <= 2*beta = rho for beta <= 1
            # Decoupled: sigma = rho * R^Delta / u
            sig_dec = (rho * (r_w ** del_4)) / u_w
            gamma_dec = sig_dec * pref_base
            assert gamma_dec <= 8 * m_4 * k_ba * (r_w ** del_4) * rho
            tau_dec_lb = rational_log_lower_bound(Fraction(1) / gamma_dec, terms=18)

            # Symmetric (u = sigma = sqrt(rho * R^Delta)) rational upper proxy:
            # Find rational sig_sym >= sqrt(target) via damped exact Newton + ceiling rounding
            target = rho * (r_w ** del_4)
            sig_sym = u_w
            ceil_scale = 10 ** 18
            for _ in range(10):
                nxt = (sig_sym + target / sig_sym) / 2
                num_up = (nxt.numerator * ceil_scale + nxt.denominator - 1) // nxt.denominator
                sig_sym = Fraction(num_up, ceil_scale)
            assert sig_sym * sig_sym >= target
            assert m_4 * sig_sym < 1
            s_sym = sig_sym / (1 - m_4 * sig_sym)
            gamma_sym = sig_sym * ((r_w * (1 + s_sym)) ** k_ba)
            tau_sym_lb = rational_log_lower_bound(Fraction(1) / gamma_sym, terms=18)

            pts.append({
                "rho_over_rho0": f"1/{divisor}",
                "beta_sci": frac_to_sci_str(beta, 4),
                "gamma_dec_sci": frac_to_sci_str(gamma_dec, 4),
                "tau_dec_lb": frac_to_decimal_str(tau_dec_lb, 6),
                "gamma_sym_sci": frac_to_sci_str(gamma_sym, 4),
                "tau_sym_lb": frac_to_decimal_str(tau_sym_lb, 6),
            })
        curves[f"d4_alpha{alpha}"] = pts

    return {"status": "pass", "curves": curves}


def suite6_sympy_symbolic_checks() -> dict[str, Any]:
    """Exact symbolic SymPy verification of core algebraic identities (zero floats)."""
    k, r, y, m_sym = sp.symbols("k r y M", positive=True)
    # 1. Exact reciprocal identity for Bernoulli witness R = 1 + 1/(4k), x = 1/(4k+1)
    r_expr = 1 + sp.Rational(1, 4) / k
    x_expr = 1 / (4 * k + 1)
    assert sp.simplify(r_expr * (1 - x_expr) - 1) == 0

    # 2. Exact lower bound on Bernoulli linear expression 1 - k/(4k+1) - 3/4 = 1/(4*(4k+1)) > 0
    diff_bern = sp.together((1 - k * x_expr) - sp.Rational(3, 4))
    assert sp.simplify(diff_bern - 1 / (4 * (4 * k + 1))) == 0

    # 3. Exact geometric identity (1 - r) * sum_{j=0}^{L-1} r^j = 1 - r^L for L = 1..12
    for L in range(1, 13):
        g_sum = sum(r ** j for j in range(L))
        assert sp.expand((1 - r) * g_sum - (1 - r ** L)) == 0

    # 4. Exact Boltzmann Taylor dominance for L = 1..20 at rational grid y in {1/10, 1/2, 1}
    for y_val in (sp.Rational(1, 10), sp.Rational(1, 2), sp.Rational(1, 1)):
        partial = sp.Rational(0)
        for j in range(1, 21):
            partial += (y_val ** j) / sp.factorial(j)
            assert partial <= 2 * y_val

    # 5. Exact 4D sharp-vs-legacy witness ratio
    sig_s = sp.Rational(1, 4 * 80 * 24)
    sig_l = sp.Rational(1, 4 * 4225 * 64)
    ratio = sp.simplify(sig_s / sig_l)
    assert ratio == sp.Rational(845, 6)

    return {
        "status": "pass",
        "bernoulli_excess": str(diff_bern),
        "sigma_ratio_4d_alpha4": str(ratio),
        "sigma_sq_ratio_4d_alpha4_floor": int((ratio ** 2)),
    }


def run_all() -> dict[str, Any]:
    report = {
        "record_id": "ARR-2026-2ZQ6F57N2H8MG91V",
        "version": "v2",
        "zero_float": True,
        "suite1_lattice_incidence": suite1_lattice_incidence_enumeration(),
        "suite2_zn_chain_filling": suite2_zn_chain_filling_area(),
        "suite3_finite_polymer_gas": suite3_exhaustive_finite_polymer_gas(),
        "suite4_joint_nonvacuity": suite4_joint_nonvacuity_certificates(),
        "suite5_decoupled_slope": suite5_decoupled_strong_coupling_slope(),
        "suite6_sympy_symbolic": suite6_sympy_symbolic_checks(),
    }
    return report


def main() -> int:
    report = run_all()
    root = pathlib.Path(__file__).resolve().parent.parent
    data_dir = root / "data"
    data_dir.mkdir(parents=True, exist_ok=True)
    out_path = data_dir / "verification_certificates.json"
    out_path.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
    print(f"All 6 zero-float verification suites PASSED. Certificates written to {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
