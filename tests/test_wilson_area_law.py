"""Pytest suite for ARR-2026-2ZQ6F57N2H8MG91V (v2) exact zero-float verification.

All tests use strictly exact integer, Fraction, and SymPy Rational arithmetic.
License: MIT
"""
from __future__ import annotations

import pathlib
import sys
from fractions import Fraction

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit
import exact_verify


def test_ast_zero_float_audit_passes() -> None:
    assert ast_zero_float_audit.main() == 0


def test_lattice_incidence_and_homology() -> None:
    s1 = exact_verify.suite1_lattice_incidence_enumeration()
    assert s1["status"] == "pass"
    assert len(s1["lattices_enumerated"]) == 4

    s2 = exact_verify.suite2_zn_chain_filling_area()
    assert s2["status"] == "pass"
    assert len(s2["torus_homology_checks"]) == 6


def test_exhaustive_finite_polymer_gas_and_factorization() -> None:
    s3 = exact_verify.suite3_exhaustive_finite_polymer_gas()
    assert s3["status"] == "pass"
    assert s3["subsets_checked"] == 64
    assert s3["pinning_identity_checks"] == 192
    assert s3["loop_tagged_factorization_exact_match"] is True


def test_joint_nonvacuity_and_4d_su3_gain() -> None:
    s4 = exact_verify.suite4_joint_nonvacuity_certificates()
    assert s4["status"] == "pass"
    certs = s4["certificates"]
    assert len(certs) == 15

    # Check exact 4D alpha=4 values matching Lean Theorems 29-30
    rec = [c for c in certs if c["d"] == 4 and c["alpha"] == 4][0]
    assert rec["sharp"]["R"] == "97/96"
    assert rec["sharp"]["sigma"] == "1/7680"
    assert rec["sigma_gain_exact"] == "845/6"


def test_decoupled_slope_and_sympy_identities() -> None:
    s5 = exact_verify.suite5_decoupled_strong_coupling_slope()
    assert s5["status"] == "pass"
    # Verify decoupled string tension strictly exceeds symmetric bound for smaller coupling
    pts = s5["curves"]["d4_alpha4"]
    tau_dec_deep = Fraction(pts[-1]["tau_dec_lb"])
    tau_sym_deep = Fraction(pts[-1]["tau_sym_lb"])
    assert tau_dec_deep > tau_sym_deep + Fraction(4, 1)

    s6 = exact_verify.suite6_sympy_symbolic_checks()
    assert s6["status"] == "pass"
    assert s6["sigma_ratio_4d_alpha4"] == "845/6"
    assert s6["sigma_sq_ratio_4d_alpha4_floor"] == 19834
