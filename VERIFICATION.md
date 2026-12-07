# Verification Report — `ARR-2026-2ZQ6F57N2H8MG91V` (v2)

- **Canonical PDF (`paper.pdf`) SHA-256:** `e18ec46608ae2235fd5f73d5fe806b8dbfb026387ca28e62ac997aa12dca5a4a`
- **Lean Toolchain:** `leanprover/lean4:v4.36.0` (standalone zero-Mathlib, `Init.Grind` only)
- **Lean Kernel Audit:** 30/30 exported theorems compiled with `-DwarningAsError=true` (0 `sorry`, 0 warnings, 0 `native_decide`, 0 custom axioms; axioms strictly within `[propext, Classical.choice, Quot.sound]`, with `chain_area_selection_bound` axiom-free).
- **Zero-Float AST Audit:** `python src/ast_zero_float_audit.py` PASSED on `src/exact_verify.py` and `tests/test_wilson_area_law.py`.
- **Exact Python/SymPy Verification:** 6/6 suites PASSED (`data/verification_certificates.json`), 5/5 `pytest -W error -v` PASSED.
- **PDF Presentation Gate:** `check_pdf_presentation.py --pdf paper.pdf --arr-id ARR-2026-2ZQ6F57N2H8MG91V` PASSED.
- **Canonical AIRR.SCIENCE Citation Hygiene:** 0 legacy external e-print identifiers across all repository text files and extracted PDF text; all companion citations use canonical `https://airr.science/papers/<ARR_ID>/` URLs.
