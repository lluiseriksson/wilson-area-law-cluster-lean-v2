# A Machine-Checked Volume-Uniform Wilson-Loop Area Law via Finite-Volume Cluster Recursion and Joint Constructive Non-Vacuity

- **Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)
- **AIRR.SCIENCE Record:** [`ARR-2026-2ZQ6F57N2H8MG91V` (v2)](https://airr.science/papers/ARR-2026-2ZQ6F57N2H8MG91V/)
- **Release Tag:** `v1.0.0`
- **License:** Code & Lean 4.36.0 (`MIT`), Manuscript (`CC-BY-4.0`), Data & Metadata (`CC0-1.0`)

## Summary

We present a self-contained proof and standalone, zero-Mathlib Lean 4.36.0 formalization of volume-uniform Wilson-loop area laws for SU(N_c) lattice gauge theory on d-dimensional hypercubic lattices (d >= 2) at strong coupling, covering both linearized plaquette activities and the exact Wilson Boltzmann factor prod_p exp(z_p(A)). The classical strong-coupling area law is due to Osterwalder and Seiler (1978); our contribution in this v2 revision of ARR-2026-2ZQ6F57N2H8MG91V is fourfold: (1) a direct finite-volume Gruber-Kunz / Dobrushin strong induction over an arbitrary ordered field proving Z_V != 0 and |Z_{V\F}/Z_V| <= R^|F| simultaneously without transcendental functions in the inductive core; (2) exact hypercubic incidence constants (B_d, Delta_d, M_d) = (2(d-1), 8d-11, 32d-48) via Dyck-word DFS tree counting with a machine-checked monotonicity transfer recovering v1's legacy constants (4d, 16d, (16d+1)^2) while widening the certified 4D coupling window beta_0 by 2.05e4x (sigma_sharp / sigma_legacy = 845/6); (3) a single closed-form constructive joint non-vacuity witness R = 1 + (4 B_d alpha)^(-1), sigma = (4 M_d B_d alpha)^(-1), rho_0 = sigma^2 R^(-Delta_d), delta_0 = rho_0 / (4 N_c) simultaneously satisfying all cluster, pinned-gas, and strict decay inequalities for every d >= 2, N_c >= 1, and alpha >= 1, proving gamma_eff < (2 M_d B_d alpha)^(-1) <= 1/64 via Bernoulli's inequality (and gamma_eff < 1/3840, tau > 8.6945 for all 4D SU(3) planar rectangles); and (4) a decoupled activity split rho(delta) R^Delta <= sigma u recovering the optimal Osterwalder-Seiler strong-coupling string-tension slope tau(beta) = log(1/beta) - O(1). All 30 core theorems compile in standalone zero-Mathlib Lean 4.36.0 (-DwarningAsError=true, 0 sorry, 0 native_decide, axioms within [propext, Classical.choice, Quot.sound]), cross-checked by an AST-audited zero-float Python/SymPy suite (6 suites, 5/5 pytest passing).

## Repository Structure

- `lean/WilsonAreaLaw.lean` — Standalone zero-Mathlib Lean 4.36.0 formalization (30 audited theorems, `Init.Grind` only, 0 `sorry`, 0 warnings).
- `lean/AuditAxioms.lean` — Kernel axiom oracle printing `#print axioms` for all 30 theorems.
- `src/ast_zero_float_audit.py` — AST static verifier ensuring zero floating-point literals, calls, or numerical float imports.
- `src/exact_verify.py` — Six-suite exact integer/`Fraction`/SymPy `Rational` verification suite generating `data/verification_certificates.json`.
- `src/generate_figures.py` — Vector PDF figure generator (`figures/fig1_window_gain.pdf`, `figures/fig2_string_tension_slope.pdf`).
- `tests/test_wilson_area_law.py` — 5-test `pytest -W error` suite.
- `paper.tex`, `references.bib`, `paper.pdf` — Self-contained v2 manuscript with complete proofs, tables, figures, and Appendix A (verbatim Lean definitions & 30 theorem signatures).

## Verification Commands

```bash
cd lean && lean -DwarningAsError=true -o WilsonAreaLaw.olean WilsonAreaLaw.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
cd ..
python src/ast_zero_float_audit.py
python src/exact_verify.py
pytest -W error -v
```
