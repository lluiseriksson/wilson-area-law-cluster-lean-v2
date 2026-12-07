import WilsonAreaLaw

/-!
# AuditAxioms: Kernel Axiom Oracle for WilsonAreaLaw (ARR-2026-2ZQ6F57N2H8MG91V v2)

Prints the exact Lean 4.36.0 kernel axiom footprint for all 30 exported theorems.
Expected: only subsets of `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`,
zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms.
-/

#print axioms WilsonAreaLaw.sharp_incidence_pos
#print axioms WilsonAreaLaw.sharp_beats_legacy_incidence
#print axioms WilsonAreaLaw.forbidden_set_cardinality_bound
#print axioms WilsonAreaLaw.rect_perimeter_area_ratio
#print axioms WilsonAreaLaw.torus_min_area_eq_interior
#print axioms WilsonAreaLaw.chain_area_selection_bound
#print axioms WilsonAreaLaw.fact_ge_two_pow_pred
#print axioms WilsonAreaLaw.fpow_order_properties
#print axioms WilsonAreaLaw.geom_partial_sum_le
#print axioms WilsonAreaLaw.polymer_tree_sum_le
#print axioms WilsonAreaLaw.bernoulli_one_sub_pow_ge
#print axioms WilsonAreaLaw.one_plus_inv_four_k_pow_lt
#print axioms WilsonAreaLaw.exp_minus_one_partial_sum_le
#print axioms WilsonAreaLaw.abs_sub_ge_one_sub
#print axioms WilsonAreaLaw.single_step_ratio_closure
#print axioms WilsonAreaLaw.dobrushin_closure_of_kp_bound
#print axioms WilsonAreaLaw.z_ratio_telescoping_step
#print axioms WilsonAreaLaw.finite_volume_z_nonzero_and_ratio_uniform
#print axioms WilsonAreaLaw.pinned_gas_product_bound
#print axioms WilsonAreaLaw.pinned_term_area_split
#print axioms WilsonAreaLaw.volume_uniform_wilson_area_law_decoupled
#print axioms WilsonAreaLaw.volume_uniform_wilson_area_law_symmetric
#print axioms WilsonAreaLaw.area_law_to_manifest_decay
#print axioms WilsonAreaLaw.legacy_v1_window_implies_sharp_window
#print axioms WilsonAreaLaw.joint_window_witness_valid_all_d_alpha
#print axioms WilsonAreaLaw.joint_window_strict_decay_bound
#print axioms WilsonAreaLaw.decoupled_strong_coupling_linear_scaling
#print axioms WilsonAreaLaw.exact_boltzmann_delta_witness
#print axioms WilsonAreaLaw.su3_4d_rect_certified_witness
#print axioms WilsonAreaLaw.su3_4d_sharp_vs_legacy_gain
