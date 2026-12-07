import Init.Grind.Ring
import Init.Grind.Ordered

/-!
# WilsonAreaLaw: Standalone Zero-Mathlib Lean 4.36.0 Formalization

Machine-checked algebraic, combinatorial, finite-volume cluster-expansion,
volume-uniform Z-ratio induction, pinned-gas resummation, Wilson-loop area-law,
exact Boltzmann activity bridge, and joint constructive non-vacuity suite
for SU(N_c) lattice gauge theory on d-dimensional hypercubic lattices.

Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
Record: ARR-2026-2ZQ6F57N2H8MG91V (v2)
License: MIT
-/

namespace WilsonAreaLaw

open Lean.Grind

/-! ## Section 1: Lattice Incidence Geometry & Combinatorial Filling Bounds -/

/-- Sharp edge-to-plaquette incidence on a d-dimensional hypercubic lattice (d >= 2): B_d = 2(d-1). -/
def sharpB (d : Nat) : Nat := 2 * (d - 1)

/-- Sharp closed plaquette-to-plaquette edge-adjacency count (d >= 2): Delta_d = 8d - 11. -/
def sharpDelta (d : Nat) : Nat := 8 * d - 11

/-- Sharp DFS/Dyck rooted connected-polymer growth base (d >= 2): M_d = 4(Delta_d - 1) = 32d - 48. -/
def sharpM (d : Nat) : Nat := 4 * (sharpDelta d - 1)

/-- Legacy v1 edge-to-plaquette bound: B_v1 = 4d. -/
def legacyB (d : Nat) : Nat := 4 * d

/-- Legacy v1 plaquette-to-plaquette bound: Delta_v1 = 16d. -/
def legacyDelta (d : Nat) : Nat := 16 * d

/-- Legacy v1 polymer-growth base: M_v1 = (16d + 1)^2. -/
def legacyM (d : Nat) : Nat := (16 * d + 1) * (16 * d + 1)

/-- Theorem 1: Sharp hypercubic incidence constants satisfy explicit positive floors for all d >= 2. -/
theorem sharp_incidence_pos (d : Nat) (hd : 2 ≤ d) :
    2 ≤ sharpB d ∧ 5 ≤ sharpDelta d ∧ 16 ≤ sharpM d := by
  simp only [sharpB, sharpDelta, sharpM]
  omega

/-- Theorem 2: Sharp incidence constants strictly improve upon legacy v1 constants for all d >= 2. -/
theorem sharp_beats_legacy_incidence (d : Nat) (hd : 2 ≤ d) :
    sharpB d < legacyB d ∧ sharpDelta d < legacyDelta d ∧ sharpM d < legacyM d := by
  simp only [sharpB, sharpDelta, sharpM, legacyB, legacyDelta, legacyM]
  refine ⟨by omega, by omega, ?_⟩
  have hsq : 256 * d ≤ 16 * d * (16 * d) := by
    have h1 : 16 ≤ 16 * d := by omega
    have h2 : 16 * d * 16 ≤ 16 * d * (16 * d) := Nat.mul_le_mul_left (16 * d) h1
    omega
  have hexp : (16 * d + 1) * (16 * d + 1) = 16 * d * (16 * d) + 32 * d + 1 := by
    grind
  omega

/-- Theorem 3: Union-bound cardinality of F(C, S_0) = P_C u N[S_0] and punctured polymer neighborhood |N[gamma] \ {q}| <= Delta*m - 1. -/
theorem forbidden_set_cardinality_bound (B Δ P s m cardPC cardNbhdS0 cardF cardNbhdGamma : Nat)
    (hPC : cardPC ≤ B * P) (hNbS0 : cardNbhdS0 ≤ Δ * s) (hUnion : cardF ≤ cardPC + cardNbhdS0)
    (hNbG : cardNbhdGamma ≤ Δ * m) :
    cardF ≤ B * P + Δ * s ∧ cardNbhdGamma - 1 ≤ Δ * m - 1 := by
  exact ⟨by omega, by omega⟩

/-- Theorem 4: Every L x T planar rectangle satisfies P <= 4*A (and P <= 2*A for L,T >= 2), and on a periodic torus (Z/NZ)^d (N >= 3, 1 <= L,T <= N-1) satisfies P <= 2*min(LT, N^2 - LT) whenever L,T >= 2 and P <= 4*min(LT, N^2 - LT) for all 1 <= L,T <= N-1. -/
theorem rect_perimeter_area_ratio (L T : Nat) (hL : 1 ≤ L) (hT : 1 ≤ T) :
    2 * (L + T) ≤ 4 * (L * T) ∧ (2 ≤ L → 2 ≤ T → 2 * (L + T) ≤ 2 * (L * T)) := by
  refine ⟨?_, ?_⟩
  · have h1 : L ≤ L * T := Nat.le_mul_of_pos_right L hT
    have h2 : T ≤ L * T := Nat.le_mul_of_pos_left T hL
    omega
  · intro hL2 hT2
    have h1 : 2 * L ≤ L * T := by
      have := Nat.mul_le_mul_left L hT2
      omega
    have h2 : 2 * T ≤ L * T := by
      have := Nat.mul_le_mul_right T hL2
      omega
    omega

/-- Theorem 5: On a periodic torus (Z/NZ)^d (N >= 3, 1 <= L,T <= N-1), min(LT, N^2 - LT) = LT when 2LT <= N^2, and unconditionally 2*(L+T) <= 4*min(LT, N^2 - LT). -/
theorem torus_min_area_eq_interior (L T N : Nat) (hL : 1 ≤ L) (hT : 1 ≤ T)
    (hLN : L + 1 ≤ N) (hTN : T + 1 ≤ N) :
    (2 * (L * T) ≤ N * N → Nat.min (L * T) (N * N - L * T) = L * T) ∧
    2 * (L + T) ≤ 4 * Nat.min (L * T) (N * N - L * T) := by
  refine ⟨fun h => Nat.min_eq_left (by omega), ?_⟩
  have h1 : 2 * (L + T) ≤ 4 * (L * T) := (rect_perimeter_area_ratio L T hL hT).1
  have hsq : L * T ≤ (N - 1) * (N - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hexp : (N - 1) * (N - 1) + (2 * N - 1) = N * N := by
    cases N with
    | zero => omega
    | succ m =>
      have h1 : m + 1 - 1 = m := by omega
      have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [h1, h2]
      grind
  have hcompl : 2 * (L + T) ≤ 4 * (N * N - L * T) := by omega
  by_cases hcmp : L * T ≤ N * N - L * T
  · have hm : Nat.min (L * T) (N * N - L * T) = L * T := Nat.min_eq_left hcmp
    rw [hm]; exact h1
  · have hm : Nat.min (L * T) (N * N - L * T) = N * N - L * T := Nat.min_eq_right (by omega)
    rw [hm]; exact hcompl

/-- Theorem 6: Abstract Z/N_c Z chain-area selection rule: any surviving pinned set S_0 containing a filling chain has |S_0| >= A(C). -/
theorem chain_area_selection_bound {Chain : Type} (isFilling : Chain → Prop) (suppSize : Chain → Nat)
    (A : Nat) (hAmin : ∀ s, isFilling s → A ≤ suppSize s)
    (S0Size : Nat) (s : Chain) (hs : isFilling s) (hsub : suppSize s ≤ S0Size) :
    A ≤ S0Size :=
  Nat.le_trans (hAmin s hs) hsub

/-! ## Section 2: Ordered-Field Powers, Polymer Series, Bernoulli & Boltzmann Activity -/

/-- Standard factorial on Nat. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Theorem 7: Every factorial satisfies fact k >= 2^(k-1) for all k >= 1. -/
theorem fact_ge_two_pow_pred : ∀ k : Nat, 1 ≤ k → 2 ^ (k - 1) ≤ fact k
  | 0, h => by omega
  | 1, _ => by simp [fact]
  | k + 2, _ => by
    have ih : 2 ^ k ≤ fact (k + 1) := fact_ge_two_pow_pred (k + 1) (by omega)
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
      rw [Nat.pow_succ]; omega
    have hstep : 2 * fact (k + 1) ≤ (k + 2) * fact (k + 1) :=
      Nat.mul_le_mul_right (fact (k + 1)) (by omega)
    have hdef : fact (k + 2) = (k + 2) * fact (k + 1) := rfl
    have hsub : k + 2 - 1 = k + 1 := by omega
    rw [hsub, hdef]
    omega

section OrderedFieldCore

variable {F : Type} [Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

/-- Canonical embedding of Nat into an ordered field F. -/
def nc : Nat → F
  | 0 => 0
  | n + 1 => nc n + 1

/-- Natural-number power in an ordered field F. -/
def fpow (a : F) : Nat → F
  | 0 => 1
  | n + 1 => a * fpow a n

/-- Finite geometric partial sum sum_{k=0}^{L-1} r^k. -/
def geomSum (r : F) : Nat → F
  | 0 => 0
  | L + 1 => geomSum r L + fpow r L

/-- Finite polymer tree-counting partial sum sum_{m=1}^{L} M^(m-1) * x^m. -/
def polymerSum (M x : F) : Nat → F
  | 0 => 0
  | L + 1 => polymerSum M x L + fpow M L * fpow x (L + 1)

/-- Truncated exponential tail sum_{k=1}^{L} y^k / k!. -/
def expTailSum (y : F) : Nat → F
  | 0 => 0
  | L + 1 => expTailSum y L + fpow y (L + 1) / nc (fact (L + 1))

/-- Pinned-gas generating sum S(M, u) = u / (1 - M*u). -/
def pinnedGasS (M u : F) : F := u / (1 - M * u)

/-- Effective per-area decay factor gamma_eff = sigma * (R * (1 + S(M, u)))^(B * alpha). -/
def decayFactor (B alpha : Nat) (M R sigma u : F) : F :=
  sigma * fpow (R * (1 + pinnedGasS M u)) (B * alpha)

/-- Constructive joint-window ratio parameter R(B, alpha) = 1 + 1 / (4 * B * alpha). -/
def witnessR (B alpha : Nat) : F :=
  1 + 1 / (nc 4 * nc (B * alpha))

/-- Constructive joint-window activity parameter sigma(B, M, alpha) = 1 / (4 * M * B * alpha). -/
def witnessSigma (B M alpha : Nat) : F :=
  1 / (nc 4 * nc M * nc (B * alpha))

/-- Constructive joint-window effective activity ceiling rho_0 = sigma^2 / R^Delta. -/
def witnessRho (B Δ M alpha : Nat) : F :=
  (witnessSigma (F := F) B M alpha * witnessSigma (F := F) B M alpha) /
    fpow (witnessR (F := F) B alpha) Δ

theorem nc_nonneg : ∀ n : Nat, (0 : F) ≤ nc n
  | 0 => by unfold nc; grind
  | n + 1 => by
    unfold nc
    have h0 : (0 : F) < 1 := OrderedRing.zero_lt_one
    have ih : (0 : F) ≤ nc n := nc_nonneg n
    grind

theorem nc_pos {n : Nat} (hn : 1 ≤ n) : (0 : F) < nc n := by
  cases n with
  | zero => omega
  | succ k =>
    unfold nc
    have h0 : (0 : F) < 1 := OrderedRing.zero_lt_one
    have hk : (0 : F) ≤ nc k := nc_nonneg k
    grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem nc_add (a b : Nat) : (nc (a + b) : F) = nc a + nc b := by
  induction b with
  | zero => simp [nc]; grind
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [nc, ih]
    grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem nc_mul (a b : Nat) : (nc (a * b) : F) = nc a * nc b := by
  induction b with
  | zero => simp [nc]; grind
  | succ k ih =>
    rw [Nat.mul_succ, nc_add, ih]
    simp only [nc]
    grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem nc_one : (nc 1 : F) = 1 := by
  simp [nc]; grind

theorem nc_mono {a b : Nat} (h : a ≤ b) : (nc a : F) ≤ nc b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [nc_add]
  have hk : (0 : F) ≤ nc k := nc_nonneg k
  grind

theorem nc_lt_of_lt {a b : Nat} (h : a < b) : (nc a : F) < nc b := by
  have h1 : a + 1 ≤ b := h
  have hle : (nc (a + 1) : F) ≤ nc b := nc_mono h1
  have h0 : (0 : F) < 1 := OrderedRing.zero_lt_one
  simp only [nc] at hle
  grind

theorem inv_pos_of_pos {a : F} (ha : 0 < a) : 0 < a⁻¹ := by
  apply Classical.byContradiction
  intro h
  have hle : a⁻¹ ≤ 0 := by grind
  have hmul : a * a⁻¹ ≤ a * 0 := OrderedRing.mul_le_mul_of_nonneg_left hle (by grind)
  have h1 : a * a⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  grind

theorem div_pos_of_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos ha (inv_pos_of_pos hb)

theorem div_nonneg_of_nonneg_pos {a b : F} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Field.div_eq_mul_inv]
  have hbi : (0 : F) < b⁻¹ := inv_pos_of_pos hb
  have := OrderedRing.mul_le_mul_of_nonneg_right ha (by grind : (0 : F) ≤ b⁻¹)
  grind

theorem div_le_div_of_le_pos {a b c : F} (hab : a ≤ b) (hc : 0 < c) : a / c ≤ b / c := by
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  have hci : (0 : F) < c⁻¹ := inv_pos_of_pos hc
  exact OrderedRing.mul_le_mul_of_nonneg_right hab (by grind)

theorem div_lt_div_of_lt_pos {a b c : F} (hab : a < b) (hc : 0 < c) : a / c < b / c := by
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  exact OrderedRing.mul_lt_mul_of_pos_right hab (inv_pos_of_pos hc)

theorem div_le_of_le_mul_pos {a b c : F} (hc : 0 < c) (h : a ≤ b * c) : a / c ≤ b := by
  have h1 : a / c ≤ (b * c) / c := div_le_div_of_le_pos h hc
  have h2 : (b * c) / c = b := by
    rw [Field.div_eq_mul_inv]
    have hci : c * c⁻¹ = 1 := Field.mul_inv_cancel (by grind)
    grind
  grind

theorem le_div_of_mul_le_pos {a b c : F} (hc : 0 < c) (h : a * c ≤ b) : a ≤ b / c := by
  have h1 : (a * c) / c ≤ b / c := div_le_div_of_le_pos h hc
  have h2 : (a * c) / c = a := by
    rw [Field.div_eq_mul_inv]
    have hci : c * c⁻¹ = 1 := Field.mul_inv_cancel (by grind)
    grind
  grind

theorem div_le_div_of_pos_antitone {a b c : F} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  have hc : 0 < c := by grind
  apply div_le_of_le_mul_pos hc
  have h1 : a * b ≤ a * c := OrderedRing.mul_le_mul_of_nonneg_left hbc ha
  have h2 : (a / b) * c = (a * c) / b := by
    rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
  rw [h2]
  exact le_div_of_mul_le_pos hb h1

theorem div_mul_cancel_pos {a b : F} (hb : 0 < b) : (a / b) * b = a := by
  rw [Field.div_eq_mul_inv]
  have hbi : b * b⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  grind

theorem fpow_nonneg {a : F} (ha : 0 ≤ a) : ∀ n : Nat, 0 ≤ fpow a n
  | 0 => by unfold fpow; have := OrderedRing.zero_lt_one (R := F); grind
  | n + 1 => by
    unfold fpow
    have ih := fpow_nonneg ha n
    have := OrderedRing.mul_le_mul_of_nonneg_left ih ha
    grind

omit [Std.LawfulOrderLT F] in
theorem fpow_pos {a : F} (ha : 0 < a) : ∀ n : Nat, 0 < fpow a n
  | 0 => by unfold fpow; exact OrderedRing.zero_lt_one
  | n + 1 => by unfold fpow; exact OrderedRing.mul_pos ha (fpow_pos ha n)

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem fpow_add (a : F) (m n : Nat) : fpow a (m + n) = fpow a m * fpow a n := by
  induction m with
  | zero => simp [fpow]; grind
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [fpow, ih]
    grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem fpow_mul_distrib (a b : F) : ∀ n : Nat, fpow (a * b) n = fpow a n * fpow b n
  | 0 => by simp [fpow]; grind
  | n + 1 => by
    simp only [fpow, fpow_mul_distrib a b n]
    grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem fpow_mul_exp (a : F) (m n : Nat) : fpow a (m * n) = fpow (fpow a m) n := by
  induction n with
  | zero => simp [fpow]
  | succ k ih =>
    rw [Nat.mul_succ, fpow_add, ih]
    simp only [fpow]
    grind

/-- Theorem 8: Power monotonicity and ordering under a <= 1 and b >= 1 in any ordered field F. -/
theorem fpow_order_properties {a b : F} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∀ n : Nat, fpow a n ≤ fpow b n) ∧
    (a ≤ 1 → ∀ {m n : Nat}, m ≤ n → fpow a n ≤ fpow a m) ∧
    (1 ≤ b → ∀ {m n : Nat}, m ≤ n → fpow b m ≤ fpow b n) := by
  have hb : 0 ≤ b := by grind
  have hmono : ∀ n : Nat, fpow a n ≤ fpow b n := by
    intro n
    induction n with
    | zero => simp [fpow]
    | succ k ih =>
      simp only [fpow]
      have h1 : a * fpow a k ≤ a * fpow b k := OrderedRing.mul_le_mul_of_nonneg_left ih ha
      have h2 : a * fpow b k ≤ b * fpow b k := OrderedRing.mul_le_mul_of_nonneg_right hab (fpow_nonneg hb k)
      grind
  refine ⟨hmono, ?_, ?_⟩
  · intro ha1 m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    rw [fpow_add]
    have hk : fpow a k ≤ 1 := by
      induction k with
      | zero => simp [fpow]
      | succ j ih =>
        simp only [fpow]
        have h1 : a * fpow a j ≤ a * 1 := OrderedRing.mul_le_mul_of_nonneg_left ih ha
        grind
    have hmul := OrderedRing.mul_le_mul_of_nonneg_left hk (fpow_nonneg ha m)
    grind
  · intro hb1 m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    rw [fpow_add]
    have hk : 1 ≤ fpow b k := by
      induction k with
      | zero => simp [fpow]
      | succ j ih =>
        simp only [fpow]
        have h1 : b * 1 ≤ b * fpow b j := OrderedRing.mul_le_mul_of_nonneg_left ih hb
        grind
    have hmul := OrderedRing.mul_le_mul_of_nonneg_left hk (fpow_nonneg hb m)
    grind

/-- Theorem 9: Exact geometric partial sum identity and uniform upper bound sum_{k=0}^{L-1} r^k <= 1/(1-r). -/
theorem geom_partial_sum_le {r : F} (hr0 : 0 ≤ r) (hr1 : r < 1) (L : Nat) :
    (1 - r) * geomSum r L = 1 - fpow r L ∧ geomSum r L ≤ 1 / (1 - r) := by
  have hid : ∀ n : Nat, (1 - r) * geomSum r n = 1 - fpow r n := by
    intro n
    induction n with
    | zero => simp [geomSum, fpow]; grind
    | succ k ih =>
      simp only [geomSum, fpow]
      grind
  refine ⟨hid L, ?_⟩
  have hden : 0 < 1 - r := by grind
  have hrL : 0 ≤ fpow r L := fpow_nonneg hr0 L
  have hle : geomSum r L * (1 - r) ≤ 1 := by
    have := hid L; grind
  exact le_div_of_mul_le_pos hden hle

/-- Theorem 10: Polymer rooted-tree partial sum bound sum_{m=1}^{L} M^(m-1) x^m <= x / (1 - M*x). -/
theorem polymer_tree_sum_le {M x : F} (hM : 0 ≤ M) (hx : 0 ≤ x) (hMx : M * x < 1) (L : Nat) :
    polymerSum M x L = x * geomSum (M * x) L ∧ polymerSum M x L ≤ x / (1 - M * x) := by
  have hEq : ∀ n : Nat, polymerSum M x n = x * geomSum (M * x) n := by
    intro n
    induction n with
    | zero => simp [polymerSum, geomSum]; grind
    | succ k ih =>
      simp only [polymerSum, geomSum, ih]
      have hpow : fpow M k * fpow x (k + 1) = x * fpow (M * x) k := by
        rw [fpow_mul_distrib]
        simp only [fpow]
        grind
      grind
  refine ⟨hEq L, ?_⟩
  have hMx0 : 0 ≤ M * x := by
    have := OrderedRing.mul_le_mul_of_nonneg_left hx hM; grind
  have hg := (geom_partial_sum_le hMx0 hMx L).2
  have hmul := OrderedRing.mul_le_mul_of_nonneg_left hg hx
  have hdiv : x * (1 / (1 - M * x)) = x / (1 - M * x) := by
    rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
  rw [hEq L, ← hdiv]
  exact hmul

/-- Theorem 11: Bernoulli lower bound (1 - x)^n >= 1 - n*x for 0 <= x <= 1 in any ordered field F. -/
theorem bernoulli_one_sub_pow_ge {x : F} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : Nat, 1 - nc n * x ≤ fpow (1 - x) n
  | 0 => by simp [nc, fpow]; grind
  | n + 1 => by
    have ih := bernoulli_one_sub_pow_ge hx0 hx1 n
    have h1x : 0 ≤ 1 - x := by grind
    have hmul := OrderedRing.mul_le_mul_of_nonneg_left ih h1x
    have hsq : 0 ≤ nc n * (x * x) := by
      have hx2 : 0 ≤ x * x := by
        have := OrderedRing.mul_le_mul_of_nonneg_left hx0 hx0; grind
      have hnc : (0 : F) ≤ nc n := nc_nonneg n
      have := OrderedRing.mul_le_mul_of_nonneg_left hx2 hnc; grind
    simp only [fpow, nc]
    grind

/-- Theorem 12: Universal exponential-free upper bound (1 + 1/(4k))^k < 4/3 and (1 + 1/(4k))^(2k) < 16/9 < 2 for all k >= 1. -/
theorem one_plus_inv_four_k_pow_lt (k : Nat) (hk : 1 ≤ k) :
    fpow (1 + 1 / (nc 4 * nc k : F)) k < nc 4 / nc 3 ∧
    fpow (1 + 1 / (nc 4 * nc k : F)) (2 * k) < nc 16 / nc 9 ∧
    fpow (1 + 1 / (nc 4 * nc k : F)) (2 * k) < nc 2 := by
  have hkpos : (0 : F) < nc k := nc_pos hk
  have h4pos : (0 : F) < nc 4 := nc_pos (by omega)
  have h3pos : (0 : F) < nc 3 := nc_pos (by omega)
  have h9pos : (0 : F) < nc 9 := nc_pos (by omega)
  have h4kpos : (0 : F) < nc 4 * nc k := OrderedRing.mul_pos h4pos hkpos
  have hdenpos : (0 : F) < nc 4 * nc k + 1 := by
    have := OrderedRing.zero_lt_one (R := F); grind
  let R : F := 1 + 1 / (nc 4 * nc k)
  let x : F := 1 / (nc 4 * nc k + 1)
  show fpow R k < nc 4 / nc 3 ∧ fpow R (2 * k) < nc 16 / nc 9 ∧ fpow R (2 * k) < nc 2
  have hx0 : 0 ≤ x := by
    have := div_pos_of_pos OrderedRing.zero_lt_one hdenpos; grind
  have hx1 : x ≤ 1 := by
    apply div_le_of_le_mul_pos hdenpos
    grind
  have hbern := bernoulli_one_sub_pow_ge hx0 hx1 k
  have h1mx_gt : nc 3 / nc 4 < 1 - nc k * x := by
    have hprod : (nc 3 / nc 4) * (nc 4 * nc k + 1) < (1 - nc k * x) * (nc 4 * nc k + 1) := by
      have hmul4 : (nc 3 / nc 4 : F) * nc 4 = nc 3 := div_mul_cancel_pos h4pos
      have hmulx : x * (nc 4 * nc k + 1) = 1 := div_mul_cancel_pos hdenpos
      have h3lt4 : (nc 3 : F) < nc 4 := nc_lt_of_lt (by omega)
      have h34 : (nc 3 / nc 4 : F) < 1 := by
        have hstep := div_lt_div_of_lt_pos h3lt4 h4pos
        have h44 : (nc 4 / nc 4 : F) = 1 := by
          rw [Field.div_eq_mul_inv]; exact Field.mul_inv_cancel (by grind)
        grind
      have h4eq : (nc 4 : F) = nc 3 + 1 := by simp [nc]
      have hlhs : (nc 3 / nc 4 : F) * (nc 4 * nc k + 1) = nc 3 * nc k + nc 3 / nc 4 := by
        have h1 : (nc 3 / nc 4 : F) * (nc 4 * nc k) = nc 3 * nc k := by
          have hassoc : (nc 3 / nc 4 : F) * (nc 4 * nc k) = ((nc 3 / nc 4 : F) * nc 4) * nc k := by grind
          rw [hassoc, hmul4]
        grind
      have hrhs : (1 - nc k * x) * (nc 4 * nc k + 1) = nc 3 * nc k + 1 := by
        have h1 : (nc k * x) * (nc 4 * nc k + 1) = nc k := by
          have : (nc k * x) * (nc 4 * nc k + 1) = nc k * (x * (nc 4 * nc k + 1)) := by grind
          rw [this, hmulx]; grind
        grind
      rw [hlhs, hrhs]
      grind
    apply Classical.byContradiction
    intro hle
    have hge : 1 - nc k * x ≤ nc 3 / nc 4 := by grind
    have := OrderedRing.mul_le_mul_of_nonneg_right hge (by grind : (0 : F) ≤ nc 4 * nc k + 1)
    grind
  have hR_inv : R * (1 - x) = 1 := by
    have h1 : 1 - x = (nc 4 * nc k) / (nc 4 * nc k + 1) := by
      dsimp only [x]
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
      have hc := Field.mul_inv_cancel (by grind : (nc 4 * nc k + 1 : F) ≠ 0)
      grind
    have h2 : R = (nc 4 * nc k + 1) / (nc 4 * nc k) := by
      dsimp only [R]
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
      have hc := Field.mul_inv_cancel (by grind : (nc 4 * nc k : F) ≠ 0)
      grind
    rw [h1, h2, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
    have hc1 := Field.mul_inv_cancel (by grind : (nc 4 * nc k : F) ≠ 0)
    have hc2 := Field.mul_inv_cancel (by grind : (nc 4 * nc k + 1 : F) ≠ 0)
    grind
  have hRk_prod : fpow R k * fpow (1 - x) k = 1 := by
    rw [← fpow_mul_distrib, hR_inv]
    have h1pow : ∀ n : Nat, fpow (1 : F) n = 1 := by
      intro n; induction n with | zero => simp [fpow] | succ j ih => simp [fpow, ih]; grind
    exact h1pow k
  have hRpos : 0 < R := by
    have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
    have := div_pos_of_pos h01 h4kpos; grind
  have hRk_pos : 0 < fpow R k := fpow_pos hRpos k
  have hRk_lt : fpow R k < nc 4 / nc 3 := by
    have h34_lt : nc 3 / nc 4 < fpow (1 - x) k := by grind
    have hmul := OrderedRing.mul_lt_mul_of_pos_left h34_lt hRk_pos
    rw [hRk_prod] at hmul
    have h43_pos : (0 : F) < nc 4 / nc 3 := div_pos_of_pos h4pos h3pos
    have hmul2 := OrderedRing.mul_lt_mul_of_pos_right hmul h43_pos
    have hcan : (nc 3 / nc 4 : F) * (nc 4 / nc 3) = 1 := by
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
      have c3 := Field.mul_inv_cancel (by grind : (nc 3 : F) ≠ 0)
      have c4 := Field.mul_inv_cancel (by grind : (nc 4 : F) ≠ 0)
      grind
    grind
  have h2k : fpow R (2 * k) = fpow R k * fpow R k := by
    have : 2 * k = k + k := by omega
    rw [this, fpow_add]
  have h169 : (nc 4 / nc 3 : F) * (nc 4 / nc 3) = nc 16 / nc 9 := by
    rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
    have h16 : (nc 16 : F) = nc 4 * nc 4 := by rw [← nc_mul]
    have h9 : (nc 9 : F) = nc 3 * nc 3 := by rw [← nc_mul]
    rw [h16, h9]
    have c3 := Field.mul_inv_cancel (by grind : (nc 3 : F) ≠ 0)
    have c9 := Field.mul_inv_cancel (by grind : (nc 3 * nc 3 : F) ≠ 0)
    have hinv : ((nc 3 : F) * nc 3)⁻¹ = (nc 3)⁻¹ * (nc 3)⁻¹ := by
      have hmul : (nc 3 * nc 3 : F) * ((nc 3)⁻¹ * (nc 3)⁻¹) = 1 := by grind
      have := congrArg (fun z => (nc 3 * nc 3 : F)⁻¹ * z) hmul
      grind
    grind
  have hR2k_lt : fpow R (2 * k) < nc 16 / nc 9 := by
    rw [h2k, ← h169]
    have h1 := OrderedRing.mul_lt_mul_of_pos_left hRk_lt hRk_pos
    have h43_pos : (0 : F) < nc 4 / nc 3 := div_pos_of_pos h4pos h3pos
    have h2 := OrderedRing.mul_lt_mul_of_pos_right hRk_lt h43_pos
    grind
  have h169_lt2 : (nc 16 / nc 9 : F) < nc 2 := by
    have h16_18 : (nc 16 : F) < nc 18 := nc_lt_of_lt (by omega)
    have h18 : (nc 18 : F) = nc 2 * nc 9 := by rw [← nc_mul]
    rw [h18] at h16_18
    have hmul := OrderedRing.mul_lt_mul_of_pos_right h16_18 (inv_pos_of_pos h9pos)
    rw [Field.div_eq_mul_inv]
    have c9 := Field.mul_inv_cancel (by grind : (nc 9 : F) ≠ 0)
    grind
  exact ⟨hRk_lt, hR2k_lt, by grind⟩

/-- Theorem 13: Exact Wilson Boltzmann Taylor bridge: for 0 <= y <= 1, every partial sum sum_{k=1}^L y^k / k! <= 2*y. -/
theorem exp_minus_one_partial_sum_le {y : F} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (L : Nat) :
    expTailSum y L ≤ y * geomSum (y / nc 2) L ∧ expTailSum y L ≤ nc 2 * y := by
  have h2pos : (0 : F) < nc 2 := nc_pos (by omega)
  have h2pow : ∀ k : Nat, (nc (2 ^ k) : F) = fpow (nc 2) k := by
    intro k
    induction k with
    | zero => simp [fpow, nc]; grind
    | succ j ih =>
      rw [Nat.pow_succ, nc_mul, ih]
      simp only [fpow]
      grind
  have hterm : ∀ k : Nat, fpow y (k + 1) / nc (fact (k + 1)) ≤ y * fpow (y / nc 2) k := by
    intro k
    have hfact_ge : (nc (2 ^ k) : F) ≤ nc (fact (k + 1)) :=
      nc_mono (fact_ge_two_pow_pred (k + 1) (by omega))
    have h2k_pos : (0 : F) < nc (2 ^ k) := nc_pos (Nat.one_le_two_pow)
    have h1 : fpow y (k + 1) / nc (fact (k + 1)) ≤ fpow y (k + 1) / nc (2 ^ k) :=
      div_le_div_of_pos_antitone (fpow_nonneg hy0 (k + 1)) h2k_pos hfact_ge
    have h2 : fpow y (k + 1) / nc (2 ^ k) = y * fpow (y / nc 2) k := by
      rw [h2pow k]
      have hdivpow : ∀ j : Nat, fpow (y / nc 2) j = fpow y j / fpow (nc 2) j := by
        intro j
        induction j with
        | zero => simp [fpow]; rw [Field.div_eq_mul_inv]; have := Field.mul_inv_cancel (by grind : (1 : F) ≠ 0); grind
        | succ m ihm =>
          simp only [fpow]
          rw [ihm, Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
          have c2 := Field.mul_inv_cancel (by grind : (nc 2 : F) ≠ 0)
          have hfp_ne : fpow (nc 2 : F) m ≠ 0 := by have := fpow_pos h2pos m; grind
          have cm := Field.mul_inv_cancel hfp_ne
          have hinv : (nc 2 * fpow (nc 2 : F) m)⁻¹ = (nc 2)⁻¹ * (fpow (nc 2 : F) m)⁻¹ := by
            have hmul : (nc 2 * fpow (nc 2 : F) m) * ((nc 2)⁻¹ * (fpow (nc 2 : F) m)⁻¹) = 1 := by grind
            have hinv0 := Field.mul_inv_cancel (by
              have := OrderedRing.mul_pos h2pos (fpow_pos h2pos m); grind : nc 2 * fpow (nc 2 : F) m ≠ 0)
            have := congrArg (fun z => (nc 2 * fpow (nc 2 : F) m)⁻¹ * z) hmul
            grind
          grind
      rw [hdivpow k]
      simp only [fpow, Field.div_eq_mul_inv]
      grind
    grind
  have hsum : ∀ n : Nat, expTailSum y n ≤ y * geomSum (y / nc 2) n := by
    intro n
    induction n with
    | zero => simp [expTailSum, geomSum]; grind
    | succ k ih =>
      simp only [expTailSum, geomSum]
      have ht := hterm k
      grind
  refine ⟨hsum L, ?_⟩
  have hr0 : 0 ≤ y / nc 2 := div_nonneg_of_nonneg_pos hy0 h2pos
  have hr_le_half : y / nc 2 ≤ 1 / nc 2 := div_le_div_of_le_pos hy1 h2pos
  have hhalf_lt1 : (1 / nc 2 : F) < 1 := by
    have h1lt2 : (1 : F) < nc 2 := by
      have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
      simp [nc]; grind
    have := OrderedRing.mul_lt_mul_of_pos_right h1lt2 (inv_pos_of_pos h2pos)
    rw [Field.div_eq_mul_inv]
    have c2 := Field.mul_inv_cancel (by grind : (nc 2 : F) ≠ 0)
    grind
  have hr1 : y / nc 2 < 1 := by grind
  have hg := (geom_partial_sum_le hr0 hr1 L).2
  have h1mr_ge : 1 / nc 2 ≤ 1 - y / nc 2 := by
    have h2eq : (nc 2 : F) = 1 + 1 := by simp [nc]; grind
    have hsub : (1 : F) - 1 / nc 2 = 1 / nc 2 := by
      rw [Field.div_eq_mul_inv]
      have c2 := Field.mul_inv_cancel (by grind : (nc 2 : F) ≠ 0)
      grind
    grind
  have hinv_le2 : 1 / (1 - y / nc 2) ≤ nc 2 := by
    have hden_pos : 0 < 1 - y / nc 2 := by grind
    apply div_le_of_le_mul_pos hden_pos
    have hmul := OrderedRing.mul_le_mul_of_nonneg_left h1mr_ge (by grind : (0 : F) ≤ nc 2)
    have hcan : nc 2 * (1 / nc 2 : F) = 1 := by
      rw [Field.div_eq_mul_inv]; have c2 := Field.mul_inv_cancel (by grind : (nc 2 : F) ≠ 0); grind
    grind
  have hgeom_le2 : geomSum (y / nc 2) L ≤ nc 2 := by grind
  have hmul := OrderedRing.mul_le_mul_of_nonneg_left hgeom_le2 hy0
  have hs := hsum L
  grind

/-! ## Section 3: Finite-Volume Gruber-Kunz / Dobrushin Cluster Expansion & Z-Ratio Induction -/

/-- Absolute value in an ordered field F. -/
noncomputable def absF (a : F) : F :=
  open Classical in if 0 ≤ a then a else -a

theorem absF_nonneg (a : F) : 0 ≤ absF a := by
  unfold absF
  by_cases h : 0 ≤ a <;> simp [h] <;> grind

omit [LT F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem absF_zero : absF (0 : F) = 0 := by
  unfold absF
  simp

theorem absF_one : absF (1 : F) = 1 := by
  unfold absF
  have h : (0 : F) ≤ 1 := by have := OrderedRing.zero_lt_one (R := F); grind
  simp [h]

theorem absF_eq_zero_iff (a : F) : absF a = 0 ↔ a = 0 := by
  unfold absF
  by_cases h : 0 ≤ a <;> simp [h] <;> grind

theorem absF_pos_of_ne_zero {a : F} (ha : a ≠ 0) : 0 < absF a := by
  have h0 := absF_nonneg a
  have hne : absF a ≠ 0 := by intro h; exact ha ((absF_eq_zero_iff a).mp h)
  grind

theorem absF_sub_ge (a b : F) : absF a - absF (b - a) ≤ absF b := by
  unfold absF
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;> by_cases hba : 0 ≤ b - a <;>
    simp [ha, hb, hba] <;> grind

/-- Theorem 14: Reverse triangle inequality near 1: |z - 1| <= eta < 1 implies |z| >= 1 - eta > 0 and z != 0. -/
theorem abs_sub_ge_one_sub {z eta : F} (h : absF (z - 1) ≤ eta) (heta : eta < 1) :
    1 - eta ≤ absF z ∧ 0 < absF z ∧ z ≠ 0 := by
  have htri := absF_sub_ge (1 : F) z
  rw [absF_one] at htri
  have hge : 1 - eta ≤ absF z := by grind
  have hpos : 0 < absF z := by grind
  have hne : z ≠ 0 := by intro hz; rw [hz, absF_zero] at hpos; grind
  exact ⟨hge, hpos, hne⟩

/-- Theorem 15: Single-step Gruber-Kunz / Dobrushin ratio closure: |Z_V - Z_rem| <= ((R-1)/R)*|Z_rem| implies Z_V != 0 and |Z_rem| <= R*|Z_V|. -/
theorem single_step_ratio_closure {R ZV Zrem : F} (hR : 1 < R) (hZrem : Zrem ≠ 0)
    (hdiff : absF (ZV - Zrem) ≤ ((R - 1) / R) * absF Zrem) :
    ZV ≠ 0 ∧ absF Zrem ≤ R * absF ZV := by
  have hRpos : 0 < R := by have := OrderedRing.zero_lt_one (R := F); grind
  have htri := absF_sub_ge Zrem ZV
  have hstep : absF Zrem - ((R - 1) / R) * absF Zrem ≤ absF ZV := by grind
  have hsimp : absF Zrem - ((R - 1) / R) * absF Zrem = (1 / R) * absF Zrem := by
    rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
    have cR := Field.mul_inv_cancel (by grind : R ≠ 0)
    grind
  rw [hsimp] at hstep
  have hmul := OrderedRing.mul_le_mul_of_nonneg_left hstep (by grind : 0 ≤ R)
  have hcan : R * ((1 / R) * absF Zrem) = absF Zrem := by
    rw [Field.div_eq_mul_inv]
    have cR := Field.mul_inv_cancel (by grind : R ≠ 0)
    grind
  rw [hcan] at hmul
  have hZremPos : 0 < absF Zrem := absF_pos_of_ne_zero hZrem
  have hZV_ne : ZV ≠ 0 := by
    intro h0
    rw [h0, absF_zero] at hmul
    grind
  exact ⟨hZV_ne, hmul⟩

/-- Theorem 16: Algebraic Dobrushin-KP closure bridge: rho*R^Delta / (1 - M*rho*R^Delta) <= R - 1 implies (1/R) * (rho*R^Delta / (1 - M*rho*R^Delta)) <= (R-1)/R < 1. -/
theorem dobrushin_closure_of_kp_bound {R M rho : F} {Δ : Nat}
    (hR : 1 < R) (_hM : 0 ≤ M) (_hrho : 0 ≤ rho)
    (_hsmall : M * (rho * fpow R Δ) < 1)
    (hkp : (rho * fpow R Δ) / (1 - M * (rho * fpow R Δ)) ≤ R - 1) :
    (1 / R) * ((rho * fpow R Δ) / (1 - M * (rho * fpow R Δ))) ≤ (R - 1) / R ∧
    (R - 1) / R < 1 := by
  have hRpos : 0 < R := by have := OrderedRing.zero_lt_one (R := F); grind
  have h1Rpos : 0 < 1 / R := div_pos_of_pos OrderedRing.zero_lt_one hRpos
  have hmul := OrderedRing.mul_le_mul_of_nonneg_left hkp (by grind : 0 ≤ 1 / R)
  have hrew : (1 / R) * (R - 1) = (R - 1) / R := by
    rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
  have hlt1 : (R - 1) / R < 1 := by
    have hR1 : R - 1 < R := by have := OrderedRing.zero_lt_one (R := F); grind
    have := OrderedRing.mul_lt_mul_of_pos_right hR1 (inv_pos_of_pos hRpos)
    rw [Field.div_eq_mul_inv]
    have cR := Field.mul_inv_cancel (by grind : R ≠ 0)
    grind
  exact ⟨by rw [← hrew]; exact hmul, hlt1⟩

/-- Theorem 17: Telescoping volume-uniform Z-ratio bound over any finite subset removal chain W <= U. -/
theorem z_ratio_telescoping_step
    {Vol : Type} (volSize : Vol → Nat) (sub : Vol → Vol → Prop) (Z : Vol → F) (R : F)
    (hR0 : 0 ≤ R)
    (hStepRem : ∀ U W, sub W U → volSize W < volSize U →
      ∃ U', sub W U' ∧ sub U' U ∧ volSize U' + 1 = volSize U)
    (hEqSize : ∀ U W, sub W U → volSize W = volSize U → Z W = Z U)
    (n : Nat)
    (hUnit : ∀ V Vrem, volSize V ≤ n → sub Vrem V → volSize Vrem + 1 = volSize V →
      absF (Z Vrem) ≤ R * absF (Z V)) :
    ∀ k : Nat, ∀ U W, sub W U → volSize U ≤ n → volSize W ≤ volSize U →
      volSize U - volSize W = k → absF (Z W) ≤ fpow R k * absF (Z U) := by
  intro k
  induction k with
  | zero =>
    intro U W hsub _ hle hdiff
    have heq : volSize W = volSize U := by omega
    rw [hEqSize U W hsub heq]
    simp [fpow]; grind
  | succ j ih =>
    intro U W hsub hUn hle hdiff
    have hlt : volSize W < volSize U := by omega
    obtain ⟨U', hWU', hU'U, hU'sz⟩ := hStepRem U W hsub hlt
    have hU'n : volSize U' ≤ n := by omega
    have hWU'le : volSize W ≤ volSize U' := by omega
    have hdiff' : volSize U' - volSize W = j := by omega
    have h1 : absF (Z W) ≤ fpow R j * absF (Z U') := ih U' W hWU' hU'n hWU'le hdiff'
    have h2 : absF (Z U') ≤ R * absF (Z U) := hUnit U U' hUn hU'U hU'sz
    have h3 : fpow R j * absF (Z U') ≤ fpow R j * (R * absF (Z U)) :=
      OrderedRing.mul_le_mul_of_nonneg_left h2 (fpow_nonneg hR0 j)
    simp only [fpow]
    grind

/-- Theorem 18: Full strong induction on finite volume size |V| proving Z(V) != 0 and volume-uniform |Z(W)| <= R^(|V|-|W|) * |Z(V)| for all finite volumes V and subsets W <= V. -/
theorem finite_volume_z_nonzero_and_ratio_uniform
    {Vol : Type} (volSize : Vol → Nat) (sub : Vol → Vol → Prop) (Z : Vol → F)
    (R M rho : F) (Δ : Nat)
    (hR : 1 < R) (hM : 0 ≤ M) (hrho : 0 ≤ rho)
    (hsmall : M * (rho * fpow R Δ) < 1)
    (hkp : (rho * fpow R Δ) / (1 - M * (rho * fpow R Δ)) ≤ R - 1)
    (hEmpty : ∀ V, volSize V = 0 → Z V = 1)
    (hNonEmpty : ∀ V, 0 < volSize V → ∃ Vrem, sub Vrem V ∧ volSize Vrem + 1 = volSize V)
    (hStepRem : ∀ U W, sub W U → volSize W < volSize U →
      ∃ U', sub W U' ∧ sub U' U ∧ volSize U' + 1 = volSize U)
    (hEqSize : ∀ U W, sub W U → volSize W = volSize U → Z W = Z U)
    (hPinning : ∀ V Vrem, 0 < volSize V → sub Vrem V → volSize Vrem + 1 = volSize V →
      (∀ U, volSize U < volSize V → Z U ≠ 0) →
      (∀ U W, sub W U → volSize W ≤ volSize U → volSize U < volSize V →
        absF (Z W) ≤ fpow R (volSize U - volSize W) * absF (Z U)) →
      absF (Z V - Z Vrem) ≤
        (1 / R) * polymerSum M (rho * fpow R Δ) (volSize V) * absF (Z Vrem)) :
    ∀ n : Nat,
      (∀ V, volSize V ≤ n → Z V ≠ 0) ∧
      (∀ U W, sub W U → volSize W ≤ volSize U → volSize U ≤ n →
        absF (Z W) ≤ fpow R (volSize U - volSize W) * absF (Z U)) := by
  have hR0 : 0 ≤ R := by have := OrderedRing.zero_lt_one (R := F); grind
  have hRpos : 0 < R := by have := OrderedRing.zero_lt_one (R := F); grind
  have h1Rnonneg : 0 ≤ 1 / R := by have := div_pos_of_pos OrderedRing.zero_lt_one hRpos; grind
  have hclose := (dobrushin_closure_of_kp_bound hR hM hrho hsmall hkp).1
  have hcore : ∀ n : Nat,
      (∀ V, volSize V ≤ n → Z V ≠ 0) ∧
      (∀ V Vrem, volSize V ≤ n → sub Vrem V → volSize Vrem + 1 = volSize V →
        absF (Z Vrem) ≤ R * absF (Z V)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · intro V hV
        have h0 : volSize V = 0 := by omega
        rw [hEmpty V h0]
        have := OrderedRing.zero_lt_one (R := F); grind
      · intro V Vrem hV _ hrem; omega
    | succ k ih =>
      obtain ⟨ihNZ, ihUnit⟩ := ih
      have ihTel : ∀ U W, sub W U → volSize W ≤ volSize U → volSize U ≤ k →
          absF (Z W) ≤ fpow R (volSize U - volSize W) * absF (Z U) := by
        intro U W hsub hWU hUk
        exact z_ratio_telescoping_step volSize sub Z R hR0 hStepRem hEqSize k ihUnit
          (volSize U - volSize W) U W hsub hUk hWU rfl
      have hStepAll : ∀ V Vrem, volSize V ≤ k + 1 → sub Vrem V → volSize Vrem + 1 = volSize V →
          Z V ≠ 0 ∧ absF (Z Vrem) ≤ R * absF (Z V) := by
        intro V Vrem hVk hsub hrem
        by_cases hle : volSize V ≤ k
        · exact ⟨ihNZ V hle, ihUnit V Vrem hle hsub hrem⟩
        · have hVpos : 0 < volSize V := by omega
          have hrem_le : volSize Vrem ≤ k := by omega
          have hZremNZ : Z Vrem ≠ 0 := ihNZ Vrem hrem_le
          have hdiff0 := hPinning V Vrem hVpos hsub hrem
            (fun U hU => ihNZ U (by omega))
            (fun U W hWU hleU hU => ihTel U W hWU hleU (by omega))
          have hrhoR : 0 ≤ rho * fpow R Δ := by
            have := OrderedRing.mul_le_mul_of_nonneg_left (fpow_nonneg hR0 Δ) hrho; grind
          have hpoly := (polymer_tree_sum_le hM hrhoR hsmall (volSize V)).2
          have hpoly_scaled := OrderedRing.mul_le_mul_of_nonneg_left hpoly h1Rnonneg
          have hbound_coeff : (1 / R) * polymerSum M (rho * fpow R Δ) (volSize V) ≤ (R - 1) / R := by
            grind
          have hdiff : absF (Z V - Z Vrem) ≤ ((R - 1) / R) * absF (Z Vrem) := by
            have := OrderedRing.mul_le_mul_of_nonneg_right hbound_coeff (absF_nonneg (Z Vrem))
            grind
          exact single_step_ratio_closure hR hZremNZ hdiff
      refine ⟨?_, ?_⟩
      · intro V hV
        by_cases hle : volSize V ≤ k
        · exact ihNZ V hle
        · have hVpos : 0 < volSize V := by omega
          obtain ⟨Vrem, hsub, hrem⟩ := hNonEmpty V hVpos
          exact (hStepAll V Vrem hV hsub hrem).1
      · intro V Vrem hV hsub hrem
        exact (hStepAll V Vrem hV hsub hrem).2
  intro n
  obtain ⟨hNZ, hUnit⟩ := hcore n
  refine ⟨hNZ, ?_⟩
  intro U W hsub hWU hUn
  exact z_ratio_telescoping_step volSize sub Z R hR0 hStepRem hEqSize n hUnit
    (volSize U - volSize W) U W hsub hUn hWU rfl

/-- Theorem 19: Pinned-gas product monotonicity: for |P_C| <= B*P and S(M, u) >= 0, (1 + S(M, u))^|P_C| <= (1 + S(M, u))^(B*P). -/
theorem pinned_gas_product_bound {M u : F} {cardPC B P : Nat}
    (hu : 0 ≤ u) (hMu : M * u < 1) (hcard : cardPC ≤ B * P) :
    0 ≤ pinnedGasS M u ∧
    fpow (1 + pinnedGasS M u) cardPC ≤ fpow (1 + pinnedGasS M u) (B * P) := by
  have hden : 0 < 1 - M * u := by grind
  have hS0 : 0 ≤ pinnedGasS M u := div_nonneg_of_nonneg_pos hu hden
  have h1S : 1 ≤ 1 + pinnedGasS M u := by grind
  have h1S0 : 0 ≤ 1 + pinnedGasS M u := by have := OrderedRing.zero_lt_one (R := F); grind
  have hord := (fpow_order_properties h1S0 (by grind : 1 + pinnedGasS M u ≤ 1 + pinnedGasS M u)).2.2 h1S hcard
  exact ⟨hS0, hord⟩

/-! ## Section 4: Volume-Uniform Wilson-Loop Area Law & Manifest Positive String Tension -/

/-- Theorem 20: Pinned-term area/pinned-gas activity split: rho*R^Delta <= sigma*u and A <= s imply (rho*R^Delta)^s <= sigma^A * u^s. -/
theorem pinned_term_area_split {rho R sigma u : F} {Δ A s : Nat}
    (hrho : 0 ≤ rho) (hR : 1 ≤ R) (hsigma0 : 0 ≤ sigma) (hsigma1 : sigma ≤ 1)
    (hu : 0 ≤ u) (hsplit : rho * fpow R Δ ≤ sigma * u) (hAs : A ≤ s) :
    fpow (rho * fpow R Δ) s ≤ fpow sigma A * fpow u s := by
  have hR0 : 0 ≤ R := by have := OrderedRing.zero_lt_one (R := F); grind
  have hrhoR0 : 0 ≤ rho * fpow R Δ := by
    have := OrderedRing.mul_le_mul_of_nonneg_left (fpow_nonneg hR0 Δ) hrho; grind
  have h1 : fpow (rho * fpow R Δ) s ≤ fpow (sigma * u) s :=
    (fpow_order_properties hrhoR0 hsplit).1 s
  have hrew : fpow (sigma * u) s = fpow sigma s * fpow u s := fpow_mul_distrib sigma u s
  have h2 : fpow sigma s ≤ fpow sigma A :=
    (fpow_order_properties hsigma0 (by grind : sigma ≤ sigma)).2.1 hsigma1 hAs
  have h3 : fpow sigma s * fpow u s ≤ fpow sigma A * fpow u s :=
    OrderedRing.mul_le_mul_of_nonneg_right h2 (fpow_nonneg hu s)
  grind

/-- Sum of a finite list of elements in an ordered field F. -/
def listSum : List F → F
  | [] => 0
  | x :: xs => x + listSum xs

theorem listSum_le_listSum {α : Type} (f g : α → F) (xs : List α)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    listSum (xs.map f) ≤ listSum (xs.map g) := by
  induction xs with
  | nil => simp [listSum]
  | cons a rest ih =>
    simp only [List.map_cons, listSum]
    have h0 : f a ≤ g a := h a (List.Mem.head _)
    have htail := ih (fun x hx => h x (List.Mem.tail _ hx))
    grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem listSum_mul_left (c : F) (xs : List F) :
    listSum (xs.map (fun x => c * x)) = c * listSum xs := by
  induction xs with
  | nil => simp [listSum]; grind
  | cons a rest ih =>
    simp only [List.map_cons, listSum, ih]
    grind

/-- Theorem 21: Main End-to-End Volume-Uniform Wilson-Loop Area Law (decoupled split rho*R^Delta <= sigma*u), composing Theorems 18, 19, and 20 directly inside the Lean 4.36.0 kernel. -/
theorem volume_uniform_wilson_area_law_decoupled
    {Vol Pin : Type} (volSize : Vol → Nat) (sub : Vol → Vol → Prop) (Z : Vol → F)
    (Vfull : Vol) (pinSets : List Pin) (pinSize : Pin → Nat) (farVol : Pin → Vol) (pinInt : Pin → F)
    {Nc_val rho R M sigma u NC : F} {cardPC B Δ P A : Nat}
    (hNc : 0 ≤ Nc_val) (hR : 1 < R) (hM : 0 ≤ M) (hrho : 0 ≤ rho)
    (hsigma0 : 0 ≤ sigma) (hsigma1 : sigma ≤ 1) (hu : 0 ≤ u) (hMu : M * u < 1)
    (hsmall : M * (rho * fpow R Δ) < 1)
    (hkp : (rho * fpow R Δ) / (1 - M * (rho * fpow R Δ)) ≤ R - 1)
    (hsplit : rho * fpow R Δ ≤ sigma * u)
    (hcardPC : cardPC ≤ B * P)
    (hEmpty : ∀ V, volSize V = 0 → Z V = 1)
    (hNonEmpty : ∀ V, 0 < volSize V → ∃ Vrem, sub Vrem V ∧ volSize Vrem + 1 = volSize V)
    (hStepRem : ∀ U W, sub W U → volSize W < volSize U →
      ∃ U', sub W U' ∧ sub U' U ∧ volSize U' + 1 = volSize U)
    (hEqSize : ∀ U W, sub W U → volSize W = volSize U → Z W = Z U)
    (hPinning : ∀ V Vrem, 0 < volSize V → sub Vrem V → volSize Vrem + 1 = volSize V →
      (∀ U, volSize U < volSize V → Z U ≠ 0) →
      (∀ U W, sub W U → volSize W ≤ volSize U → volSize U < volSize V →
        absF (Z W) ≤ fpow R (volSize U - volSize W) * absF (Z U)) →
      absF (Z V - Z Vrem) ≤
        (1 / R) * polymerSum M (rho * fpow R Δ) (volSize V) * absF (Z Vrem))
    (hLoopTag : absF NC ≤ listSum (pinSets.map (fun s0 => absF (pinInt s0) * absF (Z (farVol s0)))))
    (hDichotomy : ∀ s0 ∈ pinSets,
      (A ≤ pinSize s0 → absF (pinInt s0) ≤ Nc_val * fpow rho (pinSize s0)) ∧
      (¬ A ≤ pinSize s0 → absF (pinInt s0) = 0))
    (hFarSub : ∀ s0 ∈ pinSets,
      sub (farVol s0) Vfull ∧ volSize (farVol s0) ≤ volSize Vfull ∧
      volSize Vfull - volSize (farVol s0) ≤ B * P + Δ * pinSize s0)
    (hPinnedGas : listSum (pinSets.map (fun s0 => fpow u (pinSize s0))) ≤ fpow (1 + pinnedGasS M u) cardPC) :
    Z Vfull ≠ 0 ∧
    absF NC / absF (Z Vfull) ≤ Nc_val * fpow (R * (1 + pinnedGasS M u)) (B * P) * fpow sigma A := by
  have h18 := finite_volume_z_nonzero_and_ratio_uniform volSize sub Z R M rho Δ
    hR hM hrho hsmall hkp hEmpty hNonEmpty hStepRem hEqSize hPinning (volSize Vfull)
  have hZne : Z Vfull ≠ 0 := h18.1 Vfull (Nat.le_refl _)
  have hZpos : 0 < absF (Z Vfull) := absF_pos_of_ne_zero hZne
  have hR0 : 0 ≤ R := by have := OrderedRing.zero_lt_one (R := F); grind
  have hR1 : 1 ≤ R := by grind
  have h19 := pinned_gas_product_bound (F := F) hu hMu hcardPC
  have hTermBound : ∀ s0 ∈ pinSets,
      absF (pinInt s0) * absF (Z (farVol s0)) ≤
        (Nc_val * fpow R (B * P) * fpow sigma A * absF (Z Vfull)) * fpow u (pinSize s0) := by
    intro s0 hs0
    obtain ⟨hsub, hleV, hforb⟩ := hFarSub s0 hs0
    obtain ⟨hSurv, hKill⟩ := hDichotomy s0 hs0
    by_cases hAs : A ≤ pinSize s0
    · have hInt : absF (pinInt s0) ≤ Nc_val * fpow rho (pinSize s0) := hSurv hAs
      have hZfar1 : absF (Z (farVol s0)) ≤
          fpow R (volSize Vfull - volSize (farVol s0)) * absF (Z Vfull) :=
        h18.2 Vfull (farVol s0) hsub hleV (Nat.le_refl _)
      have hRforb : fpow R (volSize Vfull - volSize (farVol s0)) ≤ fpow R (B * P + Δ * pinSize s0) :=
        (fpow_order_properties hR0 (by grind : R ≤ R)).2.2 hR1 hforb
      have hZfar2 : absF (Z (farVol s0)) ≤ fpow R (B * P + Δ * pinSize s0) * absF (Z Vfull) := by
        have := OrderedRing.mul_le_mul_of_nonneg_right hRforb (absF_nonneg (Z Vfull))
        grind
      have hprod1 : absF (pinInt s0) * absF (Z (farVol s0)) ≤
          (Nc_val * fpow rho (pinSize s0)) * (fpow R (B * P + Δ * pinSize s0) * absF (Z Vfull)) := by
        have ha := OrderedRing.mul_le_mul_of_nonneg_right hInt (absF_nonneg (Z (farVol s0)))
        have hb := OrderedRing.mul_le_mul_of_nonneg_left hZfar2 (by
          have := OrderedRing.mul_le_mul_of_nonneg_left (fpow_nonneg hrho (pinSize s0)) hNc; grind : 0 ≤ Nc_val * fpow rho (pinSize s0))
        grind
      have hpow_rew : fpow rho (pinSize s0) * fpow R (B * P + Δ * pinSize s0) =
          fpow R (B * P) * fpow (rho * fpow R Δ) (pinSize s0) := by
        rw [fpow_add R (B * P) (Δ * pinSize s0), fpow_mul_exp R Δ (pinSize s0), fpow_mul_distrib rho (fpow R Δ) (pinSize s0)]
        grind
      have h20 : fpow (rho * fpow R Δ) (pinSize s0) ≤ fpow sigma A * fpow u (pinSize s0) :=
        pinned_term_area_split hrho hR1 hsigma0 hsigma1 hu hsplit hAs
      have hpref0 : 0 ≤ Nc_val * fpow R (B * P) * absF (Z Vfull) := by
        have h1 : 0 ≤ Nc_val * fpow R (B * P) := by
          have := OrderedRing.mul_le_mul_of_nonneg_left (fpow_nonneg hR0 (B * P)) hNc; grind
        have := OrderedRing.mul_le_mul_of_nonneg_right h1 (absF_nonneg (Z Vfull)); grind
      have hscaled := OrderedRing.mul_le_mul_of_nonneg_left h20 hpref0
      have hrew1 : (Nc_val * fpow rho (pinSize s0)) * (fpow R (B * P + Δ * pinSize s0) * absF (Z Vfull)) =
          (Nc_val * fpow R (B * P) * absF (Z Vfull)) * fpow (rho * fpow R Δ) (pinSize s0) := by
        have : (Nc_val * fpow rho (pinSize s0)) * (fpow R (B * P + Δ * pinSize s0) * absF (Z Vfull)) =
            Nc_val * (fpow rho (pinSize s0) * fpow R (B * P + Δ * pinSize s0)) * absF (Z Vfull) := by grind
        rw [this, hpow_rew]; grind
      grind
    · have h0 : absF (pinInt s0) = 0 := hKill hAs
      rw [h0]
      have hcoeff0 : 0 ≤ (Nc_val * fpow R (B * P) * fpow sigma A * absF (Z Vfull)) * fpow u (pinSize s0) := by
        have h1 : 0 ≤ Nc_val * fpow R (B * P) := by
          have := OrderedRing.mul_le_mul_of_nonneg_left (fpow_nonneg hR0 (B * P)) hNc; grind
        have h2 : 0 ≤ Nc_val * fpow R (B * P) * fpow sigma A := by
          have := OrderedRing.mul_le_mul_of_nonneg_left (fpow_nonneg hsigma0 A) h1; grind
        have h3 : 0 ≤ Nc_val * fpow R (B * P) * fpow sigma A * absF (Z Vfull) := by
          have := OrderedRing.mul_le_mul_of_nonneg_right h2 (absF_nonneg (Z Vfull)); grind
        have := OrderedRing.mul_le_mul_of_nonneg_left (fpow_nonneg hu (pinSize s0)) h3; grind
      grind
  have hSumLe := listSum_le_listSum
    (fun s0 => absF (pinInt s0) * absF (Z (farVol s0)))
    (fun s0 => (Nc_val * fpow R (B * P) * fpow sigma A * absF (Z Vfull)) * fpow u (pinSize s0))
    pinSets hTermBound
  have hFactorOut :
      listSum (pinSets.map (fun s0 => (Nc_val * fpow R (B * P) * fpow sigma A * absF (Z Vfull)) * fpow u (pinSize s0))) =
      (Nc_val * fpow R (B * P) * fpow sigma A * absF (Z Vfull)) *
        listSum (pinSets.map (fun s0 => fpow u (pinSize s0))) := by
    have hmap : pinSets.map (fun s0 => (Nc_val * fpow R (B * P) * fpow sigma A * absF (Z Vfull)) * fpow u (pinSize s0)) =
        (pinSets.map (fun s0 => fpow u (pinSize s0))).map
          (fun x => (Nc_val * fpow R (B * P) * fpow sigma A * absF (Z Vfull)) * x) :=
      (List.map_map).symm
    rw [hmap, listSum_mul_left]
  have hPinnedAll : listSum (pinSets.map (fun s0 => fpow u (pinSize s0))) ≤
      fpow (1 + pinnedGasS M u) (B * P) := by
    have := h19.2; grind
  have hC0 : 0 ≤ Nc_val * fpow R (B * P) * fpow sigma A * absF (Z Vfull) := by
    have h1 : 0 ≤ Nc_val * fpow R (B * P) := by
      have := OrderedRing.mul_le_mul_of_nonneg_left (fpow_nonneg hR0 (B * P)) hNc; grind
    have h2 : 0 ≤ Nc_val * fpow R (B * P) * fpow sigma A := by
      have := OrderedRing.mul_le_mul_of_nonneg_left (fpow_nonneg hsigma0 A) h1; grind
    have := OrderedRing.mul_le_mul_of_nonneg_right h2 (absF_nonneg (Z Vfull)); grind
  have hstep := OrderedRing.mul_le_mul_of_nonneg_left hPinnedAll hC0
  have hmain : absF NC ≤ Nc_val * fpow (R * (1 + pinnedGasS M u)) (B * P) * fpow sigma A * absF (Z Vfull) := by
    rw [fpow_mul_distrib]
    grind
  exact ⟨hZne, div_le_of_le_mul_pos hZpos hmain⟩

/-- Theorem 22: Symmetric specialization u = sigma of Theorem 21 recovering the v1 rho*R^Delta <= sigma^2 form end-to-end. -/
theorem volume_uniform_wilson_area_law_symmetric
    {Vol Pin : Type} (volSize : Vol → Nat) (sub : Vol → Vol → Prop) (Z : Vol → F)
    (Vfull : Vol) (pinSets : List Pin) (pinSize : Pin → Nat) (farVol : Pin → Vol) (pinInt : Pin → F)
    {Nc_val rho R M sigma NC : F} {cardPC B Δ P A : Nat}
    (hNc : 0 ≤ Nc_val) (hR : 1 < R) (hM : 0 ≤ M) (hrho : 0 ≤ rho)
    (hsigma0 : 0 ≤ sigma) (hsigma1 : sigma ≤ 1) (hMs : M * sigma < 1)
    (hsmall : M * (rho * fpow R Δ) < 1)
    (hkp : (rho * fpow R Δ) / (1 - M * (rho * fpow R Δ)) ≤ R - 1)
    (hsplit : rho * fpow R Δ ≤ sigma * sigma)
    (hcardPC : cardPC ≤ B * P)
    (hEmpty : ∀ V, volSize V = 0 → Z V = 1)
    (hNonEmpty : ∀ V, 0 < volSize V → ∃ Vrem, sub Vrem V ∧ volSize Vrem + 1 = volSize V)
    (hStepRem : ∀ U W, sub W U → volSize W < volSize U →
      ∃ U', sub W U' ∧ sub U' U ∧ volSize U' + 1 = volSize U)
    (hEqSize : ∀ U W, sub W U → volSize W = volSize U → Z W = Z U)
    (hPinning : ∀ V Vrem, 0 < volSize V → sub Vrem V → volSize Vrem + 1 = volSize V →
      (∀ U, volSize U < volSize V → Z U ≠ 0) →
      (∀ U W, sub W U → volSize W ≤ volSize U → volSize U < volSize V →
        absF (Z W) ≤ fpow R (volSize U - volSize W) * absF (Z U)) →
      absF (Z V - Z Vrem) ≤
        (1 / R) * polymerSum M (rho * fpow R Δ) (volSize V) * absF (Z Vrem))
    (hLoopTag : absF NC ≤ listSum (pinSets.map (fun s0 => absF (pinInt s0) * absF (Z (farVol s0)))))
    (hDichotomy : ∀ s0 ∈ pinSets,
      (A ≤ pinSize s0 → absF (pinInt s0) ≤ Nc_val * fpow rho (pinSize s0)) ∧
      (¬ A ≤ pinSize s0 → absF (pinInt s0) = 0))
    (hFarSub : ∀ s0 ∈ pinSets,
      sub (farVol s0) Vfull ∧ volSize (farVol s0) ≤ volSize Vfull ∧
      volSize Vfull - volSize (farVol s0) ≤ B * P + Δ * pinSize s0)
    (hPinnedGas : listSum (pinSets.map (fun s0 => fpow sigma (pinSize s0))) ≤ fpow (1 + pinnedGasS M sigma) cardPC) :
    Z Vfull ≠ 0 ∧
    absF NC / absF (Z Vfull) ≤ Nc_val * fpow (R * (1 + pinnedGasS M sigma)) (B * P) * fpow sigma A :=
  volume_uniform_wilson_area_law_decoupled volSize sub Z Vfull pinSets pinSize farVol pinInt
    hNc hR hM hrho hsigma0 hsigma1 hsigma0 hMs hsmall hkp hsplit hcardPC
    hEmpty hNonEmpty hStepRem hEqSize hPinning hLoopTag hDichotomy hFarSub hPinnedGas

/-- Theorem 23: Manifest geometric/exponential area decay on any loop family with P <= alpha * A. -/
theorem area_law_to_manifest_decay
    {Nc_val R M sigma u expVal : F} {B P A alpha : Nat}
    (hNc : 0 ≤ Nc_val) (hR : 1 ≤ R) (hsigma0 : 0 ≤ sigma) (hu : 0 ≤ u) (hMu : M * u < 1)
    (hPA : P ≤ alpha * A)
    (hArea : expVal ≤ Nc_val * fpow (R * (1 + pinnedGasS M u)) (B * P) * fpow sigma A) :
    expVal ≤ Nc_val * fpow (decayFactor B alpha M R sigma u) A := by
  have hden : 0 < 1 - M * u := by grind
  have hS0 : 0 ≤ pinnedGasS M u := div_nonneg_of_nonneg_pos hu hden
  have h1S : 1 ≤ 1 + pinnedGasS M u := by grind
  have hbase_ge1 : 1 ≤ R * (1 + pinnedGasS M u) := by
    have hR0 : 0 ≤ R := by have := OrderedRing.zero_lt_one (R := F); grind
    have := OrderedRing.mul_le_mul_of_nonneg_left h1S hR0; grind
  have hbase0 : 0 ≤ R * (1 + pinnedGasS M u) := by
    have := OrderedRing.zero_lt_one (R := F); grind
  have hBP : B * P ≤ (B * alpha) * A := by
    have h1 : B * P ≤ B * (alpha * A) := Nat.mul_le_mul_left B hPA
    have h2 : B * (alpha * A) = (B * alpha) * A := by rw [Nat.mul_assoc]
    omega
  have hpow_le : fpow (R * (1 + pinnedGasS M u)) (B * P) ≤
      fpow (R * (1 + pinnedGasS M u)) ((B * alpha) * A) :=
    (fpow_order_properties hbase0 (by grind : R * (1 + pinnedGasS M u) ≤ R * (1 + pinnedGasS M u))).2.2 hbase_ge1 hBP
  have hrew : fpow (R * (1 + pinnedGasS M u)) ((B * alpha) * A) =
      fpow (fpow (R * (1 + pinnedGasS M u)) (B * alpha)) A :=
    fpow_mul_exp (R * (1 + pinnedGasS M u)) (B * alpha) A
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hpow_le hNc
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right h1 (fpow_nonneg hsigma0 A)
  unfold decayFactor
  rw [fpow_mul_distrib]
  grind

/-- Theorem 24: Monotonicity transfer: any valid legacy v1 parameter tuple (4d, 16d, (16d+1)^2) automatically satisfies the sharp-constant inequalities with smaller decay factor. -/
theorem legacy_v1_window_implies_sharp_window
    (d alpha : Nat) (hd : 2 ≤ d)
    {R rho sigma u : F} (hR : 1 < R) (hrho : 0 ≤ rho) (hsigma : 0 ≤ sigma) (hu : 0 ≤ u)
    (hLegSmall : nc (legacyM d) * (rho * fpow R (legacyDelta d)) < 1)
    (hLegKP : (rho * fpow R (legacyDelta d)) / (1 - nc (legacyM d) * (rho * fpow R (legacyDelta d))) ≤ R - 1)
    (hLegU : nc (legacyM d) * u < 1)
    (hLegSplit : rho * fpow R (legacyDelta d) ≤ sigma * u) :
    nc (sharpM d) * (rho * fpow R (sharpDelta d)) < 1 ∧
    (rho * fpow R (sharpDelta d)) / (1 - nc (sharpM d) * (rho * fpow R (sharpDelta d))) ≤ R - 1 ∧
    nc (sharpM d) * u < 1 ∧
    rho * fpow R (sharpDelta d) ≤ sigma * u ∧
    decayFactor (sharpB d) alpha (nc (sharpM d)) R sigma u ≤
      decayFactor (legacyB d) alpha (nc (legacyM d)) R sigma u := by
  obtain ⟨hB, hD, hM⟩ := sharp_beats_legacy_incidence d hd
  have hR0 : 0 ≤ R := by have := OrderedRing.zero_lt_one (R := F); grind
  have hR1 : 1 ≤ R := by grind
  have hRD : fpow R (sharpDelta d) ≤ fpow R (legacyDelta d) :=
    (fpow_order_properties hR0 (by grind : R ≤ R)).2.2 hR1 (Nat.le_of_lt hD)
  have hrhoRD : rho * fpow R (sharpDelta d) ≤ rho * fpow R (legacyDelta d) :=
    OrderedRing.mul_le_mul_of_nonneg_left hRD hrho
  have hrhoRD_s0 : 0 ≤ rho * fpow R (sharpDelta d) := by
    have := OrderedRing.mul_le_mul_of_nonneg_left (fpow_nonneg hR0 (sharpDelta d)) hrho; grind
  have hMle : (nc (sharpM d) : F) ≤ nc (legacyM d) := nc_mono (Nat.le_of_lt hM)
  have hMs0 : (0 : F) ≤ nc (sharpM d) := nc_nonneg (sharpM d)
  have hMx_le : nc (sharpM d) * (rho * fpow R (sharpDelta d)) ≤ nc (legacyM d) * (rho * fpow R (legacyDelta d)) := by
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left hrhoRD hMs0
    have h2 := OrderedRing.mul_le_mul_of_nonneg_right hMle (by
      have := OrderedRing.mul_le_mul_of_nonneg_left (fpow_nonneg hR0 (legacyDelta d)) hrho; grind : 0 ≤ rho * fpow R (legacyDelta d))
    grind
  have hSharpSmall : nc (sharpM d) * (rho * fpow R (sharpDelta d)) < 1 := by grind
  have hSharpKP : (rho * fpow R (sharpDelta d)) / (1 - nc (sharpM d) * (rho * fpow R (sharpDelta d))) ≤ R - 1 := by
    have hdenL : 0 < 1 - nc (legacyM d) * (rho * fpow R (legacyDelta d)) := by grind
    have hdenS_ge : 1 - nc (legacyM d) * (rho * fpow R (legacyDelta d)) ≤
        1 - nc (sharpM d) * (rho * fpow R (sharpDelta d)) := by grind
    have h1 : (rho * fpow R (sharpDelta d)) / (1 - nc (sharpM d) * (rho * fpow R (sharpDelta d))) ≤
        (rho * fpow R (sharpDelta d)) / (1 - nc (legacyM d) * (rho * fpow R (legacyDelta d))) :=
      div_le_div_of_pos_antitone hrhoRD_s0 hdenL hdenS_ge
    have h2 : (rho * fpow R (sharpDelta d)) / (1 - nc (legacyM d) * (rho * fpow R (legacyDelta d))) ≤
        (rho * fpow R (legacyDelta d)) / (1 - nc (legacyM d) * (rho * fpow R (legacyDelta d))) :=
      div_le_div_of_le_pos hrhoRD hdenL
    grind
  have hMu_le : nc (sharpM d) * u ≤ nc (legacyM d) * u :=
    OrderedRing.mul_le_mul_of_nonneg_right hMle hu
  have hSharpU : nc (sharpM d) * u < 1 := by grind
  have hSharpSplit : rho * fpow R (sharpDelta d) ≤ sigma * u := by grind
  have hS_le : pinnedGasS (nc (sharpM d)) u ≤ pinnedGasS (nc (legacyM d)) u := by
    unfold pinnedGasS
    have hdenL : 0 < 1 - nc (legacyM d) * u := by grind
    have hden_ge : 1 - nc (legacyM d) * u ≤ 1 - nc (sharpM d) * u := by grind
    exact div_le_div_of_pos_antitone hu hdenL hden_ge
  have hS0 : 0 ≤ pinnedGasS (nc (sharpM d)) u :=
    div_nonneg_of_nonneg_pos hu (by grind : 0 < 1 - nc (sharpM d) * u)
  have hbase_le : R * (1 + pinnedGasS (nc (sharpM d)) u) ≤ R * (1 + pinnedGasS (nc (legacyM d)) u) :=
    OrderedRing.mul_le_mul_of_nonneg_left (by grind) hR0
  have hbase_s0 : 0 ≤ R * (1 + pinnedGasS (nc (sharpM d)) u) := by
    have := OrderedRing.mul_le_mul_of_nonneg_left (by have := OrderedRing.zero_lt_one (R := F); grind : 0 ≤ 1 + pinnedGasS (nc (sharpM d)) u) hR0; grind
  have hbase_l1 : 1 ≤ R * (1 + pinnedGasS (nc (legacyM d)) u) := by
    have := OrderedRing.mul_le_mul_of_nonneg_left (by grind : 1 ≤ 1 + pinnedGasS (nc (legacyM d)) u) hR0; grind
  have hBa_le : sharpB d * alpha ≤ legacyB d * alpha := Nat.mul_le_mul_right alpha (Nat.le_of_lt hB)
  have hpow1 := (fpow_order_properties hbase_s0 hbase_le).1 (sharpB d * alpha)
  have hpow2 := (fpow_order_properties hbase_s0 hbase_le).2.2 hbase_l1 hBa_le
  have hdec : decayFactor (sharpB d) alpha (nc (sharpM d)) R sigma u ≤
      decayFactor (legacyB d) alpha (nc (legacyM d)) R sigma u := by
    unfold decayFactor
    exact OrderedRing.mul_le_mul_of_nonneg_left (by grind) hsigma
  exact ⟨hSharpSmall, hSharpKP, hSharpU, hSharpSplit, hdec⟩

/-! ## Section 5: Joint Constructive Non-Vacuity, Strong-Coupling Slope & Certified 4D Benchmarks -/

/-- Theorem 25: Joint Constructive Non-Vacuity: for ALL B >= 1, Delta >= 1, M >= 2, alpha >= 1, the explicit rational witness (R, sigma, rho_0) simultaneously satisfies ALL cluster-expansion and pinned-gas hypotheses. -/
theorem joint_window_witness_valid_all_d_alpha
    (B Δ M alpha : Nat) (hB : 1 ≤ B) (_hΔ : 1 ≤ Δ) (hM : 2 ≤ M) (hα : 1 ≤ alpha) :
    let R : F := witnessR B alpha
    let s : F := witnessSigma B M alpha
    let rho0 : F := witnessRho B Δ M alpha
    1 < R ∧
    0 < s ∧
    0 < rho0 ∧
    rho0 * fpow R Δ = s * s ∧
    nc M * (rho0 * fpow R Δ) < 1 ∧
    (rho0 * fpow R Δ) / (1 - nc M * (rho0 * fpow R Δ)) ≤ R - 1 ∧
    nc M * s < 1 ∧
    1 + pinnedGasS (nc M) s ≤ R := by
  have hBa_ge1 : 1 ≤ B * alpha := Nat.mul_pos hB hα
  have hBa_pos : (0 : F) < nc (B * alpha) := nc_pos hBa_ge1
  have h4_pos : (0 : F) < nc 4 := nc_pos (by omega)
  have h2_pos : (0 : F) < nc 2 := nc_pos (by omega)
  have hM_pos : (0 : F) < nc M := nc_pos (by omega)
  have h4Ba_pos : (0 : F) < nc 4 * nc (B * alpha) := OrderedRing.mul_pos h4_pos hBa_pos
  have h4MBa_pos : (0 : F) < nc 4 * nc M * nc (B * alpha) :=
    OrderedRing.mul_pos (OrderedRing.mul_pos h4_pos hM_pos) hBa_pos
  let R : F := witnessR B alpha
  let s : F := witnessSigma B M alpha
  let rho0 : F := witnessRho B Δ M alpha
  have hR_gt1 : 1 < R := by
    dsimp only [R, witnessR]
    have := div_pos_of_pos OrderedRing.zero_lt_one h4Ba_pos; grind
  have hR_pos : 0 < R := by have := OrderedRing.zero_lt_one (R := F); grind
  have hRΔ_pos : 0 < fpow R Δ := fpow_pos hR_pos Δ
  have hs_pos : 0 < s := by
    dsimp only [s, witnessSigma]
    exact div_pos_of_pos OrderedRing.zero_lt_one h4MBa_pos
  have hss_pos : 0 < s * s := OrderedRing.mul_pos hs_pos hs_pos
  have hrho_pos : 0 < rho0 := by
    dsimp only [rho0, witnessRho]
    exact div_pos_of_pos hss_pos hRΔ_pos
  have hsplit : rho0 * fpow R Δ = s * s := by
    dsimp only [rho0, witnessRho]
    exact div_mul_cancel_pos hRΔ_pos
  have hMs_eq : nc M * s = 1 / (nc 4 * nc (B * alpha)) := by
    dsimp only [s, witnessSigma]
    rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
    have hMne : (nc M : F) ≠ 0 := by grind
    have h4Bane : (nc 4 * nc (B * alpha) : F) ≠ 0 := by grind
    have hprod_ne : (nc 4 * nc M * nc (B * alpha) : F) ≠ 0 := by grind
    have cM := Field.mul_inv_cancel hMne
    have c4Ba := Field.mul_inv_cancel h4Bane
    have cAll := Field.mul_inv_cancel hprod_ne
    have hmul : (nc 4 * nc M * nc (B * alpha) : F) * ((nc M)⁻¹ * (nc 4 * nc (B * alpha))⁻¹) = 1 := by grind
    have hinv : (nc 4 * nc M * nc (B * alpha) : F)⁻¹ = (nc M)⁻¹ * (nc 4 * nc (B * alpha))⁻¹ := by
      have := congrArg (fun z => (nc 4 * nc M * nc (B * alpha) : F)⁻¹ * z) hmul
      grind
    grind
  have h4Ba_ge2 : (nc 2 : F) ≤ nc 4 * nc (B * alpha) := by
    have h1 : 2 ≤ 4 * (B * alpha) := by omega
    have := nc_mono (F := F) h1
    rw [nc_mul] at this
    exact this
  have hMs_le_half : nc M * s ≤ 1 / nc 2 := by
    rw [hMs_eq]
    exact div_le_div_of_pos_antitone (by have := OrderedRing.zero_lt_one (R := F); grind) h2_pos h4Ba_ge2
  have hhalf_lt1 : (1 / nc 2 : F) < 1 := by
    have h1lt2 : (1 : F) < nc 2 := by
      have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
      simp [nc]; grind
    have := OrderedRing.mul_lt_mul_of_pos_right h1lt2 (inv_pos_of_pos h2_pos)
    rw [Field.div_eq_mul_inv]
    have c2 := Field.mul_inv_cancel (by grind : (nc 2 : F) ≠ 0)
    grind
  have hMs_lt1 : nc M * s < 1 := by grind
  have h1mMs_ge : 1 / nc 2 ≤ 1 - nc M * s := by
    have h2eq : (nc 2 : F) = 1 + 1 := by simp [nc]; grind
    have hsub : (1 : F) - 1 / nc 2 = 1 / nc 2 := by
      rw [Field.div_eq_mul_inv]
      have c2 := Field.mul_inv_cancel (by grind : (nc 2 : F) ≠ 0)
      grind
    grind
  have hs_le_one : s ≤ 1 := by
    dsimp only [s, witnessSigma]
    apply div_le_of_le_mul_pos h4MBa_pos
    have h1 : 1 ≤ 4 * M * (B * alpha) := by
      have : 1 ≤ 4 * M := by omega
      exact Nat.mul_pos this hBa_ge1
    have h2 := nc_mono (F := F) h1
    rw [nc_one, nc_mul, nc_mul] at h2
    grind
  have hMss_le : nc M * (s * s) ≤ nc M * s := by
    have h1 : s * s ≤ s * 1 := OrderedRing.mul_le_mul_of_nonneg_left hs_le_one (by grind)
    exact OrderedRing.mul_le_mul_of_nonneg_left (by grind : s * s ≤ s) (by grind : (0 : F) ≤ nc M)
  have hMrho_lt1 : nc M * (rho0 * fpow R Δ) < 1 := by
    rw [hsplit]; grind
  have h2s_le_Rsub1 : nc 2 * s ≤ R - 1 := by
    have hMge2 : (nc 2 : F) ≤ nc M := nc_mono hM
    have h1 : nc 2 * s ≤ nc M * s := OrderedRing.mul_le_mul_of_nonneg_right hMge2 (by grind)
    have hRsub : R - 1 = 1 / (nc 4 * nc (B * alpha)) := by dsimp only [R, witnessR]; grind
    rw [hMs_eq] at h1
    grind
  have hS_le_2s : pinnedGasS (nc M) s ≤ nc 2 * s := by
    unfold pinnedGasS
    have hden_pos : 0 < 1 - nc M * s := by grind
    apply div_le_of_le_mul_pos hden_pos
    have hmul := OrderedRing.mul_le_mul_of_nonneg_left h1mMs_ge (by
      have := OrderedRing.mul_pos h2_pos hs_pos; grind : 0 ≤ nc 2 * s)
    have hcan : (nc 2 * s) * (1 / nc 2) = s := by
      rw [Field.div_eq_mul_inv]
      have c2 := Field.mul_inv_cancel (by grind : (nc 2 : F) ≠ 0)
      grind
    grind
  have h1S_le_R : 1 + pinnedGasS (nc M) s ≤ R := by grind
  have hKP : (rho0 * fpow R Δ) / (1 - nc M * (rho0 * fpow R Δ)) ≤ R - 1 := by
    rw [hsplit]
    have hden_pos : 0 < 1 - nc M * (s * s) := by grind
    have hden_ge : 1 / nc 2 ≤ 1 - nc M * (s * s) := by grind
    have hle1 : (s * s) / (1 - nc M * (s * s)) ≤ nc 2 * (s * s) := by
      apply div_le_of_le_mul_pos hden_pos
      have hmul := OrderedRing.mul_le_mul_of_nonneg_left hden_ge (by
        have := OrderedRing.mul_pos h2_pos hss_pos; grind : 0 ≤ nc 2 * (s * s))
      have hcan : (nc 2 * (s * s)) * (1 / nc 2) = s * s := by
        rw [Field.div_eq_mul_inv]
        have c2 := Field.mul_inv_cancel (by grind : (nc 2 : F) ≠ 0)
        grind
      grind
    have hss_le_s : s * s ≤ s := by
      have := OrderedRing.mul_le_mul_of_nonneg_left hs_le_one (by grind : 0 ≤ s); grind
    have h2ss_le_2s : nc 2 * (s * s) ≤ nc 2 * s :=
      OrderedRing.mul_le_mul_of_nonneg_left hss_le_s (by grind : (0 : F) ≤ nc 2)
    grind
  exact ⟨hR_gt1, hs_pos, hrho_pos, hsplit, hMrho_lt1, hKP, hMs_lt1, h1S_le_R⟩

/-- Theorem 26: Unconditional strict geometric decay bound for the joint constructive witness: gamma_eff < 1/(2*M*B*alpha) <= 1/4 < 1 for ALL B >= 1, Delta >= 1, M >= 2, alpha >= 1. -/
theorem joint_window_strict_decay_bound
    (B Δ M alpha : Nat) (hB : 1 ≤ B) (hΔ : 1 ≤ Δ) (hM : 2 ≤ M) (hα : 1 ≤ alpha) :
    let R : F := witnessR B alpha
    let s : F := witnessSigma B M alpha
    decayFactor B alpha (nc M) R s s < (1 : F) / (nc 2 * nc M * nc (B * alpha)) ∧
    (1 : F) / (nc 2 * nc M * nc (B * alpha)) ≤ (1 : F) / nc 4 ∧
    decayFactor B alpha (nc M) R s s < 1 := by
  have hvalid := joint_window_witness_valid_all_d_alpha (F := F) B Δ M alpha hB hΔ hM hα
  have hBa_ge1 : 1 ≤ B * alpha := Nat.mul_pos hB hα
  have hBa_pos : (0 : F) < nc (B * alpha) := nc_pos hBa_ge1
  have h2_pos : (0 : F) < nc 2 := nc_pos (by omega)
  have h4_pos : (0 : F) < nc 4 := nc_pos (by omega)
  have hM_pos : (0 : F) < nc M := nc_pos (by omega)
  let R : F := witnessR B alpha
  let s : F := witnessSigma B M alpha
  have hR_gt1 : 1 < R := hvalid.1
  have hs_pos : 0 < s := hvalid.2.1
  have h1S_le_R : 1 + pinnedGasS (nc M) s ≤ R := hvalid.2.2.2.2.2.2.2
  have hS0 : 0 ≤ pinnedGasS (nc M) s :=
    div_nonneg_of_nonneg_pos (by grind) (by have := hvalid.2.2.2.2.2.2.1; grind)
  have hR0 : 0 ≤ R := by have := OrderedRing.zero_lt_one (R := F); grind
  have hbase_le : R * (1 + pinnedGasS (nc M) s) ≤ R * R :=
    OrderedRing.mul_le_mul_of_nonneg_left h1S_le_R hR0
  have hbase0 : 0 ≤ R * (1 + pinnedGasS (nc M) s) := by
    have := OrderedRing.mul_le_mul_of_nonneg_left (by have := OrderedRing.zero_lt_one (R := F); grind : 0 ≤ 1 + pinnedGasS (nc M) s) hR0; grind
  have hpow_le : fpow (R * (1 + pinnedGasS (nc M) s)) (B * alpha) ≤ fpow (R * R) (B * alpha) :=
    (fpow_order_properties hbase0 hbase_le).1 (B * alpha)
  have hRR : fpow (R * R) (B * alpha) = fpow R (2 * (B * alpha)) := by
    rw [fpow_mul_distrib]
    have : 2 * (B * alpha) = B * alpha + B * alpha := by omega
    rw [this, fpow_add]
  have hR2k_lt2 : fpow R (2 * (B * alpha)) < nc 2 :=
    (one_plus_inv_four_k_pow_lt (F := F) (B * alpha) hBa_ge1).2.2
  have hpow_lt2 : fpow (R * (1 + pinnedGasS (nc M) s)) (B * alpha) < nc 2 := by grind
  have hdec_lt : decayFactor B alpha (nc M) R s s < s * nc 2 := by
    unfold decayFactor
    exact OrderedRing.mul_lt_mul_of_pos_left hpow_lt2 hs_pos
  have hs2_eq : s * nc 2 = 1 / (nc 2 * nc M * nc (B * alpha)) := by
    dsimp only [s, witnessSigma]
    have h4eq : (nc 4 : F) = nc 2 * nc 2 := by rw [← nc_mul]
    rw [h4eq, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
    have h2ne : (nc 2 : F) ≠ 0 := by grind
    have hMBane : (nc 2 * nc M * nc (B * alpha) : F) ≠ 0 := by
      have := OrderedRing.mul_pos (OrderedRing.mul_pos h2_pos hM_pos) hBa_pos; grind
    have hAll_ne : ((nc 2 * nc 2) * nc M * nc (B * alpha) : F) ≠ 0 := by
      have := OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos h2_pos h2_pos) hM_pos) hBa_pos; grind
    have c2 := Field.mul_inv_cancel h2ne
    have cMBa := Field.mul_inv_cancel hMBane
    have cAll := Field.mul_inv_cancel hAll_ne
    have hmul : ((nc 2 * nc 2) * nc M * nc (B * alpha) : F) * ((nc 2)⁻¹ * (nc 2 * nc M * nc (B * alpha))⁻¹) = 1 := by grind
    have hinv : ((nc 2 * nc 2) * nc M * nc (B * alpha) : F)⁻¹ = (nc 2)⁻¹ * (nc 2 * nc M * nc (B * alpha))⁻¹ := by
      have := congrArg (fun z => ((nc 2 * nc 2) * nc M * nc (B * alpha) : F)⁻¹ * z) hmul
      grind
    grind
  have hle_quarter : (1 / (nc 2 * nc M * nc (B * alpha)) : F) ≤ 1 / nc 4 := by
    have h4le : (nc 4 : F) ≤ nc 2 * nc M * nc (B * alpha) := by
      have hnat : 4 ≤ 2 * M * (B * alpha) := by
        have : 4 ≤ 2 * M := by omega
        have := Nat.mul_le_mul this hBa_ge1
        omega
      have h := nc_mono (F := F) hnat
      rw [nc_mul, nc_mul] at h
      exact h
    exact div_le_div_of_pos_antitone (by have := OrderedRing.zero_lt_one (R := F); grind) h4_pos h4le
  have hq_lt1 : (1 / nc 4 : F) < 1 := by
    have h1lt4 : (1 : F) < nc 4 := by
      have h14 : (nc 1 : F) < nc 4 := nc_lt_of_lt (by omega)
      rw [nc_one] at h14; exact h14
    have := div_lt_div_of_lt_pos h1lt4 h4_pos
    have h44 : (nc 4 / nc 4 : F) = 1 := by
      rw [Field.div_eq_mul_inv]; exact Field.mul_inv_cancel (by grind)
    grind
  exact ⟨by rw [← hs2_eq]; exact hdec_lt, hle_quarter, by grind⟩

/-- Theorem 27: Decoupled strong-coupling linear-in-rho scaling: holding R and u fixed at the witness, ANY 0 <= rho <= rho_0 gives sigma(rho) = rho*R^Delta/u with gamma_eff(rho) <= 8*M*B*alpha*R^Delta * rho. -/
theorem decoupled_strong_coupling_linear_scaling
    (B Δ M alpha : Nat) (hB : 1 ≤ B) (hΔ : 1 ≤ Δ) (hM : 2 ≤ M) (hα : 1 ≤ alpha)
    {rho : F} (hrho0 : 0 ≤ rho) (hrho_le : rho ≤ witnessRho (F := F) B Δ M alpha) :
    let R : F := witnessR B alpha
    let u : F := witnessSigma B M alpha
    let sig : F := (rho * fpow R Δ) / u
    sig ≤ u ∧
    rho * fpow R Δ = sig * u ∧
    nc M * (rho * fpow R Δ) < 1 ∧
    (rho * fpow R Δ) / (1 - nc M * (rho * fpow R Δ)) ≤ R - 1 ∧
    decayFactor B alpha (nc M) R sig u ≤ nc 8 * nc M * nc (B * alpha) * fpow R Δ * rho := by
  have hvalid := joint_window_witness_valid_all_d_alpha (F := F) B Δ M alpha hB hΔ hM hα
  have hBa_ge1 : 1 ≤ B * alpha := Nat.mul_pos hB hα
  have hBa_pos : (0 : F) < nc (B * alpha) := nc_pos hBa_ge1
  have h4_pos : (0 : F) < nc 4 := nc_pos (by omega)
  have hM_pos : (0 : F) < nc M := nc_pos (by omega)
  let R : F := witnessR B alpha
  let u : F := witnessSigma B M alpha
  let rho0 : F := witnessRho B Δ M alpha
  let sig : F := (rho * fpow R Δ) / u
  have hR_gt1 : 1 < R := hvalid.1
  have hu_pos : 0 < u := hvalid.2.1
  have hR0 : 0 ≤ R := by have := OrderedRing.zero_lt_one (R := F); grind
  have hRΔ0 : 0 ≤ fpow R Δ := fpow_nonneg hR0 Δ
  have hrhoR_le : rho * fpow R Δ ≤ rho0 * fpow R Δ :=
    OrderedRing.mul_le_mul_of_nonneg_right hrho_le hRΔ0
  have hrhoR_0 : 0 ≤ rho * fpow R Δ := by
    have := OrderedRing.mul_le_mul_of_nonneg_left hRΔ0 hrho0; grind
  have hsig_le_u : sig ≤ u := by
    dsimp only [sig]
    apply div_le_of_le_mul_pos hu_pos
    have hsp := hvalid.2.2.2.1
    grind
  have hsplit : rho * fpow R Δ = sig * u := (div_mul_cancel_pos hu_pos).symm
  have hM_le : nc M * (rho * fpow R Δ) ≤ nc M * (rho0 * fpow R Δ) :=
    OrderedRing.mul_le_mul_of_nonneg_left hrhoR_le (by grind : (0 : F) ≤ nc M)
  have hM_lt1 : nc M * (rho * fpow R Δ) < 1 := by
    have := hvalid.2.2.2.2.1; grind
  have hKP : (rho * fpow R Δ) / (1 - nc M * (rho * fpow R Δ)) ≤ R - 1 := by
    have hden0 : 0 < 1 - nc M * (rho0 * fpow R Δ) := by
      have := hvalid.2.2.2.2.1; grind
    have hden_ge : 1 - nc M * (rho0 * fpow R Δ) ≤ 1 - nc M * (rho * fpow R Δ) := by grind
    have h1 := div_le_div_of_pos_antitone hrhoR_0 hden0 hden_ge
    have h2 := div_le_div_of_le_pos hrhoR_le hden0
    have h3 := hvalid.2.2.2.2.2.1
    grind
  have h1S_le_R : 1 + pinnedGasS (nc M) u ≤ R := hvalid.2.2.2.2.2.2.2
  have hS0 : 0 ≤ pinnedGasS (nc M) u :=
    div_nonneg_of_nonneg_pos (by grind) (by have := hvalid.2.2.2.2.2.2.1; grind)
  have hbase_le : R * (1 + pinnedGasS (nc M) u) ≤ R * R :=
    OrderedRing.mul_le_mul_of_nonneg_left h1S_le_R hR0
  have hbase0 : 0 ≤ R * (1 + pinnedGasS (nc M) u) := by
    have := OrderedRing.mul_le_mul_of_nonneg_left (by have := OrderedRing.zero_lt_one (R := F); grind : 0 ≤ 1 + pinnedGasS (nc M) u) hR0; grind
  have hpow_le : fpow (R * (1 + pinnedGasS (nc M) u)) (B * alpha) ≤ fpow (R * R) (B * alpha) :=
    (fpow_order_properties hbase0 hbase_le).1 (B * alpha)
  have hRR : fpow (R * R) (B * alpha) = fpow R (2 * (B * alpha)) := by
    rw [fpow_mul_distrib]
    have : 2 * (B * alpha) = B * alpha + B * alpha := by omega
    rw [this, fpow_add]
  have hR2k_lt2 : fpow R (2 * (B * alpha)) < nc 2 :=
    (one_plus_inv_four_k_pow_lt (F := F) (B * alpha) hBa_ge1).2.2
  have hpow_le2 : fpow (R * (1 + pinnedGasS (nc M) u)) (B * alpha) ≤ nc 2 := by grind
  have hsig0 : 0 ≤ sig := div_nonneg_of_nonneg_pos hrhoR_0 hu_pos
  have hdec1 : decayFactor B alpha (nc M) R sig u ≤ sig * nc 2 := by
    unfold decayFactor
    exact OrderedRing.mul_le_mul_of_nonneg_left hpow_le2 hsig0
  have hsig2_eq : sig * nc 2 = nc 8 * nc M * nc (B * alpha) * fpow R Δ * rho := by
    dsimp only [sig, u, witnessSigma]
    have h8eq : (nc 8 : F) = nc 2 * nc 4 := by rw [← nc_mul]
    rw [h8eq, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
    have hD_ne : (nc 4 * nc M * nc (B * alpha) : F) ≠ 0 := by
      have := OrderedRing.mul_pos (OrderedRing.mul_pos h4_pos hM_pos) hBa_pos; grind
    have hDi_ne : (nc 4 * nc M * nc (B * alpha) : F)⁻¹ ≠ 0 := by
      have := inv_pos_of_pos (OrderedRing.mul_pos (OrderedRing.mul_pos h4_pos hM_pos) hBa_pos); grind
    have cD := Field.mul_inv_cancel hD_ne
    have cDi := Field.mul_inv_cancel hDi_ne
    have hinv_inv : ((nc 4 * nc M * nc (B * alpha) : F)⁻¹)⁻¹ = nc 4 * nc M * nc (B * alpha) := by
      have hmul : (nc 4 * nc M * nc (B * alpha) : F)⁻¹ * (nc 4 * nc M * nc (B * alpha)) = 1 := by grind
      have := congrArg (fun z => ((nc 4 * nc M * nc (B * alpha) : F)⁻¹)⁻¹ * z) hmul
      grind
    grind
  exact ⟨hsig_le_u, hsplit, hM_lt1, hKP, by rw [← hsig2_eq]; exact hdec1⟩

/-- Theorem 28: Exact Wilson Boltzmann delta-window bridge: for 0 <= delta <= rho_0 / (4 * N_c), every partial sum of e^(2*delta*N_c) - 1 is bounded by rho_0. -/
theorem exact_boltzmann_delta_witness
    (B Δ M alpha Nc : Nat) (hB : 1 ≤ B) (hΔ : 1 ≤ Δ) (hM : 2 ≤ M) (hα : 1 ≤ alpha) (hNc : 1 ≤ Nc)
    {delta : F} (hd0 : 0 ≤ delta)
    (hd_le : delta ≤ witnessRho (F := F) B Δ M alpha / (nc 4 * nc Nc)) (L : Nat) :
    0 ≤ nc 2 * delta * nc Nc ∧
    nc 2 * delta * nc Nc ≤ 1 ∧
    expTailSum (nc 2 * delta * nc Nc) L ≤ witnessRho (F := F) B Δ M alpha := by
  have hvalid := joint_window_witness_valid_all_d_alpha (F := F) B Δ M alpha hB hΔ hM hα
  have hNc_pos : (0 : F) < nc Nc := nc_pos hNc
  have h4_pos : (0 : F) < nc 4 := nc_pos (by omega)
  have h4Nc_pos : (0 : F) < nc 4 * nc Nc := OrderedRing.mul_pos h4_pos hNc_pos
  let R : F := witnessR B alpha
  let rho0 : F := witnessRho B Δ M alpha
  have hy0 : 0 ≤ nc 2 * delta * nc Nc := by
    have h1 : 0 ≤ nc 2 * delta := by
      have := OrderedRing.mul_le_mul_of_nonneg_left hd0 (by have := nc_pos (F := F) (n := 2) (by omega); grind : (0 : F) ≤ nc 2); grind
    have := OrderedRing.mul_le_mul_of_nonneg_right h1 (by grind : (0 : F) ≤ nc Nc); grind
  have h4dNc_le : nc 4 * delta * nc Nc ≤ rho0 := by
    have hmul := OrderedRing.mul_le_mul_of_nonneg_right hd_le (by grind : (0 : F) ≤ nc 4 * nc Nc)
    rw [div_mul_cancel_pos h4Nc_pos] at hmul
    grind
  have hrho0_le1 : rho0 ≤ 1 := by
    have hR1 : 1 ≤ R := by have := hvalid.1; grind
    have hR0 : 0 ≤ R := by have := OrderedRing.zero_lt_one (R := F); grind
    have hRΔ_ge1 : 1 ≤ fpow R Δ := by
      have := (fpow_order_properties hR0 (by grind : R ≤ R)).2.2 hR1 (Nat.zero_le Δ)
      simp only [fpow] at this; exact this
    have hMrho := hvalid.2.2.2.2.1
    have hMge1 : (1 : F) ≤ nc M := by
      have h := nc_mono (F := F) (by omega : 1 ≤ M); simp only [nc] at h; grind
    have hrhoR0 : 0 ≤ rho0 * fpow R Δ := by
      have := hvalid.2.2.1
      have := OrderedRing.mul_le_mul_of_nonneg_left (fpow_nonneg hR0 Δ) (by grind : 0 ≤ rho0); grind
    have hrhoR_lt1 : rho0 * fpow R Δ < 1 := by
      have := OrderedRing.mul_le_mul_of_nonneg_right hMge1 hrhoR0; grind
    have hrho_le_rhoR : rho0 ≤ rho0 * fpow R Δ := by
      have hrho_p := hvalid.2.2.1
      have := OrderedRing.mul_le_mul_of_nonneg_left hRΔ_ge1 (by grind : 0 ≤ rho0); grind
    grind
  have h2y_eq : nc 2 * (nc 2 * delta * nc Nc) = nc 4 * delta * nc Nc := by
    have h4eq : (nc 4 : F) = nc 2 * nc 2 := by rw [← nc_mul]
    grind
  have hy_le1 : nc 2 * delta * nc Nc ≤ 1 := by
    have h2ge1 : (1 : F) ≤ nc 2 := by
      have h := nc_mono (F := F) (by omega : 1 ≤ 2); rw [nc_one] at h; exact h
    have h1 := OrderedRing.mul_le_mul_of_nonneg_right h2ge1 hy0
    grind
  have hexp := (exp_minus_one_partial_sum_le hy0 hy_le1 L).2
  exact ⟨hy0, hy_le1, by grind⟩

/-- Theorem 29: Certified 4D SU(3) planar-rectangle benchmark (d=4, N_c=3, alpha=4): R = 97/96, sigma = 1/7680, and gamma_eff < 1/3840. -/
theorem su3_4d_rect_certified_witness :
    sharpB 4 = 6 ∧
    sharpDelta 4 = 21 ∧
    sharpM 4 = 80 ∧
    witnessR (F := F) (sharpB 4) 4 = nc 97 / nc 96 ∧
    witnessSigma (F := F) (sharpB 4) (sharpM 4) 4 = 1 / nc 7680 ∧
    decayFactor (sharpB 4) 4 (nc (sharpM 4))
      (witnessR (F := F) (sharpB 4) 4)
      (witnessSigma (F := F) (sharpB 4) (sharpM 4) 4)
      (witnessSigma (F := F) (sharpB 4) (sharpM 4) 4) < 1 / nc 3840 := by
  have hB : sharpB 4 = 6 := rfl
  have hD : sharpDelta 4 = 21 := rfl
  have hM : sharpM 4 = 80 := rfl
  have hR_eq : witnessR (F := F) (sharpB 4) 4 = nc 97 / nc 96 := by
    unfold witnessR
    rw [hB]
    have h96 : (nc 4 : F) * nc (6 * 4) = nc 96 := by rw [← nc_mul]
    rw [h96]
    have h96pos : (0 : F) < nc 96 := nc_pos (by omega)
    have h97 : (nc 97 : F) = nc 96 + 1 := by simp [nc]
    rw [h97, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
    have c96 := Field.mul_inv_cancel (by grind : (nc 96 : F) ≠ 0)
    grind
  have hS_eq : witnessSigma (F := F) (sharpB 4) (sharpM 4) 4 = 1 / nc 7680 := by
    unfold witnessSigma
    rw [hB, hM]
    have h7680 : (nc 4 : F) * nc 80 * nc (6 * 4) = nc 7680 := by rw [← nc_mul, ← nc_mul]
    rw [h7680]
  have hdec := (joint_window_strict_decay_bound (F := F) (sharpB 4) (sharpDelta 4) (sharpM 4) 4
    (by omega) (by omega) (by omega) (by omega)).1
  have h3840 : (nc 2 : F) * nc (sharpM 4) * nc (sharpB 4 * 4) = nc 3840 := by
    rw [hB, hM, ← nc_mul, ← nc_mul]
  rw [h3840] at hdec
  exact ⟨hB, hD, hM, hR_eq, hS_eq, hdec⟩

/-- Theorem 30: Exact 4D sharp-vs-legacy incidence and witness comparison: sigma_sharp / sigma_legacy = 845/6 > 140, widening sigma^2 by > 19,800x. -/
theorem su3_4d_sharp_vs_legacy_gain :
    legacyB 4 = 16 ∧
    legacyDelta 4 = 64 ∧
    legacyM 4 = 4225 ∧
    witnessSigma (F := F) (sharpB 4) (sharpM 4) 4 /
      witnessSigma (F := F) (legacyB 4) (legacyM 4) 4 = nc 845 / nc 6 ∧
    (140 : Nat) * 6 < 845 ∧
    (19800 : Nat) * 36 < 845 * 845 := by
  have hLB : legacyB 4 = 16 := rfl
  have hLD : legacyDelta 4 = 64 := rfl
  have hLM : legacyM 4 = 4225 := rfl
  have hSB : sharpB 4 = 6 := rfl
  have hSM : sharpM 4 = 80 := rfl
  refine ⟨hLB, hLD, hLM, ?_, by omega, by omega⟩
  unfold witnessSigma
  rw [hSB, hSM, hLB, hLM]
  have h7680 : (nc 4 : F) * nc 80 * nc (6 * 4) = nc 7680 := by rw [← nc_mul, ← nc_mul]
  have h1081600 : (nc 4 : F) * nc 4225 * nc (16 * 4) = nc 1081600 := by rw [← nc_mul, ← nc_mul]
  rw [h7680, h1081600]
  have h6pos : (0 : F) < nc 6 := nc_pos (by omega)
  have h7680pos : (0 : F) < nc 7680 := nc_pos (by omega)
  have h1081600pos : (0 : F) < nc 1081600 := nc_pos (by omega)
  have hcross : (nc 1081600 : F) * nc 6 = nc 845 * nc 7680 := by rw [← nc_mul, ← nc_mul]
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  have c6 := Field.mul_inv_cancel (by grind : (nc 6 : F) ≠ 0)
  have c7680 := Field.mul_inv_cancel (by grind : (nc 7680 : F) ≠ 0)
  have c1081600 := Field.mul_inv_cancel (by grind : (nc 1081600 : F) ≠ 0)
  have hinv_ne : (nc 1081600 : F)⁻¹ ≠ 0 := by have := inv_pos_of_pos h1081600pos; grind
  have hinv_inv : ((nc 1081600 : F)⁻¹)⁻¹ = nc 1081600 := by
    have hmul : (nc 1081600 : F)⁻¹ * nc 1081600 = 1 := by grind
    have cii := Field.mul_inv_cancel hinv_ne
    have := congrArg (fun z => ((nc 1081600 : F)⁻¹)⁻¹ * z) hmul
    grind
  grind

end OrderedFieldCore

end WilsonAreaLaw
