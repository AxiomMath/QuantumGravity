import QG.Scalar.Scattering.Trees.Vertices.MixedPairSource
import QG.Scalar.Scattering.PairComparison.PairPole

/-! The forward weight suffices for the actual ordered scalar–tensor tree. -/

noncomputable section
open scoped InnerProductSpace Matrix.Norms.Frobenius ContDiff

namespace QG.Scalar.Scattering
open ScalarModel

local notation "I₄" => PairIndex 2 2

private theorem norm_angle (u : Angle) : ‖u.val‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using u.property

private theorem norm_pair_propagator (a : ℝ) (V : Mode) :
    ‖deDonder a V‖ = ‖deDonder 1 V‖ / |a| := by
  rw [show deDonder a V = a⁻¹ • deDonder 1 V by simp only [deDonder, inv_one, one_smul]]
  rw [norm_smul, Real.norm_eq_abs, abs_inv, div_eq_inv_mul]

private theorem mixed_source_unit_propagator (c : Constants) (k : I₄ → Four) (u : I₄ → Mode)
    {a b : I₄} (hab : a ≠ b) (ha : (u a).2 ≠ 0) (hb : (u b).2 = 0)
    (hpure : ∀ i, (u i).1 = 0 ∨ (u i).2 = 0) :
    deDonder 1 (coefficient {a, b} (euler c ∘ partialTree c k u 0)) =
      coefficient {a, b} (euler c ∘ partialTree c k u 0) := by
  let F := coefficient {a, b} (euler c ∘ partialTree c k u 0)
  have hc := (coefficient_clm (ContinuousLinearMap.fst ℝ CTensor ℂ) {a, b}
    (smooth_euler c (partialTree c k u 0) 0 (smooth_partialTree_space c k u 0 0)
      (partialTree_zero c k u 0 0))).symm
  have hf : F.1 = 0 := hc.trans (coefficient_mixed_pair_metric_zero c k u hab ha hb hpure)
  have he : F = (0, F.2) := Prod.ext hf rfl
  calc
    deDonder 1 F = deDonder 1 (0, F.2) := congrArg (deDonder 1) he
    _ = (0, F.2) := by simp [deDonder, traceWith]
    _ = F := he.symm

private theorem same_side_unit_square (u v : Angle) :
    let k := signedLegs (opposite 1 u.val) (opposite 1 v.val)
    |squareMass k {Sum.inl 0, Sum.inl 1}| = 1 ∧
      |squareMass k {Sum.inr 0, Sum.inr 1}| = 1 := by
  intro k
  have hleft : k (.inl 0) + k (.inl 1) = (1, 0) := by
    simpa [k, signedLegs, total, Fin.sum_univ_two] using opposite_total 1 one_pos u
  have hright : k (.inr 0) + k (.inr 1) = (-1, 0) := by
    change -nullVec (opposite 1 v.val 0) + -nullVec (opposite 1 v.val 1) = _
    rw [← neg_add, show nullVec (opposite 1 v.val 0) + nullVec (opposite 1 v.val 1) = (1, 0) by
      simpa [total, Fin.sum_univ_two] using opposite_total 1 one_pos v]
    simp
  constructor
  · rw [squareMass, Finset.sum_pair (by decide), hleft]
    norm_num [minkowski]
  · rw [squareMass, Finset.sum_pair (by decide), hright]
    norm_num [minkowski]

private theorem same_kind_unit_square (u v : Angle) (a : Fin 2) :
    let r := (1 - ⟪u.val, v.val⟫_ℝ) / 2
    let k := signedLegs (opposite 1 u.val) (opposite 1 v.val)
    squareMass k {Sum.inl a, Sum.inr a} = r := by
  intro r k
  have hleg (w : Angle) (l : Fin 2) : ‖opposite 1 w.val l‖ = 1 / 2 := by
    fin_cases l <;> norm_num [opposite, norm_smul, norm_angle]
  rw [squareMass, Finset.sum_pair Sum.inl_ne_inr]
  simp only [k, signedLegs, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, nullVec,
    minkowski, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, hleg, add_neg_cancel,
    neg_zero, zero_mul, zero_add, inner_add_left, inner_add_right, inner_neg_left,
    inner_neg_right, real_inner_self_eq_norm_sq]
  fin_cases a <;> norm_num [opposite]
  all_goals
    simp only [real_inner_smul_left, real_inner_smul_right, real_inner_comm v.val u.val, r]
    ring

private theorem four_pair_cases :
    ∀ A : Finset I₄, A.card = 2 →
      A = {Sum.inl 0, Sum.inl 1} ∨ A = {Sum.inr 0, Sum.inr 1} ∨
      A = {Sum.inl 0, Sum.inr 0} ∨ A = {Sum.inl 1, Sum.inr 1} ∨
      A = {Sum.inl 0, Sum.inr 1} ∨ A = {Sum.inr 0, Sum.inl 1} := by
  decide

set_option maxHeartbeats 500000 in
private theorem unit_ordered_parameters_bound (c : Constants) :
    ∃ D : ℝ, ∀ (u v : Angle) (i j : Hel),
      let r := (1 - ⟪u.val, v.val⟫_ℝ) / 2
      let p := opposite 1 u.val
      let q := opposite 1 v.val
      let k := signedLegs p q
      let w := Sum.elim (fun a => basisMode (p a) (![sc, .inl j] a))
        (fun b => basisMode (q b) (![sc, .inl i] b))
      0 < r → ‖pairParameters c 1 (Real.sqrt r) k w‖ ≤ D := by
  classical
  obtain ⟨B, hB, hb⟩ := opposite_modes_bound 1 one_pos
  obtain ⟨C, hC, hc⟩ := pair_source_bound c B
  let M := 54 * ‖c.vertex‖
  let D := max B (max (2 * C) (max 2 (max C M)))
  have hD : 0 ≤ D := hB.trans (le_max_left _ _)
  refine ⟨D, ?_⟩
  intro u v i j r p q k w hr
  have hr₁ : r ≤ 1 := by dsimp [r]; linarith only [(abs_le.mp (angle_fraction u v).1).1]
  have hx := Real.sqrt_pos.mpr hr
  have hk : ‖k‖ ≤ B := (hb u v ![sc, .inl j] ![sc, .inl i]).1
  have hw : ‖w‖ ≤ B := (hb u v ![sc, .inl j] ![sc, .inl i]).2
  let F (A : Finset I₄) := coefficient A (euler c ∘ partialTree c k w 0)
  have hF (A : Finset I₄) : ‖deDonder 1 (F A)‖ ≤ C := hc k w hk hw A
  have hpure (a : I₄) : (w a).1 = 0 ∨ (w a).2 = 0 := by
    rcases a with a | a
    · fin_cases a <;> rcases j with ⟨j₁, j₂⟩ <;> simp [w, sc, basisMode, scalarMode, spatialPolarization]
    · fin_cases a <;> rcases i with ⟨i₁, i₂⟩ <;> simp [w, sc, basisMode, scalarMode, spatialPolarization]
  have hmix :
      ‖deDonder 1 (F {Sum.inl 0, Sum.inr 1})‖ ≤ M * |squareMass k {Sum.inl 0, Sum.inr 1}| ∧
      ‖deDonder 1 (F {Sum.inr 0, Sum.inl 1})‖ ≤ M * |squareMass k {Sum.inr 0, Sum.inl 1}| := by
    rcases i with ⟨i₁, i₂⟩
    rcases j with ⟨j₁, j₂⟩
    have h := ordered_mixed_pair_source_bound c 1 one_pos u v j₁ j₂ i₁ i₂
    have hl : (w (Sum.inl 0)).2 ≠ 0 := one_ne_zero
    have hr : (w (Sum.inr 0)).2 ≠ 0 := one_ne_zero
    have hl' : (w (Sum.inl 1)).2 = 0 := rfl
    have hr' : (w (Sum.inr 1)).2 = 0 := rfl
    unfold F
    rw [mixed_source_unit_propagator c k w Sum.inl_ne_inr hl hr' hpure,
      mixed_source_unit_propagator c k w Sum.inr_ne_inl hr hl' hpure]
    exact h
  have hreg : 2 * C ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have htwo : (2 : ℝ) ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCM : max C M ≤ D := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC' : C ≤ D := (le_max_left _ _).trans hCM
  have hM' : M ≤ D := (le_max_right _ _).trans hCM
  have hcur (A : Finset I₄) (hA : A ∈ internal I₄) :
      r * ‖deDonder (squareMass k A) (F A)‖ ≤ D := by
    have hcard : A.card = 2 := by
      have h := (Finset.mem_filter.mp hA).2
      simp only [PairIndex, Fintype.card_sum, Fintype.card_fin] at h
      omega
    have hchannels : |squareMass k A| = 1 ∨ |squareMass k A| = r ∨
        ‖deDonder 1 (F A)‖ ≤ M * |squareMass k A| := by
      rcases four_pair_cases A hcard with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (same_side_unit_square u v).1
      · exact Or.inl (same_side_unit_square u v).2
      · exact Or.inr (Or.inl ((congrArg abs (same_kind_unit_square u v 0)).trans (abs_of_pos hr)))
      · exact Or.inr (Or.inl ((congrArg abs (same_kind_unit_square u v 1)).trans (abs_of_pos hr)))
      · exact Or.inr (Or.inr hmix.1)
      · exact Or.inr (Or.inr hmix.2)
    rw [norm_pair_propagator]
    rcases hchannels with hm | hm | hm
    · rw [hm, div_one]
      exact ((mul_le_of_le_one_left (norm_nonneg _) hr₁).trans (hF A)).trans hC'
    · rw [hm, mul_div_cancel₀ _ hr.ne']
      exact (hF A).trans hC'
    · have hM : 0 ≤ M := by dsimp [M]; positivity
      have hbd : ‖deDonder 1 (F A)‖ / |squareMass k A| ≤ M := by
        by_cases h0 : |squareMass k A| = 0
        · simpa only [h0, div_zero] using hM
        exact (div_le_iff₀ (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0))).mpr hm
      exact ((mul_le_of_le_one_left (by positivity) hr₁).trans hbd).trans hM'
  simp only [pairParameters, Prod.norm_def, max_le_iff]
  refine ⟨hk.trans (le_max_left _ _), hw.trans (le_max_left _ _),
    (pi_norm_le_iff_of_nonneg hD).mpr ?_, (pi_norm_le_iff_of_nonneg hD).mpr ?_,
    (pi_norm_le_iff_of_nonneg hD).mpr ?_⟩
  · intro A
    split
    · rename_i hA
      rw [norm_pair_propagator]
      have hhalf : (1 / 2 : ℝ) ≤ |squareMass k A| := by simpa using hA
      exact ((div_le_div₀ hC (hF A) (by norm_num) hhalf).trans_eq (by ring)).trans hreg
    · simpa only [norm_zero] using hD
  · intro A
    split
    · rename_i hA
      have ht : ‖∑ i ∈ A, k i‖ ≤ 2 * 1 * Real.sqrt (r * (1 - r)) :=
        opposite_small_transfer 1 one_pos u v A hA.1 hA.2
      have hsqrt : Real.sqrt (r * (1 - r)) ≤ Real.sqrt r :=
        Real.sqrt_le_sqrt (mul_le_of_le_one_right hr.le (by linarith))
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hx).le, ← div_eq_inv_mul]
      apply le_trans _ htwo
      apply (div_le_iff₀ hx).mpr
      simpa using ht.trans (mul_le_mul_of_nonneg_left hsqrt (by norm_num : (0 : ℝ) ≤ 2 * 1))
    · simpa only [norm_zero] using hD
  · intro A
    split
    · rename_i hA
      rw [norm_smul, Real.sq_sqrt hr.le, Real.norm_of_nonneg hr.le]
      exact hcur A hA.1
    · simpa only [norm_zero] using hD

/-- The actual ordered four-leg tree has a uniform forward-weighted bound at
every positive rest mass. The backward endpoint is included. -/
theorem ordered_tree_forward_weight_bound (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℝ), 0 < m → ∀ (u v : Angle) (i j : Hel),
      (1 - ⟪v.val, u.val⟫_ℝ) *
        ‖treeEntry c (opposite m u.val) (opposite m v.val) ![sc, .inl j] ![sc, .inl i]‖ ≤ m^2 * C := by
  classical
  obtain ⟨D, hD⟩ := unit_ordered_parameters_bound c
  obtain ⟨C, hC, hP⟩ := pairProfile_bound c D
  have hunit (u v : Angle) (i j : Hel) :
      (1 - ⟪v.val, u.val⟫_ℝ) *
        ‖treeEntry c (opposite 1 u.val) (opposite 1 v.val) ![sc, .inl j] ![sc, .inl i]‖ ≤ 2 * C := by
    let r := (1 - ⟪u.val, v.val⟫_ℝ) / 2
    let p := opposite 1 u.val
    let q := opposite 1 v.val
    let k := signedLegs p q
    let w := Sum.elim (fun a => basisMode (p a) (![sc, .inl j] a))
      (fun b => basisMode (q b) (![sc, .inl i] b))
    have hr : r ∈ Set.Icc (0 : ℝ) 1 := by
      obtain ⟨hl, hu⟩ := abs_le.mp (angle_fraction u v).1
      dsimp [r]
      constructor <;> linarith
    have he : (1 - ⟪v.val, u.val⟫_ℝ) = 2 * r := by
      dsimp [r]
      linarith only [real_inner_comm v.val u.val]
    change _ * ‖tree c k w‖ ≤ _
    rw [he, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    rcases hr.1.eq_or_lt with hzero | hpos
    · simpa only [← hzero, zero_mul] using hC
    have hx := Real.sqrt_pos.mpr hpos
    have hx₁ : Real.sqrt r ≤ 1 := Real.sqrt_le_one.mpr hr.2
    have ht := hP _ (hD u v i j hpos) (Real.sqrt r) ⟨hx.le, hx₁⟩
    rw [pairProfile_tree c 1 _ hx.ne', norm_smul, Real.norm_of_nonneg (by positivity),
      show Real.sqrt r ^ 4 = r^2 by rw [show 4 = 2*2 by decide, pow_mul, Real.sq_sqrt hr.1],
      Real.sq_sqrt hr.1, pow_two, mul_assoc, mul_comm C] at ht
    exact (mul_le_mul_iff_right₀ hpos).mp ht
  refine ⟨2 * C, by positivity, ?_⟩
  intro m hm u v i j
  have he (w : Angle) : opposite m w.val = m • opposite 1 w.val := by
    funext a
    fin_cases a <;> simp [opposite, smul_smul, div_eq_mul_inv]
  rw [he u, he v, treeEntry_dilate c m hm, norm_smul, Real.norm_of_nonneg (sq_nonneg m), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hunit u v i j) (sq_nonneg m)

end QG.Scalar.Scattering
