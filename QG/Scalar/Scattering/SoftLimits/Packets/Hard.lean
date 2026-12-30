import QG.Scalar.Scattering.PhaseSpace.Kinematics

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel

private theorem nullVec_smul (a : ℝ) (ha : 0 ≤ a) (p : Space3) :
    nullVec (a • p) = a • nullVec p := by
  simp only [nullVec, Prod.smul_mk, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, smul_eq_mul]

private theorem minkowski_smul_self (a : ℝ) (p : Four) :
    minkowski (a • p) (a • p) = a ^ 2 * minkowski p p := by
  simp only [minkowski, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_left,
    real_inner_smul_right]
  ring

theorem total_smul {n : ℕ} (a : ℝ) (ha : 0 ≤ a) (p : Shell n) :
    total (a • p) = a • total p := by
  simp only [total, Pi.smul_apply, nullVec_smul a ha, Finset.smul_sum]

theorem invariantMass_smul (a : ℝ) (ha : 0 ≤ a) (p : Four) :
    invariantMass (a • p) = a * invariantMass p := by
  rw [invariantMass, minkowski_smul_self, ← mul_neg, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
  rfl

theorem signedLegs_smul {r s : ℕ} (a : ℝ) (ha : 0 ≤ a) (p : Shell r) (q : Shell s) :
    signedLegs (a • p) (a • q) = a • signedLegs p q := by
  funext i
  cases i <;>
    simp only [signedLegs, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Pi.smul_apply,
      nullVec_smul a ha, smul_neg]

theorem squareMass_smul {ι : Type} (a : ℝ) (k : ι → Four) (B : Finset ι) :
    squareMass (a • k) B = a ^ 2 * squareMass k B := by
  simp only [squareMass, Pi.smul_apply, ← Finset.smul_sum, minkowski_smul_self]

/-- A single positive dilation threshold makes the ordinary window equal to one
on the conserving pairs of compact hard sets. -/
theorem ordinary_hard {r s : ℕ} (A : CollisionData) (c : Constants)
    {P : Set (Shell r)} {Q : Set (Shell s)} (hp : Hard P Q) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ p ∈ P, ∀ q ∈ Q,
      (∑ i, signedLegs p q i) = 0 → ordinaryWindow A c (a • p) (a • q) = 1 := by
  obtain ⟨hcompact, _, δ, hδ, hmass, _, hvirtuality⟩ := hp
  have hcontinuous : Continuous (fun p : Shell r => invariantMass (total p)) := by
    unfold invariantMass minkowski total nullVec
    fun_prop
  obtain ⟨M₀, hM₀⟩ := hcompact.bddAbove_image hcontinuous.continuousOn
  let M := max 1 M₀
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  let L := c.vertex * M
  have hL : 0 < L := mul_pos (vertex_pos c) hM
  let T := 2 / (δ / M ^ 2)
  have hT : 0 ≤ T := by
    dsimp [T]
    positivity
  let ε := min (A.R (r + s) / (2 * L)) (Real.exp (-T) / L)
  have hε : 0 < ε := lt_min
    (div_pos (A.decreasing.2.1 _) (mul_pos (by norm_num) hL))
    (div_pos (Real.exp_pos _) hL)
  filter_upwards [Ioo_mem_nhdsGT hε] with a ha
  intro p hp q hq hconservation
  obtain ⟨ha_pos, ha_small⟩ := ha
  let m := invariantMass (total p)
  have hm : 0 < m := hδ.trans_le (hmass p hp).2
  have hmM : m ≤ M := (hM₀ ⟨p, hp, rfl⟩).trans (le_max_right _ _)
  let z := c.vertex * (a * m)
  have hz : 0 < z := mul_pos (vertex_pos c) (mul_pos ha_pos hm)
  have hzL : z ≤ a * L := calc
    z = a * (c.vertex * m) := by dsimp [z]; ring
    _ ≤ a * L := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hmM (vertex_pos c).le) ha_pos.le
  have hR : 0 < A.R (r + s) := A.decreasing.2.1 _
  have hceiling : 2 * (z / A.R (r + s)) ≤ 1 := by
    have haR : a ≤ A.R (r + s) / (2 * L) := ha_small.le.trans (min_le_left _ _)
    have haR' := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hL)).mp haR
    rw [← mul_div_assoc, div_le_iff₀ hR, one_mul]
    linarith
  have hlog : T ≤ Real.log (1 / z) := by
    have haT : a ≤ Real.exp (-T) / L := ha_small.le.trans (min_le_right _ _)
    have hzT : z ≤ Real.exp (-T) := hzL.trans ((le_div_iff₀ hL).mp haT)
    have hlogz := Real.log_le_log hz hzT
    rw [Real.log_exp] at hlogz
    rw [one_div, Real.log_inv]
    linarith
  unfold ordinaryWindow
  dsimp only
  rw [total_smul a ha_pos.le, invariantMass_smul a ha_pos.le, signedLegs_smul a ha_pos.le]
  change A.zeta (z / A.R (r + s)) * (∏ B ∈ internal (PairIndex r s),
    A.χ ((1 + Real.log (1 / z)) * |squareMass (a • signedLegs p q) B| / (a * m) ^ 2)) = 1
  rw [CollisionData.zeta, A.step.2.1 _ hceiling, sub_zero, one_mul]
  refine Finset.prod_eq_one fun B hB => A.step.2.2 _ ?_
  have hBδ := hvirtuality p hp q hq hconservation B hB
  have hnormalized : δ / M ^ 2 ≤ |squareMass (signedLegs p q) B| / m ^ 2 :=
    div_le_div₀ (abs_nonneg _) hBδ (sq_pos_of_pos hm) (pow_le_pow_left₀ hm.le hmM _)
  have hscale : |squareMass (a • signedLegs p q) B| / (a * m) ^ 2 =
      |squareMass (signedLegs p q) B| / m ^ 2 := by
    rw [squareMass_smul, abs_mul, abs_of_nonneg (sq_nonneg a), mul_pow,
      mul_div_mul_left _ _ (pow_ne_zero 2 ha_pos.ne')]
  rw [mul_div_assoc, hscale]
  calc
    2 = T * (δ / M ^ 2) := (div_mul_cancel₀ _ (div_pos hδ (sq_pos_of_pos hM)).ne').symm
    _ ≤ (1 + Real.log (1 / z)) * (|squareMass (signedLegs p q) B| / m ^ 2) := by
      exact mul_le_mul (by linarith) hnormalized (by positivity) (by linarith)

end QG.Scalar.Scattering
