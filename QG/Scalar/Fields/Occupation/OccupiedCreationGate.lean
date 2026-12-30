import QG.Scalar.Fields.Occupation.OccupiedCreationShell
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! A smooth annular continuation gate equal to one on the defect-enlarged
support of the centered physical shear shell. -/

noncomputable section

open Set MeasureTheory
open scoped Classical ContDiff

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel Boson
open private weightTerm radialTerm radius scale rho_mem mu_bounds from QG.Boson.Dyadic
open private shellWeight_legLower from QG.Scalar.Fields.Occupation.OccupiedCreationShell

private def annularLog (j : ℕ) : ℝ := Real.log (2 + (2 : ℝ) ^ j)

private theorem annularLog_pos (j : ℕ) : 0 < annularLog j :=
  Real.log_pos (by linarith [show 0 < (2 : ℝ) ^ j by positivity])

private def annularRadiusSq (k : Shell 3) : ℝ := ∑ i, ‖k i‖ ^ 2

/-- Closed radial shell and leg bounds in the original dimensionless
shear coordinates. This includes the boundary of the active set. -/
def annularCubicShellRegion (j : ℕ) (k : Shell 3) : Prop :=
  (1 / 2 : ℝ) ≤ radius k ∧ radius k ≤ 2 ∧
    ∀ i, 1 ≤ Real.sqrt (annularLog j) * ‖k i‖

private theorem annularScaledNorm (j : ℕ) (k : Shell 3) (i : Fin 3) :
    ‖(-(anchorShellScale j • k)) i‖ = anchorShellScale j * ‖k i‖ := by
  simp [Pi.neg_apply, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (anchorShellScale_pos j).le]

private theorem annularScaledRadius (j : ℕ) (k : Shell 3) :
    radius (-(anchorShellScale j • k)) = anchorShellScale j * radius k := by
  unfold radius
  simp_rw [annularScaledNorm, mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (anchorShellScale_pos j).le]

/-- The exact dyadic cutoff forces the stated radial and leg bounds in
the dimensionless coefficient. The assertion holds at every momentum. -/
theorem cubicDimensionlessCreation_mem_annular (c : Constants) (cut : ShearCut) (j : ℕ)
    (k : Shell 3) (a : Spins 3) (h : cubicDimensionlessCreation c cut j k a ≠ 0) :
    cut.first ≤ j ∧ annularCubicShellRegion j k := by
  have hj : cut.first ≤ j := by
    by_contra! hj
    apply h
    simp [cubicDimensionlessCreation, cubicLabCreation, cubicProjectSpins,
      cubicLabCreationRaw, cubicLabWhiteShell, not_le.mpr hj]
  let q := -(anchorShellScale j • k)
  have hq : weightTerm cut q (j - cut.first) ≠ 0 := by
    intro hzero
    apply h
    simp [cubicDimensionlessCreation, cubicLabCreation, cubicProjectSpins,
      cubicLabCreationRaw, cubicLabWhiteShell, hj, ← show q = -(anchorShellScale j • k) from rfl,
      hzero]
  have hscale : scale cut (j - cut.first) = (2 : ℝ) ^ j := by
    rw [scale, Nat.sub_add_cancel hj]
  have hinv : scale cut (j - cut.first) * anchorShellScale j = 1 := by
    rw [hscale, anchorShellScale, mul_inv_cancel₀ (by positivity)]
  have hρ : cut.rho (scale cut (j - cut.first) * radius q) ≠ 0 := by
    intro hr
    apply hq
    rw [weightTerm, radialTerm, hr, zero_mul]
  have hr := rho_mem cut hρ
  change scale cut (j - cut.first) * radius (-(anchorShellScale j • k)) ∈
    Set.Ioo (1 / 2 : ℝ) 2 at hr
  rw [annularScaledRadius, ← mul_assoc, hinv, one_mul] at hr
  refine ⟨hj, hr.1.le, hr.2.le, fun i => ?_⟩
  have hi := shellWeight_legLower cut q (j - cut.first) hq i
  change 1 < (scale cut (j - cut.first) * Real.sqrt (Real.log (2 + scale cut (j - cut.first)))) *
    ‖(-(anchorShellScale j • k)) i‖ at hi
  rw [annularScaledNorm, show Real.log (2 + scale cut (j - cut.first)) = annularLog j by
    rw [hscale, annularLog]] at hi
  calc
    1 ≤ _ := hi.le
    _ = Real.sqrt (annularLog j) * ‖k i‖ := by
      rw [mul_mul_mul_comm, hinv, one_mul]

/-- The actual coefficient is identically zero outside its active radial
and leg region, including earlier absolute shell indices. -/
theorem cubicDimensionlessCreation_zero_off_annular (c : Constants) (cut : ShearCut) (j : ℕ)
    (k : Shell 3) (a : Spins 3) (h : ¬ (cut.first ≤ j ∧ annularCubicShellRegion j k)) :
    cubicDimensionlessCreation c cut j k a = 0 :=
  Classical.byContradiction fun ha => h (cubicDimensionlessCreation_mem_annular c cut j k a ha)

private def annularCubicLegGate (cut : ShearCut) (j : ℕ) (x : Space3) : ℝ :=
  cut.mu (18 * annularLog j * ‖x‖ ^ 2) * (1 - cut.mu (‖x‖ ^ 2 / 9))

/-- The centered radial factor and the three output annuli use the smooth
step of the original shear cut, evaluated at squared norms. -/
def annularCubicGate (cut : ShearCut) (j : ℕ) (k : Shell 3) : ℝ :=
  cut.mu (8 * annularRadiusSq (cubicCenter k)) * ∏ i, annularCubicLegGate cut j (k i)

theorem annularCubicGate_smooth (cut : ShearCut) (j : ℕ) :
    ContDiff ℝ ∞ (annularCubicGate cut j) := by
  have hμ := contDiff_infty.mpr fun n => (cut.smooth n).2
  have ha (i : Fin 3) : ContDiff ℝ ∞ (fun k : Shell 3 => k i) := contDiff_apply ℝ Space3 i
  have hs : ContDiff ℝ ∞ (fun k : Shell 3 => ∑ i, k i) := by
    simp only [Fin.sum_univ_three]
    exact ((ha 0).add (ha 1)).add (ha 2)
  have hc (i : Fin 3) : ContDiff ℝ ∞ (fun k : Shell 3 => cubicCenter k i) :=
    (ha i).sub (hs.const_smul (1 / 3 : ℝ))
  have hsum : ContDiff ℝ ∞ (fun k : Shell 3 => annularRadiusSq (cubicCenter k)) := by
    simp only [annularRadiusSq, Fin.sum_univ_three]
    exact (((hc 0).norm_sq ℝ).add ((hc 1).norm_sq ℝ)).add ((hc 2).norm_sq ℝ)
  unfold annularCubicGate
  refine (hμ.comp (contDiff_const.mul hsum)).mul (contDiff_prod fun i _ => ?_)
  have hsq := (ha i).norm_sq ℝ
  exact (hμ.comp (contDiff_const.mul hsq)).mul
    (contDiff_const.sub (hμ.comp (hsq.div_const 9)))

theorem annularCubicGate_complex_smooth (cut : ShearCut) (j : ℕ) :
    ContDiff ℝ ∞ (fun k => (annularCubicGate cut j k : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (annularCubicGate_smooth cut j)

theorem annularCubicGate_isometry (cut : ShearCut) (j : ℕ)
    (U : Space3 →ₗᵢ[ℝ] Space3) (k : Shell 3) :
    annularCubicGate cut j (fun i => U (k i)) = annularCubicGate cut j k := by
  have hcenter (i : Fin 3) :
      cubicCenter (fun l => U (k l)) i = U (cubicCenter k i) := by
    simp only [cubicCenter, map_sub, map_smul, map_sum]
  simp only [annularCubicGate, annularRadiusSq, annularCubicLegGate, hcenter, LinearIsometry.norm_map]

theorem annularCubicGate_neg (cut : ShearCut) (j : ℕ) (k : Shell 3) :
    annularCubicGate cut j (-k) = annularCubicGate cut j k := by
  have hcenter (i : Fin 3) : cubicCenter (-k) i = -(cubicCenter k i) := by
    simp only [cubicCenter, Pi.neg_apply, Finset.sum_neg_distrib, smul_neg, neg_sub_neg, neg_sub]
  simp only [annularCubicGate, annularRadiusSq, annularCubicLegGate, hcenter, Pi.neg_apply, norm_neg]

theorem annularCubicGate_bounds (cut : ShearCut) (j : ℕ) (k : Shell 3) :
    0 ≤ annularCubicGate cut j k ∧ annularCubicGate cut j k ≤ 1 := by
  have hleg (i : Fin 3) : 0 ≤ annularCubicLegGate cut j (k i) ∧
      annularCubicLegGate cut j (k i) ≤ 1 := by
    obtain ⟨ha₀, ha₁⟩ := mu_bounds cut (18 * annularLog j * ‖k i‖ ^ 2)
    obtain ⟨hb₀, hb₁⟩ := mu_bounds cut (‖k i‖ ^ 2 / 9)
    exact ⟨mul_nonneg ha₀ (sub_nonneg.mpr hb₁), ((mul_le_mul_of_nonneg_right ha₁ (sub_nonneg.mpr hb₁)).trans (by simpa using sub_le_self (1 : ℝ) hb₀))⟩
  obtain ⟨hr₀, hr₁⟩ := mu_bounds cut (8 * annularRadiusSq (cubicCenter k))
  exact ⟨mul_nonneg hr₀ (Finset.prod_nonneg fun i _ => (hleg i).1),
    (mul_le_mul_of_nonneg_right hr₁ (Finset.prod_nonneg fun i _ => (hleg i).1)).trans
      (by simpa only [one_mul] using Finset.prod_le_one₀ (fun i _ => (hleg i).1) (fun i _ => (hleg i).2))⟩

theorem annularCubicGate_zero_of_small_leg (cut : ShearCut) (j : ℕ) (k : Shell 3) (i : Fin 3)
    (h : 18 * annularLog j * ‖k i‖ ^ 2 ≤ 1) : annularCubicGate cut j k = 0 := by
  have hz : annularCubicLegGate cut j (k i) = 0 := by
    rw [annularCubicLegGate, cut.step.2.1 _ h, zero_mul]
  rw [annularCubicGate, Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]

theorem annularCubicGate_zero_outside (cut : ShearCut) (j : ℕ) (k : Shell 3)
    (hk : k ∉ Metric.closedBall (0 : Shell 3) 5) : annularCubicGate cut j k = 0 := by
  have hn : ¬ ‖k‖ ≤ 5 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hk
  obtain ⟨i, hi⟩ := not_forall.mp (fun h => hn ((pi_norm_le_iff_of_nonneg (by norm_num)).2 h))
  have hx : 2 ≤ ‖k i‖ ^ 2 / 9 := by
    have hi' : 5 ≤ ‖k i‖ := (lt_of_not_ge hi).le
    nlinarith [sq_nonneg (‖k i‖ - 5)]
  have hz : annularCubicLegGate cut j (k i) = 0 := by
    rw [annularCubicLegGate, cut.step.2.2 _ hx, sub_self, mul_zero]
  rw [annularCubicGate, Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]

theorem annularCubicGate_compact (cut : ShearCut) (j : ℕ) :
    HasCompactSupport (annularCubicGate cut j) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Shell 3) 5)
  intro k hk
  exact Classical.byContradiction fun hn => hk (annularCubicGate_zero_outside cut j k hn)

private theorem annularDefect_le_scale (j : ℕ) :
    anchorDefectRadius (anchorShellScale j) ≤ anchorShellScale j := by
  have hr : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  unfold anchorDefectRadius
  apply Real.rpow_le_self_of_le_one (anchorShellScale_pos j).le
  · exact inv_le_one_of_one_le₀ hr
  · norm_num

private theorem annularDefect_log (j : ℕ) :
    anchorDefectRadius (anchorShellScale j) * Real.sqrt (annularLog j) ≤ 2 := by
  let r := (2 : ℝ) ^ j
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hs : Real.sqrt (annularLog j) ≤ 2 * r := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hl : annularLog j ≤ 2 + r - 1 := Real.log_le_sub_one_of_pos (by positivity)
    nlinarith [sq_nonneg (r - 1)]
  calc
    _ ≤ anchorShellScale j * (2 * r) :=
      mul_le_mul (annularDefect_le_scale j) hs (Real.sqrt_nonneg _)
        (anchorShellScale_pos j).le
    _ = 2 := by
      change r⁻¹ * (2 * r) = 2
      field_simp

private theorem annularCenter_dist (k : Shell 3) (i : Fin 3) :
    ‖k i - cubicCenter k i‖ = ‖∑ l, k l‖ / 3 := by
  simp [cubicCenter, sub_sub_cancel, norm_smul, div_eq_mul_inv, mul_comm]

private theorem annularSlot_le_radius (k : Shell 3) (i : Fin 3) : ‖k i‖ ≤ radius k := by
  change ‖k i‖ ≤ Real.sqrt (annularRadiusSq k)
  rw [← Real.sqrt_sq (norm_nonneg (k i))]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun l _ => sq_nonneg ‖k l‖) (Finset.mem_univ i))

/-- The gate equals one on the centered closed shell enlarged by the
whole defect ball. The estimate also keeps the output screen arguments
away from zero throughout this set. -/
theorem annularCubicGate_eq_one (cut : ShearCut) (j : ℕ) (k : Shell 3)
    (hk : annularCubicShellRegion j (cubicCenter k))
    (hd : ‖∑ i, k i‖ ≤ anchorDefectRadius (anchorShellScale j)) :
    annularCubicGate cut j k = 1 := by
  have hcenter : 2 ≤ 8 * annularRadiusSq (cubicCenter k) := by
    have hrs : 0 ≤ annularRadiusSq (cubicCenter k) := Finset.sum_nonneg fun i _ => sq_nonneg _
    have he := Real.sq_sqrt hrs
    have hlo : 1 / 2 ≤ Real.sqrt (annularRadiusSq (cubicCenter k)) := hk.1
    nlinarith [sq_nonneg (Real.sqrt (annularRadiusSq (cubicCenter k)) - 1 / 2)]
  have hσ : anchorShellScale j ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hδ : ‖∑ i, k i‖ ≤ 1 := hd.trans ((annularDefect_le_scale j).trans hσ)
  have hsqrt := Real.sqrt_nonneg (annularLog j)
  have hslots (i : Fin 3) : 2 ≤ 18 * annularLog j * ‖k i‖ ^ 2 ∧ ‖k i‖ ^ 2 / 9 ≤ 1 := by
    have hd₁ : Real.sqrt (annularLog j) * (‖∑ l, k l‖ / 3) ≤ 2 / 3 := by
      have hb := (mul_le_mul_of_nonneg_left hd hsqrt).trans (by
        simpa only [mul_comm] using annularDefect_log j)
      linarith [show Real.sqrt (annularLog j) * (‖∑ l, k l‖ / 3) =
        (Real.sqrt (annularLog j) * ‖∑ l, k l‖) / 3 by ring]
    have ht : ‖cubicCenter k i‖ ≤ ‖k i‖ + ‖∑ l, k l‖ / 3 := by
      have hh := norm_sub_le (k i) (k i - cubicCenter k i)
      simpa only [sub_sub_cancel, annularCenter_dist] using hh
    have ht' := mul_le_mul_of_nonneg_left ht hsqrt
    rw [mul_add] at ht'
    have hl : 1 / 3 ≤ Real.sqrt (annularLog j) * ‖k i‖ := by linarith [hk.2.2 i]
    have hl₂ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 3) hl 2
    rw [mul_pow, Real.sq_sqrt (annularLog_pos j).le] at hl₂
    have hu : ‖k i‖ ≤ 3 := by
      have hh := norm_sub_le (cubicCenter k i) (cubicCenter k i - k i)
      rw [sub_sub_cancel, norm_sub_rev (cubicCenter k i), annularCenter_dist] at hh
      linarith [((annularSlot_le_radius (cubicCenter k) i).trans hk.2.1)]
    have hu₂ := pow_le_pow_left₀ (norm_nonneg _) hu 2
    constructor <;> linarith
  rw [annularCubicGate, cut.step.2.2 _ hcenter, one_mul]
  apply Finset.prod_eq_one
  intro i _
  rw [annularCubicLegGate, cut.step.2.2 _ (hslots i).1, cut.step.2.1 _ (hslots i).2,
    sub_zero, mul_one]

/-- On the defect ball the smooth cutoff changes no value of the exact
centered and reprojected coefficient. -/
theorem annularCubicGate_mul_extended (c : Constants) (cut : ShearCut) (j : ℕ)
    (k : Shell 3) (a : Spins 3) (hd : ‖∑ i, k i‖ ≤ anchorDefectRadius (anchorShellScale j)) :
    (annularCubicGate cut j k : ℂ) * cubicExtended (cubicDimensionlessCreation c cut j) k a =
      cubicExtended (cubicDimensionlessCreation c cut j) k a := by
  by_cases hk : cut.first ≤ j ∧ annularCubicShellRegion j (cubicCenter k)
  · rw [annularCubicGate_eq_one cut j k hk.2 hd, Complex.ofReal_one, one_mul]
  · have hz : cubicExtended (cubicDimensionlessCreation c cut j) k a = 0 := by
      unfold cubicExtended
      exact Finset.sum_eq_zero fun b _ => by
        rw [cubicDimensionlessCreation_zero_off_annular c cut j _ b hk, zero_mul]
    rw [hz, mul_zero]

/-- The occupied-shell assembly with its actual smooth annular gate. -/
def annularCanonicalCubicShellInput (c : Constants) (cut : ShearCut) (j : ℕ) :
    CubicShellInput :=
  canonicalCubicShellInput c cut j (fun k => (annularCubicGate cut j k : ℂ))
    (annularCubicGate_complex_smooth cut j).continuous.measurable
    (fun k => by
      rw [Complex.norm_real, Real.norm_of_nonneg (annularCubicGate_bounds cut j k).1]
      exact (annularCubicGate_bounds cut j k).2)
    5 (fun k hk => by rw [annularCubicGate_zero_outside cut j k hk, Complex.ofReal_zero])

end QG.Scalar.Fields.OccupiedSandwich
