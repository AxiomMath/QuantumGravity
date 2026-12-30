import QG.Scalar.Geometry.Normalization.CalibrationCutTail
import QG.Scalar.Geometry.Normalization.PriorGaussianShearRay
import QG.Boson.LegActions

/-! The Wick part of a fixed annular probe vanishes in the physical
dilation limit on a fixed finite prior stage. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Geometry.PriorGaussian

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration

set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 4
set_option synthInstance.maxSize 768

private theorem shear_trilinear_bound {c : Constants} (E : Shear c) (u v w : realFrameSpace) :
    ‖E.A u v w‖ ≤ Real.sqrt (contractionCost E.C / 2 ^ E.cut.first) * ‖u‖ * ‖v‖ * ‖w‖ := by
  have hnorm (d : realFrameSpace) : normAmp (frameRep d) = ‖d‖ := by
    rw [normAmp, realFrame_pair_rep, Complex.ofReal_re, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  let M := fun k => E.C * shellMajorant E.cut.first k
  let I (a : Spins 3) := ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => E.K k a)
    (frameRep u) (frameRep v) (frameRep w) p
  have hi (a : Spins 3) : ‖I a‖ ≤ Real.sqrt (∫ k, M k ^ 2) * ‖u‖ * ‖v‖ * ‖w‖ := by
    rw [← hnorm u, ← hnorm v, ← hnorm w]
    exact spinTriple_bound (a 0) (a 1) (a 2) (E.measurable a)
      ((shellMajorant_mem E.cut.first).const_mul E.C) (fun k => E.bound k a 1)
      (frameRep_real u).1 (frameRep_real v).1 (frameRep_real w).1
  have he : contractionCost E.C / 2 ^ E.cut.first =
      (Fintype.card (Spins 3) : ℝ) ^ 2 * (∫ k, M k ^ 2) := by
    simp only [M, mul_pow, integral_const_mul]
    rw [shellMajorant_sq E.cut.first]
    unfold contractionCost
    ring
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), E.eval, Real.norm_eq_abs]
  calc
    _ ≤ ‖∑ a, I a‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ a, ‖I a‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Spins 3, Real.sqrt (∫ k, M k ^ 2) * ‖u‖ * ‖v‖ * ‖w‖ :=
      Finset.sum_le_sum fun a _ => hi a
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private theorem shift_dilate_norm_le {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f) :
    ‖shift (dilate L f)‖ ≤ 2 * normAmp f := by
  have h := shift_bound (dilate_valid hL hf)
  rwa [show normAmp (dilate L f) = normAmp f by simp only [normAmp, dilate_pair hL]] at h

private theorem shift_dilate_soft {f : Amp} (hf : Annular f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ᵐ k ∂volume, ε < ‖k‖ → frameRep (shift (dilate L f)) k = 0 := by
  obtain ⟨m, M, _, _, hs⟩ := hf.2.2
  filter_upwards [eventually_gt_atTop (max 0 (M / ε))] with L hL
  have hLp : 0 < L := (le_max_left _ _).trans_lt hL
  filter_upwards [shift_rep (dilate_valid hLp hf.1)] with k hk hbig
  have hM : M < ‖L • k‖ := by
    rw [norm_smul, Real.norm_of_nonneg hLp.le]
    have hh := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hL)
    nlinarith only [hh, mul_lt_mul_of_pos_left hbig hLp]
  have hplus : f (L • k) = 0 := hs _ fun h => (not_le_of_gt hM) h.2
  have hminus : f (-(L • k)) = 0 := hs _ fun h =>
    (not_le_of_gt hM) (by simpa only [norm_neg] using h.2)
  rw [hk]
  funext j
  by_cases hj : j = sc <;>
    simp [shiftAmp, rotateScalar, signAmp, undoScalar, realMate, dilate, hplus, hminus, hj]

variable {p : Prior} {n : ℕ} {S : Tangent}

/-- The Wick column budget for the fixed annular probe tends to zero at
large physical dilation, on the actual cut and with the same covariance. -/
theorem white_prior_soft_wickBudget {c : Constants} (E : Shear c) (b : WhiteBasis)
    (D : Difference p n S) {f : Amp} (hf : Annular f) :
    Tendsto (fun L : ℝ => wickSecondBudget (E.form (shift (dilate L f))) b
      (whiteCovarianceBound D L)) atTop (𝓝 0) := by
  let B := 2 * normAmp f
  let C := 1 + ∑ i, |D.weight i| * (2 * normAmp (D.dir i)) ^ 2
  have hB : 0 ≤ B := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  obtain ⟨K, hK, hcut⟩ := shear_exists c
  let β (N : ℕ) := contractionCost K / (2 : ℝ) ^ (E.cut.first + N)
  have hβ₀ (N : ℕ) : 0 ≤ β N := div_nonneg (contractionCost_nonneg _) (by positivity)
  have hβ : Tendsto β atTop (𝓝 0) := by
    have ht := (contractionCost_limit K).comp (tendsto_add_atTop_nat E.cut.first)
    change Tendsto (fun n : ℕ => contractionCost K / (2 : ℝ) ^ (n + E.cut.first)) atTop (𝓝 0) at ht
    simpa only [β, Nat.add_comm] using ht
  let price (N : ℕ) := 2 * C ^ 2 * (9 * β N * B ^ 2) +
    C * (3 * Real.sqrt (β N) * B ^ 2) ^ 2 +
    (Real.sqrt (β N) * B ^ 3 + (3 * Real.sqrt (β N) * B) * (C - 1)) ^ 2
  have hprice : Tendsto price atTop (𝓝 0) := by
    have hcont : Continuous (fun x : ℝ => 2 * C ^ 2 * (9 * x * B ^ 2) +
      C * (3 * Real.sqrt x * B ^ 2) ^ 2 +
      (Real.sqrt x * B ^ 3 + (3 * Real.sqrt x * B) * (C - 1)) ^ 2) := by fun_prop
    simpa [price, Function.comp_def] using (hcont.tendsto 0).comp hβ
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨N, hN⟩ := (hprice.eventually_lt_const hη).exists
  obtain ⟨F, hF, hFK⟩ := hcut (cutTail E.cut N)
  obtain ⟨ε, hε, hs⟩ := cutTail_trilinear_eq E F N hF
  filter_upwards [eventually_gt_atTop (0 : ℝ), shift_dilate_soft hf hε] with L hL hLsoft
  let d := shift (dilate L f)
  let P := E.form d
  let cL := whiteCovarianceBound D L
  have hd : ‖d‖ ≤ B := shift_dilate_norm_le hL hf.1
  have hc₁ : 1 ≤ cL := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  have hc₂ : cL ≤ C := by
    apply add_le_add_right (Finset.sum_le_sum fun i _ => ?_)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (shift_dilate_norm_le hL (D.regular i).1) 2) (abs_nonneg _)
  have he (v w : realFrameSpace) : E.A d v w = F.A d v w := hs d v w hLsoft
  have hβeq : contractionCost F.C / (2 : ℝ) ^ F.cut.first = β N := by rw [hF, hFK]; rfl
  have hmatrix : (∑' ij : ℕ × ℕ, P.matrix b ij.1 ij.2 ^ 2) ≤ 9 * β N * B ^ 2 := by
    have hz (i j : ℕ) : P.matrix b i j = (F.form d).matrix b i j := by
      simp only [P, WickForm.matrix, E.form_B, F.form_B, he]
    simp_rw [hz]
    apply (F.form_hs b d).trans
    rw [hβeq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2)
      (mul_nonneg (by norm_num) (hβ₀ _))
  have hA (v w : realFrameSpace) : ‖E.A d v w‖ ≤ Real.sqrt (β N) * B * ‖v‖ * ‖w‖ := by
    rw [he]
    apply (shear_trilinear_bound F d v w).trans
    rw [hβeq]
    gcongr
  have hPB : ‖P.B‖ ≤ 3 * Real.sqrt (β N) * B := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    change ‖(E.form d).B v w‖ ≤ _
    rw [E.form_B, norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (3 : ℝ))]
    exact (mul_le_mul_of_nonneg_left (hA v w) (by norm_num)).trans_eq (by ring)
  have hPL : ‖P.L‖ ≤ 3 * Real.sqrt (β N) * B ^ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    change ‖(E.form d).L w‖ ≤ _
    rw [E.form_L, norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (3 : ℝ))]
    refine (mul_le_mul_of_nonneg_left (hA d w) (by norm_num)).trans ?_
    calc
      _ ≤ 3 * (Real.sqrt (β N) * B * B * ‖w‖) := by gcongr
      _ = _ := by ring
  have hPr : |P.r| ≤ Real.sqrt (β N) * B ^ 3 := by
    change ‖(E.form d).r‖ ≤ _
    rw [E.form_r]
    refine (hA d d).trans ?_
    calc
      _ ≤ Real.sqrt (β N) * B * B * B := by gcongr
      _ = _ := by ring
  have hbudget : wickSecondBudget P b cL ≤ price N := by
    unfold wickSecondBudget price
    have hc : 0 ≤ cL := zero_le_one.trans hc₁
    have hcs : 0 ≤ cL - 1 := sub_nonneg.mpr hc₁
    have hm : 0 ≤ ∑' ij : ℕ × ℕ, P.matrix b ij.1 ij.2 ^ 2 := tsum_nonneg fun _ => sq_nonneg _
    gcongr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
    unfold wickSecondBudget
    exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (tsum_nonneg fun _ => sq_nonneg _))
      (mul_nonneg (zero_le_one.trans hc₁) (sq_nonneg _))) (sq_nonneg _))]
  exact hbudget.trans_lt hN

end QG.Scalar.Geometry.PriorGaussian
