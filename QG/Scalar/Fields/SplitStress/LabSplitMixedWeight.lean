import QG.Scalar.Fields.SplitStress.LabSplitOrdinary

/-! The mixed kernel with the two removal factors divided out. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab
open Boson.Labels (transformSchwartz transformSchwartz_apply)
open private mixedLegConstant mixedLegConstant_nonneg mixedLeg_le from QG.Scalar.Fields.SplitStress.LabSplitMixed
open private schurEnvelope schurEnvelope_nonneg schurEnvelope_scaled_integrable
  schurEnvelope_scaled_integral from QG.Scalar.Fields.SplitStress.LabSplitSchur
open private normalization_nonneg from QG.Scalar.Fields.SplitStress.LabSplitOrdinary

set_option autoImplicit false

/-- The square root of the capped energy of one active leg. -/
def labSplitMixedLegWeight (h b : ℝ) (k : Space3) : ℝ := Real.sqrt (min 1 (h * ‖k‖ + b))

private theorem mixedLegWeight_pos {h b : ℝ} (hh : 0 < h) (hb : 0 ≤ b)
    {k : Space3} (hk : k ≠ 0) : 0 < labSplitMixedLegWeight h b k :=
  Real.sqrt_pos.mpr (lt_min zero_lt_one (add_pos_of_pos_of_nonneg (mul_pos hh (norm_pos_iff.mpr hk)) hb))

private def mixedDividedLegConstant (c : Constants) : ℝ :=
  mixedLegConstant c / Real.sqrt (min 1 c.hbar)

private theorem mixedDividedLeg_le (c : Constants) (h : Mat3) (hh : h.PosDef)
    (hclose : ∀ a b, |h a b - (1 : Mat3) a b| ≤ 3 / 16) {b : ℝ} (hb : 0 ≤ b)
    (j : Index) (k : Space3) (i : Component) :
    ‖labSplitY c h j k i‖ / labSplitMixedLegWeight c.hbar b k ≤
      mixedDividedLegConstant c * Real.sqrt (1 + ‖k‖) := by
  have hB := mixedLegConstant_nonneg c
  let d := min 1 c.hbar
  have hd : 0 < d := lt_min zero_lt_one c.quantum
  by_cases hk : k = 0
  · simp only [hk, labSplitY_zero, norm_zero, zero_div, add_zero, Real.sqrt_one, mul_one]
    exact div_nonneg hB (Real.sqrt_nonneg _)
  have hm := mixedLegWeight_pos c.quantum hb hk
  have hD : d * ‖k‖ ≤ (1 + ‖k‖) * min 1 (c.hbar * ‖k‖ + b) := by
    rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
    apply le_min
    · exact (mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)).trans
        (le_add_of_nonneg_left zero_le_one)
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans ?_
      have hA : 0 ≤ c.hbar * ‖k‖ + b := add_nonneg (mul_nonneg c.quantum.le (norm_nonneg _)) hb
      exact (le_add_of_nonneg_right hb).trans
        (le_mul_of_one_le_left hA (le_add_of_nonneg_right (norm_nonneg _)))
  have hS := Real.sqrt_le_sqrt hD
  rw [Real.sqrt_mul hd.le, Real.sqrt_mul (by positivity : 0 ≤ 1 + ‖k‖)] at hS
  have hRatio : Real.sqrt ‖k‖ / labSplitMixedLegWeight c.hbar b k ≤
      Real.sqrt (1 + ‖k‖) / Real.sqrt d :=
    (div_le_div_iff₀ hm (Real.sqrt_pos.mpr hd)).2 ((mul_comm _ _).trans_le hS)
  calc
    _ ≤ (mixedLegConstant c * Real.sqrt ‖k‖) / labSplitMixedLegWeight c.hbar b k :=
      div_le_div_of_nonneg_right (mixedLeg_le c h hh hclose j k i) hm.le
    _ ≤ mixedLegConstant c * (Real.sqrt (1 + ‖k‖) / Real.sqrt d) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hRatio hB
    _ = _ := by unfold mixedDividedLegConstant d; ring

private def mixedWeightedSchwartz (c : Constants) (R : Smoothing) : SchwartzMap Space3 ℂ :=
  (labSplitFourierNormalization * mixedDividedLegConstant c ^ 2) • transformSchwartz R.u

/-- The common envelope mass constant for the mixed removal estimate. -/
def labSplitMixedWeightedConstant (c : Constants) (R : Smoothing) : ℝ :=
  labSplitSchurConstant (mixedWeightedSchwartz c R)

/-- The envelope depends only on the difference of the active momenta. -/
def labSplitMixedWeightedEnvelope (c : Constants) (R : Smoothing) (ρ : ℝ) (z : Space3) : ℝ :=
  max 1 ρ⁻¹ * schurEnvelope (mixedWeightedSchwartz c R) (ρ • z)

theorem labSplitMixedWeightedEnvelope_nonneg (c : Constants) (R : Smoothing) (ρ : ℝ) (z : Space3) :
    0 ≤ labSplitMixedWeightedEnvelope c R ρ z :=
  mul_nonneg (zero_le_one.trans (le_max_left _ _)) (schurEnvelope_nonneg _ _)

theorem labSplitMixedWeightedEnvelope_measurable (c : Constants) (R : Smoothing) (ρ : ℝ) :
    Measurable (labSplitMixedWeightedEnvelope c R ρ) := by
  have hScale : Continuous (fun z : Space3 => ρ • z) := by fun_prop
  have hG := (mixedWeightedSchwartz c R).continuous.comp hScale
  exact measurable_const.mul ((measurable_const.add hScale.measurable.norm).mul hG.measurable.norm)

theorem labSplitMixedWeightedEnvelope_integrable (c : Constants) (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (labSplitMixedWeightedEnvelope c R ρ) :=
  schurEnvelope_scaled_integrable (mixedWeightedSchwartz c R) hρ

theorem labSplitMixedWeightedEnvelope_integral (c : Constants) (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ) :
    (∫ z, labSplitMixedWeightedEnvelope c R ρ z) = labSplitMixedWeightedConstant c R * max 1 ρ⁻¹ / ρ ^ 3 := by
  simpa only [labSplitMixedWeightedEnvelope, labSplitMixedWeightedConstant, labSplitSchurBound, mul_comm] using
    schurEnvelope_scaled_integral (mixedWeightedSchwartz c R) hρ

section Kernels

variable (c : Constants) (R : Smoothing) (h : Mat3) (j j' : Index) (i i' : Component) (ρ b : ℝ)

/-- The normalized mixed kernel divided by both active-leg factors. -/
def labSplitMixedWeightedKernel (P : Space3 → Space3 → ℂ) (k l : Space3) : ℂ :=
  ((labSplitFourierNormalization : ℂ) * labSplitMixedKernel c R h j j' i i' ρ P k l) /
    ((labSplitMixedLegWeight c.hbar b k : ℂ) * (labSplitMixedLegWeight c.hbar b l : ℂ))

/-- The quotient of the literal stage integral. Its incoming energy factor is already present. -/
def labSplitOrdinaryMixedWeighted (r : Space3) (n : ℕ) (k l : Space3) : ℂ :=
  labSplitOrdinaryMixed c R h j j' i i' ρ r n k l /
    ((labSplitMixedLegWeight c.hbar b k : ℂ) * (labSplitMixedLegWeight c.hbar b l : ℂ))

/-- The same quotient with the limiting multiplier. -/
def labSplitOrdinaryMixedWeightedLimit (r : Space3) : Space3 → Space3 → ℂ :=
  labSplitMixedWeightedKernel c R h j j' i i' ρ b (labSplitMixedMultiplierLimit R ρ r)

theorem labSplitOrdinaryMixedWeighted_eq_kernel (hρ : 0 < ρ) (r : Space3) (n : ℕ) (k l : Space3) :
    labSplitOrdinaryMixedWeighted c R h j j' i i' ρ b r n k l =
      labSplitMixedWeightedKernel c R h j j' i i' ρ b (labSplitMixedMultiplier R ρ r n) k l := by
  rw [labSplitOrdinaryMixedWeighted, labSplitMixedWeightedKernel,
    labSplitOrdinaryMixed_eq_kernel c R h j j' i i' ρ r n hρ]

/-- Putting the active-leg factors back recovers the normalized kernel
at every momentum, including zero momentum. -/
theorem labSplitMixedWeightedKernel_mul (hb : 0 ≤ b) (P : Space3 → Space3 → ℂ) (k l : Space3) :
    labSplitMixedWeightedKernel c R h j j' i i' ρ b P k l *
        ((labSplitMixedLegWeight c.hbar b k : ℂ) * (labSplitMixedLegWeight c.hbar b l : ℂ)) =
      (labSplitFourierNormalization : ℂ) * labSplitMixedKernel c R h j j' i i' ρ P k l := by
  by_cases hk : k = 0
  · simp [hk, labSplitMixedWeightedKernel, labSplitMixedKernel, labSplitY_zero]
  by_cases hl : l = 0
  · simp [hl, labSplitMixedWeightedKernel, labSplitMixedKernel, labSplitY_zero]
  exact div_mul_cancel₀ _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr (mixedLegWeight_pos c.quantum hb hk).ne')
    (Complex.ofReal_ne_zero.mpr (mixedLegWeight_pos c.quantum hb hl).ne'))

theorem labSplitOrdinaryMixedWeighted_mul (hρ : 0 < ρ) (hb : 0 ≤ b) (r : Space3) (n : ℕ) (k l : Space3) :
    labSplitOrdinaryMixedWeighted c R h j j' i i' ρ b r n k l *
        ((labSplitMixedLegWeight c.hbar b k : ℂ) * (labSplitMixedLegWeight c.hbar b l : ℂ)) =
      labSplitOrdinaryMixed c R h j j' i i' ρ r n k l := by
  rw [labSplitOrdinaryMixedWeighted_eq_kernel c R h j j' i i' ρ b hρ,
    labSplitMixedWeightedKernel_mul c R h j j' i i' ρ b hb,
    labSplitOrdinaryMixed_eq_kernel c R h j j' i i' ρ r n hρ]

theorem labSplitOrdinaryMixedWeightedLimit_mul (hb : 0 ≤ b) (r k l : Space3) :
    labSplitOrdinaryMixedWeightedLimit c R h j j' i i' ρ b r k l *
        ((labSplitMixedLegWeight c.hbar b k : ℂ) * (labSplitMixedLegWeight c.hbar b l : ℂ)) =
      (labSplitFourierNormalization : ℂ) *
        labSplitMixedKernel c R h j j' i i' ρ (labSplitMixedMultiplierLimit R ρ r) k l :=
  labSplitMixedWeightedKernel_mul c R h j j' i i' ρ b hb (labSplitMixedMultiplierLimit R ρ r) k l

theorem labSplitMixedWeightedKernel_measurable {P : Space3 → Space3 → ℂ}
    (hP : Measurable (fun p : Space3 × Space3 => P p.1 p.2)) :
    Measurable (fun p : Space3 × Space3 => labSplitMixedWeightedKernel c R h j j' i i' ρ b P p.1 p.2) := by
  have hm : Measurable (fun k : Space3 => (labSplitMixedLegWeight c.hbar b k : ℂ)) := by
    unfold labSplitMixedLegWeight
    fun_prop
  exact (measurable_const.mul (labSplitMixedKernel_measurable c R h j j' i i' ρ P hP)).div
    ((hm.comp measurable_fst).mul (hm.comp measurable_snd))

theorem labSplitOrdinaryMixedWeighted_measurable (hρ : 0 < ρ) (r : Space3) (n : ℕ) :
    Measurable (fun p : Space3 × Space3 => labSplitOrdinaryMixedWeighted c R h j j' i i' ρ b r n p.1 p.2) := by
  simp_rw [labSplitOrdinaryMixedWeighted_eq_kernel c R h j j' i i' ρ b hρ]
  exact labSplitMixedWeightedKernel_measurable c R h j j' i i' ρ b (labSplitMixedMultiplier_measurable R hρ r n)

theorem labSplitOrdinaryMixedWeightedLimit_measurable (hρ : 0 < ρ) (r : Space3) :
    Measurable (fun p : Space3 × Space3 => labSplitOrdinaryMixedWeightedLimit c R h j j' i i' ρ b r p.1 p.2) :=
  labSplitMixedWeightedKernel_measurable c R h j j' i i' ρ b (labSplitMixedMultiplierLimit_bounds R hρ r).1

theorem labSplitOrdinaryMixedWeighted_tendsto (hρ : 0 < ρ) (r k l : Space3) :
    Tendsto (fun n => labSplitOrdinaryMixedWeighted c R h j j' i i' ρ b r n k l) atTop
      (𝓝 (labSplitOrdinaryMixedWeightedLimit c R h j j' i i' ρ b r k l)) := by
  let A := (labSplitFourierNormalization : ℂ) * labSplitMixedKernel c R h j j' i i' ρ (fun _ _ => 1) k l
  let D := (labSplitMixedLegWeight c.hbar b k : ℂ) * (labSplitMixedLegWeight c.hbar b l : ℂ)
  have hFactor (P : Space3 → Space3 → ℂ) :
      labSplitMixedWeightedKernel c R h j j' i i' ρ b P k l = A * P k l / D := by
    simp only [labSplitMixedWeightedKernel, A, D, labSplitMixedKernel, mul_one, mul_assoc]
  simp_rw [labSplitOrdinaryMixedWeighted_eq_kernel c R h j j' i i' ρ b hρ,
    labSplitOrdinaryMixedWeightedLimit, hFactor, div_eq_mul_inv]
  exact ((labSplitMixedMultiplier_tendsto R ρ r k l).const_mul A).mul_const D⁻¹

end Kernels

private theorem mixedDividedWeight_le (k l : Space3) :
    Real.sqrt (1 + ‖k‖) * Real.sqrt (1 + ‖l‖) / (1 + ‖l‖) ≤ 1 + ‖k - l‖ := by
  have htri : ‖k‖ ≤ ‖k - l‖ + ‖l‖ := by
    simpa only [sub_add_cancel] using norm_add_le (k - l) l
  have hprod : 1 + ‖k‖ ≤ (1 + ‖k - l‖) * (1 + ‖l‖) := by
    nlinarith [mul_nonneg (norm_nonneg (k - l)) (norm_nonneg l)]
  refine ((div_le_iff₀ (by positivity : 0 < 1 + ‖l‖)).2 ?_).trans
    (Real.sqrt_le_self_iff.2 (Or.inr (le_add_of_nonneg_right (norm_nonneg _))))
  have hs := Real.sqrt_le_sqrt hprod
  rw [Real.sqrt_mul (by positivity : 0 ≤ 1 + ‖k - l‖)] at hs
  calc
    _ ≤ (Real.sqrt (1 + ‖k - l‖) * Real.sqrt (1 + ‖l‖)) * Real.sqrt (1 + ‖l‖) :=
      mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
    _ = _ := by rw [mul_assoc, ← pow_two, Real.sq_sqrt (by positivity)]

theorem labSplitMixedWeightedKernel_norm_le (c : Constants) (R : Smoothing) (h : Mat3)
    (j j' : Index) (i i' : Component) {ρ b : ℝ} (hρ : 0 < ρ) (hb : 0 ≤ b)
    (hh : h.PosDef) (hclose : ∀ a b, |h a b - (1 : Mat3) a b| ≤ 3 / 16)
    {P : Space3 → Space3 → ℂ} (hP : ∀ k l, ‖P k l‖ ≤ 1) (k l : Space3) :
    ‖labSplitMixedWeightedKernel c R h j j' i i' ρ b P k l‖ ≤ labSplitMixedWeightedEnvelope c R ρ (k - l) := by
  let W (j : Index) (k : Space3) (i : Component) := ‖labSplitY c h j k i‖ / labSplitMixedLegWeight c.hbar b k
  let B := mixedDividedLegConstant c
  let z := k - l
  have hB : 0 ≤ B := div_nonneg (mixedLegConstant_nonneg c) (Real.sqrt_nonneg _)
  have hW (j : Index) (k : Space3) (i : Component) : 0 ≤ W j k i :=
    div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hκ := normalization_nonneg
  have hNorm : ‖z‖ = ρ⁻¹ * ‖ρ • z‖ := by
    rw [norm_smul, Real.norm_of_nonneg hρ.le, ← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul]
  have hScale : 1 + ‖z‖ ≤ max 1 ρ⁻¹ * (1 + ‖ρ • z‖) := by
    rw [hNorm, mul_add, mul_one]
    exact add_le_add (le_max_left _ _)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  calc
    _ = (labSplitFourierNormalization * (W j k i * W j' l i' / (1 + ‖l‖)) * ‖transform R.u (ρ • z)‖) * ‖P k l‖ := by
      simp only [labSplitMixedWeightedKernel, labSplitMixedKernel, norm_div, norm_mul, Complex.norm_conj,
        Complex.norm_real, Real.norm_of_nonneg hκ, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖l‖),
        Real.norm_of_nonneg (Real.sqrt_nonneg _), labSplitMixedLegWeight, W, z]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ labSplitFourierNormalization * (W j k i * W j' l i' / (1 + ‖l‖)) * ‖transform R.u (ρ • z)‖ :=
      mul_le_of_le_one_right (mul_nonneg (mul_nonneg hκ
        (div_nonneg (mul_nonneg (hW j k i) (hW j' l i')) (by positivity))) (norm_nonneg _)) (hP k l)
    _ ≤ labSplitFourierNormalization * ((B * Real.sqrt (1 + ‖k‖)) * (B * Real.sqrt (1 + ‖l‖)) /
        (1 + ‖l‖)) * ‖transform R.u (ρ • z)‖ := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul (mixedDividedLeg_le c h hh hclose hb j k i)
          (mixedDividedLeg_le c h hh hclose hb j' l i') (hW j' l i') (by positivity)) (by positivity)) hκ)
        (norm_nonneg _)
    _ = (Real.sqrt (1 + ‖k‖) * Real.sqrt (1 + ‖l‖) / (1 + ‖l‖)) *
        ‖mixedWeightedSchwartz c R (ρ • z)‖ := by
      rw [mixedWeightedSchwartz, smul_apply, norm_smul, Real.norm_of_nonneg (mul_nonneg hκ (sq_nonneg _)),
        transformSchwartz_apply]
      unfold B
      ring
    _ ≤ (max 1 ρ⁻¹ * (1 + ‖ρ • z‖)) * ‖mixedWeightedSchwartz c R (ρ • z)‖ :=
      mul_le_mul_of_nonneg_right ((mixedDividedWeight_le k l).trans hScale) (norm_nonneg _)
    _ = _ := by simp only [labSplitMixedWeightedEnvelope, schurEnvelope, mul_assoc, z]

/-- The stage and limiting mixed quotients share the same difference envelope. -/
theorem labSplitOrdinaryMixedWeighted_norm_le (c : Constants) (R : Smoothing) (h : Mat3)
    (j j' : Index) (i i' : Component) {ρ b : ℝ} (hρ : 0 < ρ) (hb : 0 ≤ b)
    (hh : h.PosDef) (hclose : ∀ a b, |h a b - (1 : Mat3) a b| ≤ 3 / 16) (r : Space3) :
    (∀ n k l, ‖labSplitOrdinaryMixedWeighted c R h j j' i i' ρ b r n k l‖ ≤
      labSplitMixedWeightedEnvelope c R ρ (k - l)) ∧
    (∀ k l, ‖labSplitOrdinaryMixedWeightedLimit c R h j j' i i' ρ b r k l‖ ≤
      labSplitMixedWeightedEnvelope c R ρ (k - l)) := by
  constructor
  · intro n k l
    rw [labSplitOrdinaryMixedWeighted_eq_kernel c R h j j' i i' ρ b hρ]
    exact labSplitMixedWeightedKernel_norm_le c R h j j' i i' hρ hb hh hclose
      (labSplitMixedMultiplier_norm_le R hρ r n) k l
  · exact labSplitMixedWeightedKernel_norm_le c R h j j' i i' hρ hb hh hclose
      (labSplitMixedMultiplierLimit_bounds R hρ r).2

end QG.Scalar.Fields
