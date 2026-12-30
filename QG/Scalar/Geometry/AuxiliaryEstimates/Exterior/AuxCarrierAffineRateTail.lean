import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffineEntranceFree

/-! Split a Cauchy rate into its flat free contribution, the flat Newton
derivative, and the variation of its analytic coefficient. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical QG.Geometry
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private eventually_initialCarrier_cauchyRateCore from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCauchyRateFamily
open private rateCorrection rateCorrection_norm_le affineSum_measurable affineSum_bound from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxAffineCarrier
open private evalMode_add from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualModes
open private modeSourceNorm_zero' from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCanonicalCarrier

private def flatCarrierRateLoad (c : Constants) (Q : ℝ) (u : CarrierData) (g : RateIndex → ℝ) :
    ModeDensity :=
  ∑ i, fun l ξ => (g i : ℂ) * carrierFreeRates c Q u i l ξ

set_option maxRecDepth 3500 in
set_option maxHeartbeats 6000000 in
theorem eventually_initialCarrier_cauchyRateTail {κ : Type*} [Fintype κ] [Nonempty κ]
    (g : κ → RateIndex → (ValueIndex → ℝ) → ℝ)
    (hg : ∀ k i, AnalyticAt ℝ (g k i) 0) (c : Constants) (B L : ℝ) :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ᶠ S in atTop,
      ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∀ z ∈ RealAuxiliaryModeGraph 45 Q, ‖z‖ ≤ L * weakScale S ^ 2 →
      ∀ k, ∃ T : ModeDensity, (∀ l, Measurable (T l)) ∧
        (∀ p : ℝ≥0∞, p = 1 ∨ p = 2 →
          modeSourceNorm 45 p T ≤ K * ENNReal.ofReal (weakScale S^2)) ∧
        ∀ (θ : ℝ) (y : Amp), SmoothEnergy y →
          (∀ i, position y i = alongCarrier Q θ (u.q i) ∧ velocity y i = alongCarrier Q θ (u.p i)) →
          ∀ x, let a := reconstructedAux Q (fun j => graphDensity 45 (z j)) θ
            evalMode Q T θ x + evalMode Q (flatCarrierRateLoad c Q u (fun i => g k i 0)) θ x =
              ((∑ i, g k i (densityValueOffset (baseDensityValues c y a x)) *
                (baseDensityRates c y a x).entry i : ℝ) : ℂ) := by
  let g' (k : κ) (i : RateIndex) (a : ValueIndex → ℝ) := g k i a - g k i 0
  obtain ⟨C,hC,hS⟩ := eventually_initialCarrier_cauchyRateCore g'
    (fun k i => (hg k i).fun_sub analyticAt_const) c B L
  let K₁ := freeCarrierConstant c * ENNReal.ofReal B + affineRateConstant * ENNReal.ofReal L
  let K₂ := freeCarrierConstant c * ENNReal.ofReal B + affineValueConstant * ENNReal.ofReal L
  let D := ∑ k : κ, ∑ i : RateIndex, ‖(g k i 0 : ℂ)‖ₑ
  let K := C * K₂ * K₁ + D * (affineRateConstant * ENNReal.ofReal L)
  have hK₁ : K₁ < ∞ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top affineRateConstant_lt_top ENNReal.ofReal_lt_top⟩
  have hK₂ : K₂ < ∞ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top affineValueConstant_lt_top ENNReal.ofReal_lt_top⟩
  have hD : D < ∞ := ENNReal.sum_lt_top.mpr fun k _ => ENNReal.sum_lt_top.mpr fun i _ => enorm_lt_top
  have hK : K < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top hC hK₂) hK₁,
    ENNReal.mul_lt_top hD (ENNReal.mul_lt_top affineRateConstant_lt_top ENNReal.ofReal_lt_top)⟩
  refine ⟨K,hK,?_⟩
  filter_upwards [hS, eventually_ge_atTop (1 : ℝ), weakScale_tendsto_zero.eventually_lt_const zero_lt_one]
    with S hS hS₁ hμ₁
  intro Q u hu z hz hZ k
  obtain ⟨N,hNm,hNp,_,hNread⟩ := hS Q u hu z hz hZ k
  let R := ENNReal.ofReal (weakScale S ^ 2)
  let A (i : RateIndex) := rateCorrection 45 z i
  let F := carrierFreeRates c Q u
  let coeff (i : RateIndex) : ℝ := g k i 0
  let Z (f : RateIndex → ModeDensity) : ModeDensity :=
    ∑ i, fun l ξ => (coeff i : ℂ) * f i l ξ
  have hμ : 0 ≤ weakScale S := weakScale_nonneg hS₁
  have hR : R ≤ 1 := ENNReal.ofReal_le_one.mpr (pow_le_one₀ hμ hμ₁.le)
  have hAM : ∀ i l, Measurable (A i l) := fun i =>
    affineSum_measurable _ (fun j => affineAuxJetMode_measurable 45 z (.inr j))
  have hFM := carrierFreeRates_measurable c Q u
  have hAp (i : RateIndex) {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2) :
      modeSourceNorm 45 p (A i) ≤ (affineRateConstant * ENNReal.ofReal L) * R := by
    refine (rateCorrection_norm_le z i hp).trans ?_
    rw [mul_assoc, ← ENNReal.ofReal_mul' (sq_nonneg (weakScale S))]
    exact mul_le_mul' le_rfl (by simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hZ)
  have hNp' (p : ℝ≥0∞) (hp : p = 1 ∨ p = 2) : modeSourceNorm 45 p N ≤ (C*K₂*K₁) * R := by
    have hExp (x : ℝ) : ENNReal.ofReal (x * weakScale S ^ 2) = ENNReal.ofReal x * R :=
      ENNReal.ofReal_mul' (sq_nonneg _)
    have hCost : freeCarrierConstant c * ENNReal.ofReal (B * weakScale S) +
        affineRateConstant * ENNReal.ofReal (L * weakScale S ^ 2) ≤ K₁ := by
      rw [ENNReal.ofReal_mul' hμ, hExp L]
      exact add_le_add (mul_le_mul' le_rfl (mul_le_one' le_rfl (ENNReal.ofReal_le_one.mpr hμ₁.le)))
        (mul_le_mul' le_rfl (mul_le_one' le_rfl hR))
    have hh := hNp p hp
    simp only [g', sub_self, Complex.ofReal_zero, enorm_zero, Finset.sum_const_zero, zero_add,
      hExp, ← mul_assoc, ← add_mul] at hh
    refine hh.trans ?_
    calc
      C * K₂ * R * (freeCarrierConstant c * ENNReal.ofReal (B * weakScale S) +
        affineRateConstant * ENNReal.ofReal L * R) =
          (C*K₂) * (freeCarrierConstant c * ENNReal.ofReal (B * weakScale S) +
            affineRateConstant * ENNReal.ofReal (L * weakScale S ^ 2)) * R := by
              rw [hExp L]
              ac_rfl
      _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl hCost) le_rfl
  have hZM (f : RateIndex → ModeDensity) (hf : ∀ i l, Measurable (f i l)) :
      ∀ l, Measurable (Z f l) := affineSum_measurable coeff hf
  have hZAp (p : ℝ≥0∞) (hp : p = 1 ∨ p = 2) :
      modeSourceNorm 45 p (Z A) ≤ (D * (affineRateConstant * ENNReal.ofReal L)) * R := by
    have hp₁ : 1 ≤ p := by rcases hp with rfl | rfl <;> norm_num
    refine (affineSum_bound coeff hp₁ (fun i => hAp i hp)).trans ?_
    have hdk : (∑ i : RateIndex, ‖(coeff i : ℂ)‖ₑ) ≤ D :=
      Finset.single_le_sum (f := fun k => ∑ i : RateIndex, ‖(g k i 0 : ℂ)‖ₑ)
        (fun _ _ => zero_le) (Finset.mem_univ k)
    exact (mul_le_mul' hdk le_rfl).trans_eq (by simp only [mul_assoc])
  have hRa : affineRateConstant * ENNReal.ofReal L < ∞ :=
    ENNReal.mul_lt_top affineRateConstant_lt_top ENNReal.ofReal_lt_top
  have hZA₁ := (hZAp 1 (Or.inl rfl)).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top hD hRa) ENNReal.ofReal_lt_top)
  have hN₁ := (hNp' 1 (Or.inl rfl)).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top hC hK₂) hK₁) ENNReal.ofReal_lt_top)
  refine ⟨N + Z A, fun l => (hNm l).add (hZM A hAM l), ?_, ?_⟩
  · intro p hp
    have hp₁ : 1 ≤ p := by rcases hp with rfl | rfl <;> norm_num
    exact (modeSourceNorm_add_le 45 hp₁ _ _).trans
      ((add_le_add (hNp' p hp) (hZAp p hp)).trans_eq (by rw [← add_mul]))
  · intro θ y hy hyread x a
    have hF₁ (i : RateIndex) : modeSourceNorm 45 1 (F i) < ∞ :=
      ((CarrierInput_freeBudgets (s := 45) le_rfl c hu).2.1 i).trans_lt
        (ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top)
    have hA₁ (i : RateIndex) : modeSourceNorm 45 1 (A i) < ∞ :=
      (hAp i (Or.inl rfl)).trans_lt (ENNReal.mul_lt_top hRa ENNReal.ofReal_lt_top)
    have hRate := (evalMode_initialCarrier_affineSource (by decide : 1 ≤ 45) le_rfl c hu hz
      θ hy hyread x).2
    have hSums (f : RateIndex → ModeDensity) (hf : ∀ i l, Measurable (f i l))
        (hn : ∀ i, modeSourceNorm 45 1 (f i) < ∞) :
        evalMode Q (Z f) θ x = ∑ i, (coeff i : ℂ) * evalMode Q (f i) θ x := by
      unfold Z
      rw [evalMode_sum (s := 45)]
      · exact Finset.sum_congr rfl fun i _ => evalMode_const_mul Q θ x _ _
      · exact fun i l => (measurable_const.mul (hf i l)).aestronglyMeasurable
      · intro i
        rw [modeSourceNorm_const_mul]
        exact ENNReal.mul_lt_top enorm_lt_top (hn i)
    have hR (i : RateIndex) : evalMode Q (A i) θ x + evalMode Q (F i) θ x =
        ((baseDensityRates c y a x).entry i : ℂ) := by
      rw [add_comm, ← evalMode_add Q θ x (fun l => (hFM i l).aestronglyMeasurable)
        (fun l => (hAM i l).aestronglyMeasurable) (hF₁ i) (hA₁ i)]
      exact hRate i
    change evalMode Q (N + Z A) θ x + evalMode Q (Z F) θ x = _
    rw [evalMode_add Q θ x (fun l => (hNm l).aestronglyMeasurable)
      (fun l => (hZM A hAM l).aestronglyMeasurable) hN₁ hZA₁,
      hNread θ y hy hyread x, hSums A hAM hA₁, hSums F hFM hF₁, add_assoc,
      ← Finset.sum_add_distrib]
    simp only [← mul_add, hR, ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    simp only [g', coeff]
    exact Finset.sum_congr rfl fun _ _ => by ring

end QG.Scalar.Geometry.AuxiliaryPrice
