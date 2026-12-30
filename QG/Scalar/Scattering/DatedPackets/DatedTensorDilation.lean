import QG.Scalar.Scattering.DatedPackets.FastTensorKernel
import QG.Scalar.Fields.Returns.Gap.RareReturnBareOpening
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Dilation of the signed tensor kernel and its fixed-parent fibre integral. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Boson Boson.TensorTests Fields
open private screenCoordinate_positiveScale from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairPlane
open private planeTriple_neg cutoff_weight_neg from QG.Scalar.Fields.Returns.Gap.RareReturnBareOpening

private theorem shearFilter_reflect (cut : ShearCut) (L : ℝ) (z : Space3 × Space3) :
    rareShearFilter cut L (-z) = rareShearFilter cut L z := by
  unfold rareShearFilter
  rw [smul_neg]
  change cut.weight (planeTriple (-(L⁻¹ • z).1, -(L⁻¹ • z).2)) = _
  rw [planeTriple_neg, cutoff_weight_neg]

private theorem screenedShear_scale (c : Constants) (cut : ShearCut) (a b d : Axis × Axis)
    {L : ℝ} (hL : 0 < L) (z : Space3 × Space3) (hz : ∀ j, planeTriple z j ≠ 0) :
    (Real.sqrt L⁻¹ : ℂ) *
        ((rareShearFilter cut 1 (L⁻¹ • z) : ℂ) * fastShearScreen c a b d (L⁻¹ • z)) =
      (rareShearFilter cut L z : ℂ) * fastShearScreen c a b d z := by
  simp only [fastShearScreen, Finset.mul_sum]
  refine Finset.sum_congr rfl fun rs _ => ?_
  rw [Prod.smul_fst, Prod.smul_snd, ← smul_add,
    screenCoordinate_positiveScale _ _ (inv_pos.mpr hL)]
  have h := fastShear_plane c cut hL z hz ![tt a.1 a.2, tt b.1 b.2, tt rs.1 rs.2]
  have hFilter : rareShearFilter cut 1 (L⁻¹ • z) = cut.weight (planeTriple (L⁻¹ • z)) := by
    simp only [rareShearFilter, inv_one, one_smul]
  rw [hFilter]
  rw [fastShear_kernel] at h
  simpa only [mul_assoc] using
    congrArg (fun q : ℂ => q * screenCoordinate (tt d.1 d.2) (z.1 + z.2) (tt rs.1 rs.2)) h

/-- Simultaneous dilation of the reflected shear and conjugated gap terms. -/
theorem datedTensor_kernel_scale (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (a b d : Axis × Axis) (α β : ℂ) {L : ℝ} (hL : 0 < L) (z : Space3 × Space3)
    (hz : ∀ j, planeTriple z j ≠ 0) :
    (Real.sqrt L⁻¹ : ℂ) * fastTensorKernel c cut D a b d α β 1 (L⁻¹ • z) =
      fastTensorKernel c cut D a b d α β L z := by
  let B : ℂ := Real.sqrt L⁻¹
  let S₁ : ℂ := rareShearFilter cut 1 (L⁻¹ • z)
  let S₂ : ℂ := rareShearFilter cut L z
  have hzNeg (j : Fin 3) : planeTriple (-z) j ≠ 0 := by
    change planeTriple (-z.1, -z.2) j ≠ 0
    rw [planeTriple_neg]
    exact neg_ne_zero.mpr (hz j)
  have hDirect := screenedShear_scale c cut a b d hL z hz
  have hReflect : B * (S₁ * conj (fastShearScreen c a b d (-(L⁻¹ • z)))) =
      S₂ * conj (fastShearScreen c a b d (-z)) := by
    simpa only [B, S₁, S₂, map_mul, Complex.conj_ofReal, smul_neg, shearFilter_reflect] using
      congrArg (starRingEnd ℂ) (screenedShear_scale c cut a b d hL (-z) hzNeg)
  have hShear : B * (S₁ * fastTensorShear c a b d (L⁻¹ • z)) =
      S₂ * fastTensorShear c a b d z := by
    calc
      _ = (B * (S₁ * fastShearScreen c a b d (L⁻¹ • z)) +
          B * (S₁ * conj (fastShearScreen c a b d (-(L⁻¹ • z))))) / 2 := by
        rw [fastTensorShear]
        ring
      _ = _ := by
        rw [hDirect, hReflect, fastTensorShear]
        change (S₂ * fastShearScreen c a b d z + S₂ * conj (fastShearScreen c a b d (-z))) / 2 = _
        ring
  have hGap : B * conj (fastTensorGap c a b d (L⁻¹ • z)) =
      conj (fastTensorGap c a b d z) := by
    simpa only [B, map_mul, Complex.conj_ofReal] using
      congrArg (starRingEnd ℂ) (fastTensorGap_scale c a b d (inv_pos.mpr hL) z)
  have hFilter : rareGapFilter cut D 1 (L⁻¹ • z) = rareGapFilter cut D L z := by
    simp only [rareGapFilter, inv_one, one_smul]
  calc
    _ = α * (B * (S₁ * fastTensorShear c a b d (L⁻¹ • z))) +
        β * (rareGapFilter cut D L z : ℂ) * (B * conj (fastTensorGap c a b d (L⁻¹ • z))) := by
      rw [fastTensorKernel, hFilter]
      change B * (α * S₁ * _ + β * (rareGapFilter cut D L z : ℂ) * _) = _
      ring
    _ = _ := by
      rw [hShear, hGap, fastTensorKernel]
      change α * (S₂ * _) + _ = α * S₂ * _ + _
      rw [mul_assoc α]

/-- The fixed-parent fibre integral and its integrability both transport through
positive dilation. The excluded zero daughter momenta are volume-null. -/
theorem datedTensor_dilation (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (a b d : Axis × Axis) (α β : ℂ) {L : ℝ} (hL : 0 < L) (f g : Amp)
    {k : Space3} (hk : k ≠ 0) :
    let J (r : ℝ) (f g : Amp) (k y : Space3) :=
      fastTensorKernel c cut D a b d α β r (y,k-y) *
        f y (tt a.1 a.2) * g (k-y) (tt b.1 b.2)
    let U := J 1 (dilate L f) (dilate L g) (L⁻¹ • k)
    let V := J L f g k
    ((Real.sqrt L⁻¹ : ℂ) * (∫ y, U y) = ∫ y, V y) ∧
      (Integrable U ↔ Integrable V) := by
  intro J U V
  let B : ℂ := Real.sqrt L⁻¹
  let A : ℂ := (L ^ (3 : ℕ) : ℝ)
  have hB : B ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (inv_pos.mpr hL)).ne'
  have hA : A ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hL.ne')
  have hCoef : (↑(L ^ (3 / 2 : ℝ)) : ℂ) * ↑(L ^ (3 / 2 : ℝ)) = A := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hL, show (3 / 2 : ℝ) + 3 / 2 = 3 by norm_num]
    exact congrArg Complex.ofReal (Real.rpow_natCast L 3)
  have hAE : (fun y => B * U (L⁻¹ • y)) =ᵐ[volume] fun y => A * V y := by
    filter_upwards [(volume : Measure Space3).ae_ne 0, (volume : Measure Space3).ae_ne k]
      with y hy hky
    have hLeg (j : Fin 3) : planeTriple (y, k-y) j ≠ 0 := by
      fin_cases j
      · exact hy
      · exact sub_ne_zero.mpr (Ne.symm hky)
      · change -y - (k-y) ≠ 0
        rw [show -y - (k-y) = -k by abel]
        exact neg_ne_zero.mpr hk
    have hK := datedTensor_kernel_scale c cut D a b d α β hL (y, k-y) hLeg
    rw [Prod.smul_mk] at hK
    dsimp only [U, V, J]
    rw [← smul_sub]
    simp only [dilate, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
    calc
      _ = (↑(L ^ (3 / 2 : ℝ)) : ℂ) * ↑(L ^ (3 / 2 : ℝ)) *
          ((B * fastTensorKernel c cut D a b d α β 1 (L⁻¹ • y, L⁻¹ • (k-y))) *
            f y (tt a.1 a.2) * g (k-y) (tt b.1 b.2)) := by ring
      _ = _ := by rw [hCoef, hK]
  refine ⟨?_, ?_⟩
  · have hInt := integral_congr_ae hAE
    rw [integral_const_mul, integral_const_mul,
      Measure.integral_comp_inv_smul_of_nonneg volume U hL.le,
      finrank_euclideanSpace_fin, Complex.real_smul] at hInt
    apply mul_left_cancel₀ hA
    calc
      A * (B * ∫ y, U y) = B * (A * ∫ y, U y) := mul_left_comm _ _ _
      _ = A * ∫ y, V y := hInt
  · calc
      Integrable U ↔ Integrable (fun y => U (L⁻¹ • y)) :=
        (integrable_comp_smul_iff volume U (inv_ne_zero hL.ne')).symm
      _ ↔ Integrable (fun y => B * U (L⁻¹ • y)) :=
        (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hB) _).symm
      _ ↔ Integrable (fun y => A * V y) := integrable_congr hAE
      _ ↔ Integrable V := integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hA) V

end QG.Scalar.Scattering
