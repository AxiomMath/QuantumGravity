import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianCount
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFockDilation
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDilation

/-! Transport the frozen leg-count decision by the physical Fock dilation. -/

noncomputable section
open Filter MeasureTheory Set QG.Recognition
open scoped Classical

namespace QG.Scalar.Scattering

open ScalarModel Canonical.CellFrame
open QG.Scalar.Binding.PressureFillingDilation (momentumDilation dilation_wave)
open private shellLegCount from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianCount

private theorem shellLegCount_preimage_smul (U : Set Space3) (r : ℝ) {n : ℕ} (k : Shell n) :
    shellLegCount ((fun p : Space3 => r • p) ⁻¹' U) k = shellLegCount U (r • k) := by
  simp only [shellLegCount, mem_preimage, Pi.smul_apply]

variable {c : Constants} (x : Realized c) {U : Set Space3} (hU : MeasurableSet U) (I : Set ℕ)

include hU in
private theorem normalizedLegRegion_measurable (r : ℝ) :
    MeasurableSet ((fun p : Space3 => r⁻¹ • p) ⁻¹' U) := hU.preimage (by fun_prop)

include hU in
/-- Dilation acts on the counted region by the inverse momentum scale,
including for zero occupation and sharp boundaries. -/
theorem shellLegCountProjection_scaling_symm {r : ℝ} (hr : 0 < r) (v : x.H.E) :
    shellLegCountProjection x (normalizedLegRegion_measurable hU r) I ((x.F.scaling r).symm v) =
      (x.F.scaling r).symm (shellLegCountProjection x hU I v) := by
  apply wave_extensionality x.F
  intro n
  let S := momentumDilation x r
  let Q := shellLegCountProjection x hU I
  let Qr := shellLegCountProjection x (normalizedLegRegion_measurable hU r) I
  have hmeas := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n)) (inv_ne_zero hr.ne')
  have h := hmeas.ae (shellLegCountProjection_wave x hU I n v)
  change x.F.wave n (Qr (S v)) =ᵐ[volume] x.F.wave n (S (Q v))
  filter_upwards [h, shellLegCountProjection_wave x (normalizedLegRegion_measurable hU r) I n (S v),
    dilation_wave x hr n v, dilation_wave x hr n (Q v)] with k hk hq hs ht
  change x.F.wave n (Q v) (r⁻¹ • k) =
    (if shellLegCount U (r⁻¹ • k) ∈ I then x.F.wave n v (r⁻¹ • k) else 0) at hk
  rw [hq, shellLegCount_preimage_smul]
  dsimp only [S]
  by_cases hI : shellLegCount U (r⁻¹ • k) ∈ I
  · rw [ite_eq_left hI] at hk ⊢
    funext σ
    rw [hs σ, ht σ, hk]
  · rw [ite_eq_right hI] at hk ⊢
    funext σ
    rw [ht σ, hk, Pi.zero_apply, smul_zero]

/-- The transported operator reduces the original physical count class
whenever the normalized operator reduces its rescaled region. -/
theorem carry_commutes_shellLegCount {r : ℝ} (hr : 0 < r) {T : Op x.H}
    (hT : Commute T (shellLegCountProjection x (normalizedLegRegion_measurable hU r) I)) :
    Commute (carry (x.F.scaling r) T) (shellLegCountProjection x hU I) := by
  ext v : 1
  let S := x.F.scaling r
  let Q := shellLegCountProjection x hU I
  let Qr := shellLegCountProjection x (normalizedLegRegion_measurable hU r) I
  change carry S T (Q v) = Q (carry S T v)
  apply S.symm.injective
  have h (u : x.H.E) : Qr (S.symm u) = S.symm (Q u) :=
    shellLegCountProjection_scaling_symm x hU I hr u
  rw [← h, carryApply, carryApply, S.symm_apply_apply, S.symm_apply_apply, ← h]
  exact DFunLike.congr_fun hT.eq (S.symm v)

end QG.Scalar.Scattering
