import QG.Scalar.Dynamics.Einstein.Rotations.MiddlePolar
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileCeiling

/-! The annular norm and its occupation on the actual comoving label. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation
open private idealColourLocalRegion_measurable from
  QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourLocalContact
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private normAmp_dilate from QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} (w : SplittingWindows N c) (i : ℕ) {L : ℝ}

/-- The shell in comoving coordinates. -/
def openingAnnulus (L : ℝ) : Set Space3 :=
  (fun k : Space3 => L⁻¹ • k) ⁻¹' idealColourLocalRegion w i

theorem openingAnnulus_measurable (L : ℝ) : MeasurableSet (openingAnnulus w i L) :=
  (idealColourLocalRegion_measurable w i).preimage (by fun_prop)

theorem openingAnnulus_bounds (hL : 0 < L) {k : Space3} (hk : k ∈ openingAnnulus w i L) :
    let R := idealColourCutRadius w i
    let u := wickVertexDyadicStageLength (w.J i)
    L/(24*R*u) ≤ ‖k‖ ∧ ‖k‖ ≤ 6*L/R := by
  intro R u
  have h : ‖L⁻¹ • k‖ ∈ Icc (1/(24*R*u)) (6/R) := hk
  have he : L * ‖L⁻¹ • k‖ = ‖k‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
  constructor
  · rw [← he, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left h.1 hL.le
  · rw [← he, mul_comm (6:ℝ), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h.2 hL.le

theorem opening_local_center (hL : 0 < L) {f : Amp} (hf : Amplitude f) :
    let d := normAmp (idealColourLocalCenter w i (dilate L (L • f)))
    d = L * normAmp ((openingAnnulus w i L).indicator f) ∧ d ≤ L * normAmp f := by
  let A := idealColourLocalRegion w i
  let I := openingAnnulus w i L
  have hValid := amplitude_indicator hf (openingAnnulus_measurable w i L)
  have hMem (k : Space3) : L • k ∈ I ↔ k ∈ A := by
    change L⁻¹ • (L • k) ∈ A ↔ k ∈ A
    rw [smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
  have hEq : idealColourLocalCenter w i (dilate L (L • f)) = dilate L (L • I.indicator f) := by
    funext k j
    change A.indicator (dilate L (L • f)) k j = dilate L (L • I.indicator f) k j
    by_cases hk : k ∈ A
    · rw [indicator_of_mem hk]
      change _ * (L • f (L • k)) j = _ * (L • I.indicator f (L • k)) j
      rw [indicator_of_mem ((hMem k).mpr hk)]
    · rw [indicator_of_notMem hk]
      change (0 : ℂ) = _ * (L • I.indicator f (L • k)) j
      rw [indicator_of_notMem (fun h => hk ((hMem k).mp h))]
      simp
  dsimp only
  rw [hEq, normAmp_dilate hL, normAmp_real_smul _ hValid, abs_of_pos hL]
  refine ⟨rfl,mul_le_mul_of_nonneg_left (normAmp_le_of_component_le hValid hf ?_) hL.le⟩
  intro k j
  by_cases hk : k ∈ I
  · rw [indicator_of_mem hk]
  · rw [indicator_of_notMem hk,Pi.zero_apply,norm_zero]
    exact norm_nonneg _

/-- The local amplitude multiplied by the frequency scale L/R. -/
def openingLoad (L : ℝ) (f : Amp) : ℝ :=
  normAmp (idealColourLocalCenter w i (dilate L (L • f))) / idealColourCutRadius w i

theorem openingLoad_nonneg (L : ℝ) (f : Amp) : 0 ≤ openingLoad w i L f :=
  div_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans (idealColourCut_radius_one w i))

end QG.Scalar.Dynamics.Einstein
