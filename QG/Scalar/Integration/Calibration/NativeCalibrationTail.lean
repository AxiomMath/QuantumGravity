import QG.Scalar.Integration.Calibration.CalibrationCountGraph
import QG.Scalar.Integration.Calibration.NativeCarrierOccupation
import QG.Scalar.Integration.Calibration.RegisteredCalibrationEnergy
import QG.Scalar.Integration.Calibration.NormalWeylState

/-! Uniform ordinary occupation tails of the selected receiver controls. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness QG.Approximation
open Canonical.BH.Calibration QG.Scalar.Geometry.PriorGaussian

set_option autoImplicit false

/-- A dilated ordinary characteristic identifies every bounded reading of
an unloaded normal state with the corresponding installed carrier density. -/
theorem sameState_carrier_of_dilatedCharacteristic {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {p : Prior} {n : ℕ} {T : Tangent} (D : Difference p n T) (σ : State x.H)
    (κ : Density (fockCarrier x.F (carrier D)))
    (hκ : ∀ f, Amplitude f → ampLp f ∈ carrier D →
      κ.read (carrierWeyl x.F (carrier D) f) = Complex.exp (-(gaussian p n T f / 2 : ℝ) : ℂ))
    {L : ℝ} (hL : 0 < L)
    (hσ : ∀ f, Amplitude f → σ.read (unitaryOp (x.F.D (dilate L f))) =
      Complex.exp (-(gaussian p n T f / 2 : ℝ) : ℂ)) :
    SameState σ (installCarrierDensity x.F (carrier D) κ L) := by
  apply sameState_of_weyl S
  intro b hb
  let f := dilate L⁻¹ b
  have hf : Amplitude f := dilate_valid (inv_pos.mpr hL) hb
  have hFb : x.F.D = S.displacement := by rw [hF]; rfl
  have hID : dilate L f = b := dilate_inverse hL b
  have hLaw := (hσ f hf).trans (install_finite_prior_gaussian D κ hκ hL hf).symm
  rwa [hID, hFb] at hLaw

/-- The chosen recentering of each fixed control has one tail budget on
both compact date sets, for all positive radii and count cutoffs. -/
theorem nativePair_unloadedNumberTail
    {c : Constants} {x : Realized c} (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {J : ℝ} (A : Canonical.BH.Pair J) (p : Prior) (w : Field x) (n j : ℕ)
    (U : ∀ (i : Bool) (a : ℝ), Control p w (A.ref i).evolution a n)
    (shift : Bool → ℝ → ℝ → Amp)
    (hChar : ∀ i a R, 0 < R → ∀ f, Amplitude f →
      (calibrationUnloaded (U i a) R (shift i a R)).read (unitaryOp (x.F.D (dilate (length c R) f))) =
        Complex.exp (-(gaussian p n ((A.ref i).evolution.tangent a p.date) f / 2 : ℝ) : ℂ))
    (K : Bool → Set ℝ) (hK : ∀ i, IsCompact (K i)) :
    ∃ C ≥ (0 : ℝ), ∀ i a, a ∈ K i → ∀ R > (0 : ℝ), ∀ N > (0 : ℝ),
      (stateLaw (calibrationUnloaded (U i a) R (shift i a R)) x.F.number).real (Ici N) ≤ C / N ^ j := by
  obtain ⟨C, hC, hBudget⟩ := nativePair_occupation_pow_uniform A p K hK n j
  refine ⟨C, hC, fun i a ha R hR N hN => ?_⟩
  let D := (U i a).diff
  obtain ⟨κ, hκ⟩ := exists_finiteCarrierGaussian x.F D
  have hL : 0 < length c R := mul_pos hR (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))
  have hSame := sameState_carrier_of_dilatedCharacteristic S hF D
    (calibrationUnloaded (U i a) R (shift i a R)) κ hκ hL (hChar i a R hR)
  rw [sameLaw x.F.number hSame]
  exact installedCarrier_numberTail_real x.F (carrier D) κ hL hN hC j
    (hBudget x.F i a ha D κ hκ)

end QG.Scalar.Integration
