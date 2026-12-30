import QG.Scalar.Fields.Newton.Readings.HighSecond
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountEntrance

/-! A quadratic coefficient determines the scalar in its Weyl commutator. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

set_option quotPrecheck false in
local notation "CoreJ(" c ")" => movingEnergyCore (completedSectors.jointEnergy (Constants.hbar c) 1)
local notation "EndJ(" c ")" => Module.End ℂ CoreJ(c)

/-- Displacing the same quadratic coefficient twice identifies the Weyl scalar
for any two Hessian labels in a weighted direction. -/
theorem high_hessian_scalar {c : Constants} {v g h : Amp} {Q : EndJ(c)}
    (hv : Amplitude v) (hw : ∀ m, Amplitude (weightAmp (labelWeight m) v))
    (hg : BroadHessian c v g Q) (hh : BroadHessian c v h Q) :
    (pairAmp v g).im = (pairAmp v h).im := by
  obtain ⟨D, hD⟩ := broad_joint_drift c hv hw
  have hInjective : Function.Injective D := by
    intro z w he
    apply Subtype.ext
    apply (completedSectors.displacement v).toLinearEquiv.injective
    exact (hD z).symm.trans ((congrArg Subtype.val he).trans (hD w))
  have hCancel {A B : EndJ(c)} (he : D * A = D * B) : A = B :=
    LinearMap.ext fun w => hInjective (DFunLike.congr_fun he w)
  obtain ⟨R, hR, hQ⟩ := hg
  obtain ⟨S, hS, hQ'⟩ := hh
  have hSame : R + ((pairAmp v g).im : ℂ) • 1 = S + ((pairAmp v h).im : ℂ) • 1 := by
    apply add_left_cancel (a := Q)
    simpa only [add_assoc] using hCancel ((hQ D hD).symm.trans (hQ' D hD))
  have hDrift {f : Amp} {A : EndJ(c)} (hA : BroadLine c f A) :
      (A + ((pairAmp v f).im : ℂ) • 1) * D =
        D * ((A + ((pairAmp v f).im : ℂ) • 1) + ((2 * (pairAmp v f).im : ℝ) : ℂ) • 1) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hA.drift hv hD]
    abel
  have hScalars := hCancel ((hDrift hR).symm.trans
    ((congrArg (fun A : EndJ(c) => A * D) hSame).trans (hDrift hS)))
  rw [hSame] at hScalars
  have hScalar := add_left_cancel hScalars
  let vac : CoreJ(c) := ⟨completedSectors.vac,
    (Submodule.mem_iInf _).mpr fun m => (relativeEntry_vacuum_joint_graph completedSectors c.hbar m).1⟩
  have hVacNonzero : vac ≠ 0 := by
    intro he
    have hZero : completedSectors.vac = 0 := congrArg Subtype.val he
    simpa only [hZero, norm_zero, zero_ne_one] using completedSectors.vac_norm
  have hEval := DFunLike.congr_fun hScalar vac
  simp only [LinearMap.smul_apply, Module.End.one_apply] at hEval
  have hReal := Complex.ofReal_injective (smul_left_injective ℂ hVacNonzero hEval)
  linarith only [hReal]

/-- The second derivative from the physical scalar agrees with the Weyl
scalar of any prescribed Hessian label. -/
theorem HighSecond.value {c : Constants} {x v g : Amp} {a : Amp → ℝ} {Q : EndJ(c)}
    (h : HighSecond c x a Q) (hv : Amplitude v)
    (hw : ∀ m, Amplitude (weightAmp (labelWeight m) v)) (hg : BroadHessian c v g Q) :
    HasDerivAt (deriv (fun r : ℝ => a (x + r • v))) (2 * (pairAmp v g).im) 0 := by
  obtain ⟨_, g', hg', hDeriv⟩ := h v hv hw
  simpa only [high_hessian_scalar hv hw hg' hg] using hDeriv

end QG.Scalar.Fields
