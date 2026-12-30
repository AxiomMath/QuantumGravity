import QG.Scalar.Dynamics.Einstein.MarkedWords.FreeComparison
import QG.Scalar.Dynamics.Einstein.MarkedWords.NearRows
import QG.Scalar.Dynamics.Einstein.MarkedWords.BlockPrice
import QG.Scalar.Dynamics.Einstein.MarkedWords.UniformOrder

/-! The actual radial clock and both faces of the low placement. -/

noncomputable section
open Filter Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Witness QG.Canonical QG.Canonical.BodyPlacement QG.Approximation
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

open private lowerClock_freeUnitary from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants} {R : ShiftRows c}

theorem CappedMotion.refl (c : Constants) :
    CappedMotion c (fun _ => LinearIsometryEquiv.refl ℂ _) := by
  intro K _
  refine ⟨K,le_rfl,?_⟩
  intro N _
  filter_upwards [eventually_ge_atTop (0:ℝ)] with d hd _ v h₁ h₂
  refine ⟨v,h₁,h₂,le_rfl,?_⟩
  change ‖v-v‖ ≤ _
  rw [sub_self,norm_zero]
  positivity

namespace ShiftRows

theorem PricedBlock.refl (R : ShiftRows c) :
    R.PricedBlock (fun _ => LinearIsometryEquiv.refl ℂ _) :=
  ⟨fun _ => LinearIsometryEquiv.refl ℂ _,_,ShellFamily.refl c,CappedMotion.refl c,
    fun _ _ => ⟨.refl _ _,.refl _ _⟩⟩

theorem Enclosed.priced_placement (hr : R.Enclosed)
    {P : Unitary completedHilbert completedHilbert}
    (hFix : ∀ v, Supported (base c) v (fun n k σ => ¬ R.low n k σ) → P v = v) :
    R.PricedBlock (fun _ => P) := by
  refine ⟨fun _ => LinearIsometryEquiv.refl ℂ _,_,ShellFamily.refl c,CappedMotion.refl c,
    fun X hX => ⟨?_,.refl _ _⟩⟩
  simpa only [LinearIsometryEquiv.trans_refl] using hr.near_placement hX hFix

private theorem priced_of_comparison (hr : R.Enclosed)
    {U V : ℝ → Unitary completedHilbert completedHilbert}
    (h : ShellComparison c U V) (hV : UniformShell c V)
    (hc : CappedMotion c (fun a => V a.L)) : R.PricedBlock U := by
  refine ⟨fun a => V a.L, fun a => V a.L, shell_family_of_motion (W := V) hV, hc, ?_⟩
  intro X hX
  exact ⟨hr.near (X := X) (U := U) (V := V) hX h,.refl _ _⟩

theorem Enclosed.priced_wait (hr : R.Enclosed) (F : FactorFamily (elementaryBoundary c))
    {axes : WeightedAxes} {m : ℕ → ℕ} (p : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert)
    {pack : Packets (finalCut F p o)} {collision : CollisionData}
    (D : RadialProduct.Data pack collision (registeredFactors F p o)) (T : ℝ) :
    R.PricedBlock (fun L => pulseRadialWait (registeredFactors F p o) (L*T)) :=
  priced_of_comparison hr (V := fun L => lowerClock_freeUnitary (base c) (L*T))
    (radial_free_comparison F p o D T) (free_uniform_shell c (fun L => L*T))
    (free_capped_motion c (fun L => L*T))

end ShiftRows
end QG.Scalar.Dynamics.Radiation
