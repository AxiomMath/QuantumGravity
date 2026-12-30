import QG.Scalar.Dynamics.Radiation.Shifts.ShiftChange
import QG.Scalar.Dynamics.Radiation.Shifts.ShiftEnclosed
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPatchLift
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPatchSpecies
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftWindows
import QG.Scalar.Dynamics.Radiation.Shifts.ClosingListShiftOrdinary
import QG.Scalar.Dynamics.Radiation.Shifts.ClosingListShiftPlaced
import QG.Scalar.Integration.Placement.RelativeOrders

/-! The ordinary price before binding and the two multiplier faces at
binding give the letters of the shifted word, in the placed coordinates. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Canonical QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

open QG.Witness QG.Approximation
open private powerOrder_trans from QG.Scalar.Integration.Placement.RelativeOrders

variable {c : Constants} {R : ShiftRows c}

/-- The Volume I ordinary impulse estimate on the principal field J_*.
Only one impulse at a time and positive integer orders are needed here. -/
def PrincipalImpulses (c : Constants) (J : Unitary completedHilbert completedHilbert)
    (A : Shear c) (B : WhiteBasis) : Prop :=
  ∀ z : Label, Annular (amplitude c.hbar z) →
    OrdinaryBeforeBinding c completedSectors (fun L t =>
      (J.symm.trans (A.W completedSectors B (dilate L ((L*t) • amplitude c.hbar z)))).trans J)

theorem ShiftShellMotion.impulse (A : Shear c) (B : WhiteBasis) {g : Amp} (hg : Annular g) :
    ShiftShellMotion c (fun L t => A.W completedSectors B (dilate L ((L*t) • g))) := by
  obtain ⟨H,_,hI⟩ := sharp_shift_shell_physical_impulse A hg 0
  obtain ⟨E,hE⟩ := sharp_patch_impulse A hg
  have hStep : ShiftNormalStep c H
      (fun L t => A.W completedSectors B (dilate L ((L*t) • g))) :=
    ShiftNormalStep.impulse hI B true
  exact ⟨H,hStep,ShiftNormalStep.marked (E := E) hStep (fun {L t} hL _ => (hE B hL t).1)⟩

/-- Putting the impulse back between both faces of the original placement.
The ordinary graph uses the imported estimate at J_* only. -/
theorem ShiftRows.Enclosed.impulse (hR : R.Enclosed)
    (P Z U : Unitary completedHilbert completedHilbert) (A : Shear c) (B : WhiteBasis)
    (hFix : ∀ v, Supported (base c) v (fun n k σ => ¬ R.low n k σ) → P v = v)
    (hZ : ∀ p : ℝ, 0 < p → PowerOrderOn (base c).F.energy Z univ p p ∧
      PowerOrderOn (base c).F.energy Z.symm univ p p)
    (hU : ∀ p : ℝ, 0 < p → PowerOrderOn (base c).F.energy U univ p p ∧
      PowerOrderOn (base c).F.energy U.symm univ p p)
    (hI : PrincipalImpulses c ((P.trans Z).trans U) A B)
    (z : Label) (hz : Annular (amplitude c.hbar z)) :
    R.Letter (fun L t =>
      (P.symm.trans (A.W completedSectors B (dilate L ((L*t) • amplitude c.hbar z)))).trans P) := by
  let J := Z.trans U
  let X (L t : ℝ) := A.W completedSectors B (dilate L ((L*t) • amplitude c.hbar z))
  let V (L t : ℝ) := (P.symm.trans (X L t)).trans P
  have hJ (k : ℕ) (hk : 0 < k) :
      PowerOrderOn (base c).F.energy J univ k k ∧
        PowerOrderOn (base c).F.energy J.symm univ k k := by
    have hp : (0 : ℝ) < k := by exact_mod_cast hk
    exact ⟨powerOrder_trans (hZ k hp).1 (hU k hp).1,
      powerOrder_trans (hU k hp).2 (hZ k hp).2⟩
  have hOrd : ShiftNormalPower (base c) V := by
    apply ShiftNormalPower.strip completedSectors rfl J hJ
    have hEq : (fun L t => (J.symm.trans (V L t)).trans J) =
        (fun L t => (((P.trans Z).trans U).symm.trans (X L t)).trans ((P.trans Z).trans U)) := by
      funext L t
      exact LinearIsometryEquiv.ext fun _ => rfl
    exact (congrArg (OrdinaryBeforeBinding c completedSectors) hEq).mpr (hI z hz)
  have hLeft : R.OnShell (fun _ _ => P.symm) :=
    OnShell.placement hR (fun v hv => P.symm_apply_eq.mpr (hFix v hv).symm)
  have hRight := OnShell.placement hR hFix
  have hX : R.OnShell X := (ShiftShellMotion.impulse A B hz).onShell
  exact Letter.block (R := R) (U := V) ⟨hOrd.cost,(hLeft.trans hX).trans hRight⟩

theorem ShiftRows.Enclosed.signed (hR : R.Enclosed)
    {X : Unitary completedHilbert completedHilbert} (hX : R.Enclosures X) :
    R.Letter (fun _ _ => X) ∧ R.Letter (fun _ _ => X.symm) :=
  ⟨hX.windows.1.faces.letter hR.blocks,hX.windows.2.faces.letter hR.blocks⟩

theorem ShiftRows.regular (R : ShiftRows c) {Z : Unitary completedHilbert completedHilbert}
    (hZ : ∀ p : ℝ, 0 < p → PowerOrderOn (base c).F.energy Z univ p p)
    (hShell : ShiftShellMotion c (fun _ _ => Z)) : R.Letter (fun _ _ => Z) := by
  have h : ShiftNormalPower (base c) (fun _ _ => Z) :=
    ShiftNormalPower.of_power (fun k hk => hZ k (by exact_mod_cast hk))
  exact Letter.block ⟨h.cost,hShell.onShell⟩

theorem ShiftRows.wait (R : ShiftRows c) (F : FactorFamily (elementaryBoundary c))
    {axes : WeightedAxes} {m : ℕ → ℕ} (p : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert)
    {pack : Packets (finalCut F p o)} {collision : CollisionData}
    (D : RadialProduct.Data pack collision (registeredFactors F p o))
    (hOrd : ∀ j : ℝ, 0 < j → PowerOrderOn (base c).F.energy F.radial.map univ j j ∧
      PowerOrderOn (base c).F.energy F.radial.map.symm univ j j) (T : ℝ) :
    R.Letter (fun L _ => pulseRadialWait (registeredFactors F p o) (L*T)) := by
  have h := ShiftNormalPower.wait (registeredFactors F p o)
    (fun k hk => (hOrd k (by exact_mod_cast hk)).1)
    (fun k hk => (hOrd k (by exact_mod_cast hk)).2) T
  have hShell : ShiftShellMotion c (fun L _ => pulseRadialWait (registeredFactors F p o) (L*T)) :=
    ⟨0,ShiftNormalStep.wait F p o D T,shiftMarked_wait F p o D T⟩
  exact Letter.block ⟨h.cost,hShell.onShell⟩

end QG.Scalar.Dynamics.Radiation
