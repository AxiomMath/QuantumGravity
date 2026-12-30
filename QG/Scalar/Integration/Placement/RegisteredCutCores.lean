import QG.Scalar.Integration.Emission.RegisteredSignedWait

/-! `sp:V:graphs`. On each installation use the very same displaced columns as a physical
power core and, after spectral identification, as a core of the maximal number plus energy
multiplier. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap

namespace QG.Scalar.Integration

open ScalarModel
open Witness Boson QG.Approximation

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {c : Constants} {m k : ℕ → ℕ} {axes : WeightedAxes}

private theorem installed_core {M : Identification completedHilbert}
    (h : MapLaws (elementaryBoundary c) M) (p : CutPlan h axes m)
    (o : OperatingData completedHilbert) (g : RegisteredCutOrders (h.registeredCut p o)) :
    let x := h.registeredCut p o
    PowerCore x.D.energy x.D.displaced ∧
      PowerCore (completedSectors.jointEnergy c.hbar 1) (x.energyMap ∘ x.D.displaced) := by
  refine ⟨prescribedPowerCore h, ?_⟩
  have joint : JointOrders (completedSectors.fock c.hbar) (M.field.trans M.spectral) := g.joint
  have he : M.spectral ∘ h.dynamics.displaced =
      (M.field.trans M.spectral) ∘ (fun z => (cut c).W z (fock c.hbar).o) := by
    funext z
    change M.spectral (M.field ((cut c).W z (M.field.symm (fock c.hbar).o))) = _
    have hVac : M.field.symm (fock c.hbar).o = (fock c.hbar).o :=
      M.field.symm_apply_eq.mpr h.field.1.symm
    rw [hVac]
    rfl
  change PowerCore _ (M.spectral ∘ h.dynamics.displaced)
  rw [he]
  obtain ⟨forward, backward⟩ := joint.sum c.quantum
  exact movePowerCore (jointPowerCore c zero_le_one) forward backward

theorem registeredPowerCores (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws axes m) (q : CutPlan F.stopLaws axes k)
    (o s : OperatingData completedHilbert)
    (hf : RegisteredCutOrders (finalCut F p o)) (hs : RegisteredCutOrders (stoppedCut F q s)) :
    let x := finalCut F p o
    let y := stoppedCut F q s
    (PowerCore x.D.energy x.D.displaced ∧
      PowerCore (completedSectors.jointEnergy c.hbar 1) (x.energyMap ∘ x.D.displaced)) ∧
    (PowerCore y.D.energy y.D.displaced ∧
      PowerCore (completedSectors.jointEnergy c.hbar 1) (y.energyMap ∘ y.D.displaced)) :=
  ⟨installed_core F.finalLaws p o hf, installed_core F.stopLaws q s hs⟩

end QG.Scalar.Integration
