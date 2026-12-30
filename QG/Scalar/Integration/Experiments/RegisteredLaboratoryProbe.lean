import QG.Scalar.Integration.Experiments.RegisteredLaboratoryReturns
import QG.Scalar.Dynamics.Einstein.RegisteredLetters
import QG.Scalar.Dynamics.Einstein.MarkedWords.BindingConfined

/-! The short Schwartz probe in the coordinates of the laboratory
exchange. Both faces preserve the same positive real power. -/

noncomputable section

open Set

namespace QG.Scalar.Integration.Marked

open ScalarModel ScalarModel.BH Witness Boson Fields
open QG.Scalar.Dynamics.Radiation QG.Scalar.Measurements.Laboratory
open Scattering.RadialRegistration (base)
open private zero_supported from QG.Scalar.Integration.Placement.RegisteredClockShell

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants} {P₁ P₂ : ℕ → JointPrice} (lab : ElementaryPlan c P₁ P₂)
    {mesh : Canonical.RadialDelay.UpperMesh} (bins : ∀ j, lab.start ≤ j → Bins mesh j)

/-- The response needs the probe at the inverse-square time only.
The same bound applies after the exchange for every label. -/
theorem laboratory_probes (z : Label) (q : ℝ) (hq : 0 < q) :
    let V := (lab.factor bins).map
    UniformOrder (base c).F.energy (fun L =>
      (V.symm.trans ((lateShear c).W completedSectors whiteBasis
        (responseProbe L (amplitude c.hbar z)))).trans V) q := by
  have orders := (lab.motion_swap bins).powers q hq.le
  have probe := uniform_order_probe (lateShear c) whiteBasis z hq
  exact ((UniformOrder.const orders.2).trans probe).trans (UniformOrder.const orders.1)

/-- At the occupied cut it suffices to bound the short probe at the
original placement. The exchange itself costs no extra regularity. -/
theorem stopped_probes (V₀ : FactorMap (elementaryBoundary c))
    (z : Label) (q : ℝ) (hq : 0 < q)
    (order : UniformOrder (base c).F.energy (fun L =>
      (V₀.map.symm.trans ((lateShear c).W completedSectors whiteBasis
        (responseProbe L (amplitude c.hbar z)))).trans V₀.map) q) :
    let V := (V₀.trans (lab.factor bins)).map
    UniformOrder (base c).F.energy (fun L =>
      (V.symm.trans ((lateShear c).W completedSectors whiteBasis
        (responseProbe L (amplitude c.hbar z)))).trans V) q := by
  have orders := (lab.motion_swap bins).powers q hq.le
  exact ((UniformOrder.const orders.2).trans order).trans (UniformOrder.const orders.1)

/-- Specialize the Volume I impulse estimate at the original
placement to the one short probe used by the insertions. -/
theorem original_probes (V₀ : FactorMap (elementaryBoundary c))
    (impulses : SchwartzImpulses c V₀.map) (z : Label) (q : ℝ) (hq : 0 < q) :
    UniformOrder (base c).F.energy (fun L =>
      (V₀.map.symm.trans ((lateShear c).W completedSectors whiteBasis
        (responseProbe L (amplitude c.hbar z)))).trans V₀.map) q := by
  let I := LinearIsometryEquiv.refl ℂ completedHilbert.E
  have price : PowerOrderOn (base c).F.energy I univ q q := by
    refine ⟨1, zero_le_one, ?_⟩
    intro v _ w hw
    exact ⟨w, hw, by rw [one_mul]⟩
  exact placed_probe_order (lateShear c) whiteBasis z V₀.map I I
    (impulses z) hq ⟨price, price⟩ ⟨price, price⟩

/-- A late identity contributes the zero difference in placed
coordinates, even when the placement acts on the clock. -/
theorem confined_identity (R : ShiftRows c) (V I : FactorMap (elementaryBoundary c))
    (hI : I.map = LinearIsometryEquiv.refl ℂ completedHilbert.E) :
    let Y : Unitary completedHilbert completedHilbert := (V.map.symm.trans I.map).trans V.map
    R.Confined (unitaryOp Y - 1) ∧ R.Confined (unitaryOp Y.symm - 1) := by
  let E := LinearIsometryEquiv.refl ℂ completedHilbert.E
  have zero : R.Confined (0 : Op completedHilbert) := by
    refine ⟨1, le_rfl, ?_⟩
    intro A _ v _
    rw [zero_apply]
    exact zero_supported _
  have cancel : (V.map.symm.trans I.map).trans V.map = E := by
    rw [hI]
    exact LinearIsometryEquiv.ext fun v => V.map.apply_symm_apply v
  have hOp : unitaryOp E = (1 : Op completedHilbert) := by ext1 v; rfl
  let confined (Y : Unitary completedHilbert completedHilbert) : Prop :=
    R.Confined (unitaryOp Y - 1) ∧ R.Confined (unitaryOp Y.symm - 1)
  have id : confined E := by
    unfold confined
    simpa only [show E.symm = E from rfl, hOp, sub_self] using And.intro zero zero
  exact (congrArg confined cancel).mpr id

end QG.Scalar.Integration.Marked
