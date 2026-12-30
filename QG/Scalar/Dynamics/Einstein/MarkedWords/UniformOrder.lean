import QG.Scalar.Integration.Placement.RelativeOrders
import QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGraphClock

/-! Same-order physical energy bounds uniform over the length parameter. -/

noncomputable section

open Set
open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Scalar.Fields QG.Scalar.Integration
open QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

open private lowerClock_freeUnitary from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds

set_option autoImplicit false

/-- One bound on the power graph holds for every length at least one. -/
def UniformOrder (E : Spectrum completedHilbert)
    (U : ℝ → Unitary completedHilbert completedHilbert) (p : ℝ) : Prop :=
  ∃ C ≥ (0 : ℝ), ∀ L ≥ (1 : ℝ), ∀ v w,
    Graph (E.power p) v w → E.graphBound p (U L v) (C*‖w‖)

theorem UniformOrder.const {E : Spectrum completedHilbert} {p : ℝ}
    {V : Unitary completedHilbert completedHilbert} (h : PowerOrderOn E V univ p p) :
    UniformOrder E (fun _ => V) p := by
  obtain ⟨C, hC, hV⟩ := h
  exact ⟨C, hC, fun _ _ v w hw => hV v (mem_univ v) w hw⟩

theorem UniformOrder.trans {E : Spectrum completedHilbert} {p : ℝ}
    {U V : ℝ → Unitary completedHilbert completedHilbert}
    (hu : UniformOrder E U p) (hv : UniformOrder E V p) :
    UniformOrder E (fun L => (U L).trans (V L)) p := by
  obtain ⟨C, hC, hU⟩ := hu
  obtain ⟨D, hD, hV⟩ := hv
  refine ⟨D*C, mul_nonneg hD hC, fun L hL v w hw => ?_⟩
  obtain ⟨a, ha, haN⟩ := hU L hL v w hw
  obtain ⟨b, hb, hbN⟩ := hV L hL (U L v) a ha
  exact ⟨b, hb, hbN.trans ((mul_le_mul_of_nonneg_left haN hD).trans_eq (mul_assoc _ _ _).symm)⟩

/-- The exact free phase has graph constant one between the two radial maps. -/
theorem uniform_order_wait {c : Constants} (f : Factors (base c)) {p : ℝ} (_hp : 0 < p)
    (h : PowerOrderOn (base c).F.energy f.radial univ p p ∧
      PowerOrderOn (base c).F.energy f.radial.symm univ p p) (T : ℝ) :
    UniformOrder (base c).F.energy (fun L => pulseRadialWait f (L*T)) p := by
  have hFree : UniformOrder (base c).F.energy
      (fun L => lowerClock_freeUnitary (base c) (L*T)) p := by
    refine ⟨1, zero_le_one, fun L _ v w hw => ?_⟩
    obtain ⟨hGraph, hNorm⟩ := response_free_energyGraph (x := base c) p (L*T) hw
    exact ⟨(base c).F.free (L*T) w, hGraph, hNorm.le.trans_eq (one_mul _).symm⟩
  exact ((UniformOrder.const h.1).trans hFree).trans (UniformOrder.const h.2)

end QG.Scalar.Dynamics.Radiation
