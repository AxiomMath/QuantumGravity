import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalGroup
import QG.Scalar.Fields.Transfers.MovingEnergyDilation
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledOrbit
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListBroad
import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseWickContact

/-! Transport of the ordered local flow from the scaled to the free energy graph. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- The local colour flow in physical time, carried back by the scale map. -/
def broadLocalFlow {c : Constants} (F : QG.Scalar.Laboratory.NewtonLocalGroup c) (l t : ℝ) :
    Unitary completedHilbert completedHilbert :=
  let S := completedSectors.scaling l
  (S.trans (F.flow ((-1/c.hbar)*t))).trans S.symm

theorem broad_local_scale {c : Constants} (F : QG.Scalar.Laboratory.NewtonLocalGroup c)
    {m : ℕ} {K : ℝ}
    (h : ∀ {l : ℝ}, 0 < l →
      RareReturnOrderedPowerFlow (completedSectors.fock (l*c.hbar)).energy
        (fun t => F.flow ((-1/c.hbar)*t)) m K)
    (l : ℝ) (hl : 0 < l) :
    RareReturnOrderedPowerFlow (completedSectors.fock c.hbar).energy (broadLocalFlow F l) m K := by
  let S := completedSectors.scaling l
  let E := (completedSectors.fock c.hbar).energy
  let E' := (completedSectors.fock (l*c.hbar)).energy
  have hMeas : Measurable (fun e : ℝ => l * e) := measurable_const.mul measurable_id
  let B := (marginal E hMeas).spectral
  have hLaw (u : completedHilbert.E) : E.law (S.symm u) = B.law u :=
    moving_free_energy_dilation_law c completedSectors hl u
  have hPower (u w : completedHilbert.E) :
      Graph (E.power m) (S.symm u) (S.symm w) ↔ Graph (E'.power m) u w :=
    (transferGraph hLaw (powerMeas m) u w).symm.trans
      ((marginalGraph E hMeas (powerMeas m) u w).trans
        (pulse_scaled_energy_graph completedSectors c l m u w).symm)
  intro t ht u w hu
  have hwScaled : Graph (E'.power m) (S u) (S w) :=
    (hPower _ _).mp (by simpa only [LinearIsometryEquiv.symm_apply_apply] using hu)
  obtain ⟨z, hz, hNorm⟩ := h hl t ht hwScaled
  refine ⟨S.symm z, (hPower _ _).mpr hz, ?_⟩
  simpa only [LinearIsometryEquiv.norm_map] using hNorm

theorem broad_local_transport {c : Constants} (F : QG.Scalar.Laboratory.NewtonLocalGroup c)
    (h : ∀ m : ℕ, ∃ K ≥ (1 : ℝ), ∀ {l : ℝ}, 0 < l →
      RareReturnOrderedPowerFlow (completedSectors.fock (l*c.hbar)).energy
        (fun t => F.flow ((-1/c.hbar)*t)) m K)
    {L t : ℕ → ℝ} (hL : Tendsto L atTop atTop) (ht : ∀ᶠ n in atTop, t n ∈ Icc (-1 : ℝ) 1) :
    BroadTransport (base c) L (fun n => broadLocalFlow F (L n) (t n)) := by
  intro m _ ξ hξ
  obtain ⟨K, _, hK⟩ := h m
  refine ⟨m, le_rfl, ?_⟩
  have hGrow := ((tendsto_rpow_atTop hξ).comp hL).eventually_ge_atTop K
  filter_upwards [hL.eventually_ge_atTop 1, ht, hGrow] with n hn hnTime hnGrow
  intro R _ _ v D _ hGraph
  have hnPos : 0 < L n := zero_lt_one.trans_le hn
  obtain ⟨w, hw, hNorm⟩ := hGraph
  obtain ⟨z, hz, hzNorm⟩ := broad_local_scale F hK (L n) hnPos (t n) hnTime hw
  refine ⟨z, hz, hzNorm.trans ?_⟩
  calc
    _ ≤ (L n)^ξ * (D * R^m) :=
      mul_le_mul hnGrow hNorm (norm_nonneg _) (Real.rpow_nonneg hnPos.le _)
    _ = _ := (mul_assoc _ _ _).symm

end QG.Scalar.Dynamics.Radiation
