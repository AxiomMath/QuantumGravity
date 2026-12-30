import QG.Scalar.Scattering.Radial.RadialClipGraph
import QG.Scalar.Scattering.Shifts.HardShiftPowers

/-! A clipped count estimate and lower-band displacement give the global
energy and joint number-energy graphs. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel Recognition QG.Spectral Canonical
open private fockEnergy_nonnegative from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits

/-- A uniform clipped count bound gives the full number graph, while a lower
interval supports the energy displacement at every order. -/
theorem lower_graphs_of_clip {c : Constants} {x : Realized c} {B : ℝ} (hB : 0 ≤ B)
    (U : Unitary x.H x.H) (hU : ∀ v, LowerClock.low x B (U v - v) = U v - v)
    (h : ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ L v,
      ‖radialClip (radialNumber x) 0 L r (U v)‖ ≤ C * ‖radialClip (radialNumber x) 0 L r v‖) :
    GraphControl x.F.energy U ∧ DS.jointPowers x.F U := by
  have hE (p : ℝ) (hp : 0 ≤ p) : ∃ C : ℝ, 0 < C ∧ ∀ {v w : x.H.E},
      Graph (x.F.energy.power p) v w → x.F.energy.graphBound p (U v) (C * ‖w‖) := by
    obtain ⟨D, hD, hdisp⟩ := lowerClock_displacement_energyBound hB U hU p
    refine ⟨1+D, by positivity, fun {v w} hw => ?_⟩
    obtain ⟨a, ha, hnorm⟩ := hdisp v
    have hadd := (x.F.energy.power p).graph.add_mem (graphMem.mp ha) (graphMem.mp hw)
    refine ⟨a+w, graphMem.mpr (by simpa only [Prod.mk_add_mk, sub_add_cancel] using hadd), ?_⟩
    have hv := powerExpansive (fockEnergy_nonnegative x.F) hp hw
    calc
      _ ≤ ‖a‖ + ‖w‖ := norm_add_le _ _
      _ ≤ D * ‖w‖ + ‖w‖ := add_le_add_left (hnorm.trans (mul_le_mul_of_nonneg_left hv hD)) _
      _ = _ := by ring
  constructor
  · intro p hp
    obtain ⟨E, hEpos, henergy⟩ := hE p hp
    exact ⟨p, E, hp, hEpos, fun v => henergy ⟨v.property, rfl⟩⟩
  · intro p hp
    let r := ⌈p⌉₊
    have hr : p ≤ (r : ℝ) := Nat.le_ceil p
    obtain ⟨C, hC, hclip⟩ := h r
    obtain ⟨E, hEpos, henergy⟩ := hE p hp
    refine ⟨(r : ℝ), C+E, Nat.cast_nonneg _, add_pos_of_nonneg_of_pos hC hEpos, ?_⟩
    intro v n e hn he
    obtain ⟨n', hn', hnn'⟩ := radialClip_graphBound (r := r) (v := U v) (C := C * ‖n‖)
      fun L => (hclip L v).trans (mul_le_mul_of_nonneg_left (radialClip_norm_le_of_graph hn L) hC)
    obtain ⟨a, ha, han'⟩ := powerMono (radialNumber_nonnegative x) hr hn'
    obtain ⟨e', he', hee'⟩ := powerMono (fockEnergy_nonnegative x.F) hr he
    obtain ⟨b, hb, hbe'⟩ := henergy he'
    have hbe := hbe'.trans (mul_le_mul_of_nonneg_left hee' hEpos.le)
    refine ⟨a, b, ha, hb, (add_le_add (han'.trans hnn') hbe).trans ?_⟩
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hC)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hEpos.le)

end QG.Scalar.Scattering
