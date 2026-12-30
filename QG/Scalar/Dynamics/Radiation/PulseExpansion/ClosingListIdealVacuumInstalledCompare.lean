import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealVacuumDefect
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealImpulse

/-! Signed Duhamel comparison pulled back to the terminal frame. -/

noncomputable section

open NormedSpace Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open private idealColour_cis_norm from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourPath
open private idealImpulse_cis_add from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealImpulse
open private idealVacuumDefect_affine_graph from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealVacuumDefect

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {H : Hilbert}

theorem idealVacuumInstalled_finite_compare (S : Sectors H) {h κ : ℝ} (hh : 0 < h) (hκ : κ ≠ 0)
    {A : Op H} (hA : IsSelfAdjoint A) {U : ℝ → Unitary H H}
    (hU : ∀ s v, U s v = exp ((((κ*s : ℝ) : ℂ) * Complex.I) • A) v)
    (hΩ : A S.vac = 0) (f : H.E) {b t : ℝ} (hb : |b| ≤ 1) (ht : |t| ≤ 1)
    (Z : IdealColourFinitePath κ t) (hZ : Z.action 0 = 0) {M Aerr : ℝ} (hErr : 0 ≤ Aerr)
    (hGraph : ∀ s ∈ uIcc 0 t, (S.fock h).energy.graphBound 1 (idealVacuumOrbit U κ f s) M)
    (hDefect : ∀ s ∈ uIcc 0 t, ∀ {z : H.E},
      (∃ B : Spectrum H, Stone B (fun r => S.displacement (r • Z.velocity s)) ∧
        Graph B.operator (S.vac + b • idealVacuumOrbit U κ f s) z) →
      ‖idealVacuumOrbit_defect S A κ (Z.centre s) (Z.scalar s) b f
        (S.vac + b • idealVacuumOrbit U κ f s) z‖ ≤ Aerr) :
    ‖(S.displacement (Z.centre t)).symm (cis (-Z.action t) • U t (S.displacement (Z.centre 0) S.vac))
      - S.vac - b • idealVacuumOrbit U κ f t‖ ≤ Aerr := by
  let D := S.displacement (Z.centre t)
  let v := U t (S.displacement (Z.centre 0) S.vac)
  let Y := idealVacuumOrbit U κ f t
  let R := cis (Z.action t) • D (S.vac + b • Y)
  have hCompare := idealVacuumOrbit_reference_bound S hh hκ hA hU hΩ f b Z
    (fun s hs => idealVacuumDefect_affine_graph S h 1 hb (hGraph s hs)) hDefect
  have hCompare' : ‖R - v‖ ≤ Aerr := by
    apply le_trans _ (mul_le_of_le_one_right hErr ht)
    simpa only [R, D, v, Y, hZ, show cis 0 = 1 by simp [cis], one_smul] using hCompare
  change ‖D.symm (cis (-Z.action t) • v) - S.vac - b • Y‖ ≤ Aerr
  have hBack : D.symm (cis (-Z.action t) • R) = S.vac + b • Y := by
    dsimp only [R]
    rw [smul_smul, ← idealImpulse_cis_add, neg_add_cancel, show cis 0 = 1 by simp [cis], one_smul,
      LinearIsometryEquiv.symm_apply_apply]
  rw [sub_sub, ← hBack, ← map_sub, D.symm.norm_map, ← smul_sub, norm_smul,
    idealColour_cis_norm, one_mul, norm_sub_rev]
  exact hCompare'

end QG.Scalar.Dynamics.Radiation
