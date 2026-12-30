import QG.Scalar.Fields.Newton.Cubic.NewtonInitialFrame
import QG.Scalar.Fields.Newton.Cubic.NewtonPreparedEnergy
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFixedScaleGraphs

/-! The Newton entry before the particle map and its radial energy graph. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

/-- The incident dilation and cut Weyl followed by the regular map. -/
def newtonParticleEntry (F : Factors x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (L : ℝ) (z : Label) : Unitary x.H x.H :=
  ((S.scaling L).trans (A.W S B (L • dilate L (amplitude c.hbar z)))).trans F.regular

/-- The exact displaced frame, before applying the particle map. -/
theorem newton_particle_entry_frame (F : Factors x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (z : Label) {L : ℝ} (hL : 0 < L) :
    let f := amplitude c.hbar z
    let D := responseLargeKickCenterLabel A hL f
    let Q := (responseLargeKickQuadratic A hL f).action S B (-1 / c.hbar)
    let T := (S.scaling L).trans F.regular
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ v : x.H.E,
      newtonParticleEntry F A S B L z v = ζ • T (S.displacement (L • D) (Q v)) := by
  intro f D Q T
  obtain ⟨ζ, hζ, hFrame⟩ := newton_initial_frame F A S B z hL
  refine ⟨ζ, hζ, fun v => F.particle.injective ?_⟩
  rw [map_smul]
  exact hFrame v

/-- The radial and particle maps give the free and physical energy graphs
of the same incident vector and graph value. -/
theorem newton_physical_particle_graph {F : Factors x} (hF : Assigned x F) (u y : x.H.E) :
    Graph x.F.energy.operator (F.radial u) (F.radial y) ↔
      Graph x.D.energy.operator (F.particle u) (F.particle y) := by
  have hTransport : Graph x.D.energy.operator (F.particle u) (F.particle y) ↔
      Graph x.F.energy.operator (x.energyMap (F.particle u)) (x.energyMap (F.particle y)) :=
    transportGraph (sharpReturn_energy_transport x) freqMeas (F.particle u) (F.particle y)
  simpa only [hF.1, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply] using
    hTransport.symm

/-- The radial energy graph gives a prepared graph with exactly the radial
centered residual norm on the incident carrier. -/
theorem newton_prepared_of_radial {F : Factors x} (hF : Assigned x F)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    {L : ℝ} (hL : 0 < L) (z : Label) (v y : x.H.E) (d : ℝ) :
    let u := newtonParticleEntry F A S B L z v
    let Q := newtonPrepared F A S B L z
    Graph x.F.energy.operator (F.radial u) y →
      ∃ r, Graph x.F.energy.operator (Q v) (L • Q r + (L ^ 2 * d) • Q v) ∧
        ‖r‖ = ‖y - (L * d) • F.radial u‖ := by
  intro u Q hy
  let P := newtonUnplaced F A S B L z
  have hFree : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have hMap : x.energyMap (P v) = F.radial u := by
    change x.energyMap (F.particle u) = F.radial u
    rw [hF.1, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  let w := x.energyMap.symm y
  have hW : x.energyMap w = y := x.energyMap.apply_symm_apply y
  have hTransport : Graph x.D.energy.operator (P v) w ↔
      Graph x.F.energy.operator (x.energyMap (P v)) (x.energyMap w) :=
    transportGraph (sharpReturn_energy_transport x) freqMeas (P v) w
  have hPhysical : Graph x.D.energy.operator (P v) w :=
    hTransport.mpr (by simpa only [hMap, hW] using hy)
  let r := P.symm (w - (L * d) • P v)
  have hR : P r + (L * d) • P v = w := by
    change P (P.symm (w - (L * d) • P v)) + (L * d) • P v = w
    rw [P.apply_symm_apply, sub_add_cancel]
  refine ⟨r, (newton_prepared_energy_graph hF A S B hFree hL z v r d).mp (hR.symm ▸ hPhysical), ?_⟩
  have hSmul : x.energyMap ((L * d) • P v) = (L * d) • x.energyMap (P v) :=
    (x.energyMap.toLinearEquiv.restrictScalars ℝ).map_smul (L * d) (P v)
  change ‖P.symm (w - (L * d) • P v)‖ = _
  rw [P.symm.norm_map, ← x.energyMap.norm_map (w - (L * d) • P v),
    map_sub, hSmul, hW, hMap]

end QG.Scalar.Fields
