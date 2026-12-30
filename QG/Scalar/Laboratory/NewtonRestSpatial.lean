import QG.Scalar.Fields.Newton.Cubic.NewtonSpatialOpening

/-! The spatial norm graph at a rest entrance on a controlled incident family. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Canonical Fields QG.Spectral

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {pack : Packets x}
    {collision : CollisionData} {F : Factors x}

set_option maxHeartbeats 900000 in
/-- At zero chart momentum, a unit first joint graph bound on the
incident family gives a spatial norm graph of size at most `L^(1/16)`
on the pulsed entry. -/
theorem newton_rest_spatial (R : Canonical.RadialProduct.Data pack collision F)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hFree : x.F = S.fock c.hbar)
    {z : Label} (hp : momentum3 z = 0) (v : ℝ → x.H.E)
    (hv : ∀ᶠ L : ℝ in atTop, (S.jointEnergy c.hbar 1).graphBound 1 (v L) 1) :
    ∀ᶠ L : ℝ in atTop, ∃ k,
      Graph (x.F.charge.mult fun p => (‖p.2‖ : ℂ))
        (R.pulse.apply (Fields.newtonParticleEntry F A S B L z (v L))) k ∧
      ‖k‖ ≤ L^(1/16 : ℝ) := by
  obtain ⟨C, _, hSpatial⟩ :=
    newton_spatial_opening R A S hFree {z} isCompact_singleton 1
  have hTop := tendsto_rpow_atTop (by norm_num : 0 < (1/32 : ℝ))
  filter_upwards [hv, eventually_ge_atTop (1 : ℝ), hTop.eventually_ge_atTop C,
    newton_initial_residual_graph A S B {z} isCompact_singleton 1 (1/32) (by norm_num)]
    with L hIncident hLarge hCL hResidual
  have hL : 0 < L := zero_lt_one.trans_le hLarge
  let U := newtonRegularFrame F A S hL (amplitude c.hbar z)
  let Q := (responseLargeKickQuadratic A hL (amplitude c.hbar z)).action S B (-1/c.hbar)
  obtain ⟨y, hy, hyN⟩ := hIncident
  obtain ⟨w, hw, hwN⟩ := hResidual hL z rfl (v L) y (by simpa only [Nat.cast_one] using hy)
  obtain ⟨s, hs, hsN⟩ := (QG.Scalar.Integration.JointOrders.marginals c.quantum (Nat.cast_nonneg 1) hw).2
  obtain ⟨k, hk, hkN⟩ := hSpatial hLarge hL z rfl (Q (v L)) s hs
  simp only [hp, smul_zero, sub_zero, pow_one] at hk
  obtain ⟨ζ, hζ, hFrame⟩ := newton_particle_entry_frame F A S B z hL
  have hPulse : R.pulse.apply (newtonParticleEntry F A S B L z (v L)) =
      ζ • R.pulse.apply (U (Q (v L))) := by
    rw [hFrame, map_smul]
    rfl
  refine ⟨ζ • k, ?_, ?_⟩
  · rw [hPulse]
    exact graphMem.mpr ((x.F.charge.mult fun p => (‖p.2‖ : ℂ)).graph.smul_mem ζ (graphMem.mp hk))
  · rw [norm_smul, hζ, one_mul]
    have hsPrice : ‖s‖ ≤ L^(1/32 : ℝ) :=
      hsN.trans (hwN.trans (mul_le_of_le_one_right (by positivity) hyN))
    calc
      ‖k‖ ≤ C * ‖s‖ := hkN
      _ ≤ L^(1/32 : ℝ) * L^(1/32 : ℝ) :=
        mul_le_mul hCL hsPrice (norm_nonneg _) (by positivity)
      _ = L^(1/16 : ℝ) := by rw [← Real.rpow_add hL]; norm_num

end QG.Scalar.Laboratory
