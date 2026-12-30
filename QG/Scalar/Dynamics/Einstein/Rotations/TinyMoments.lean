import QG.Scalar.Dynamics.Einstein.Rotations.TinyFree

/-! Shifted free-energy powers of the tiny particle column. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields
open QG.Geometry (freeEnergy)

set_option autoImplicit false

/-- A uniform graph bound for the particle-cancelled map carries the
vacuum-subtracted launch estimate to the particle column. -/
theorem tiny_particle_moments {c : Constants} {x : Realized c} (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (hF : x.F = S.fock c.hbar) (hJ : x.J x.o = x.o)
    (P : Unitary x.H x.H) (hP : P x.o = x.o) (m : ℕ) {n : ℕ} (z : Fin n → Label)
    (hU : ∃ k : ℕ, ∃ K ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {v y : x.H.E},
      Graph (x.F.energy.power k) v y →
      let R := x.F.scaling L
      x.F.energy.graphBound m (R.symm (P.symm (x.J (R v)))) (K * ‖y‖)) :
    ∃ q : ℕ, ∃ C ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ a ∈ Submodule.span ℝ (range z), freeEnergy a = 1 →
      ∀ b : ℝ, 0 < b → b ≤ L^(-3/4 : ℝ) →
      let v := (x.F.scaling L).symm (P.symm (launch w (b • a) L))
      x.F.energy.graphBound m (v - x.o) (C*(L*b)*(1+L*b)^q) := by
  obtain ⟨k, K, hK, hApply⟩ := hU
  obtain ⟨D, hD, hLaunch⟩ := tiny_launch_energy w A S B hx hF hJ k z
  have ho : x.o = S.vac := (show x.o = x.F.o from x.Q.vacuum).trans (by rw [hF]; rfl)
  have hPS : P.symm x.o = x.o := P.symm_apply_eq.mpr hP.symm
  refine ⟨4*k+2, K*D, mul_nonneg hK hD.le, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hLaunch] with L hL hAt
  intro a ha haEnergy b hb hbL v
  let R := x.F.scaling L
  let u := R.symm (x.J.symm (launch w (b • a) L))
  have hu : x.J (R u) = launch w (b • a) L := by
    simp only [u, LinearIsometryEquiv.apply_symm_apply]
  have hScale : R x.o = x.o := scaling_vacuum x (zero_lt_one.trans_le hL)
  have hScaleSymm : R.symm x.o = x.o := R.symm_apply_eq.mpr hScale.symm
  obtain ⟨y, hy, hyN⟩ := (hAt a ha haEnergy b hb hbL).2
  change Graph (x.F.energy.power k) (u - S.vac) y at hy
  rw [← ho] at hy
  obtain ⟨t, ht, htN⟩ := hApply hL hy
  change Graph (x.F.energy.power m) (R.symm (P.symm (x.J (R (u - x.o))))) t at ht
  rw [map_sub, map_sub, hu, hScale, hJ, map_sub, hPS, map_sub, hScaleSymm] at ht
  refine ⟨t, ht, htN.trans ?_⟩
  calc
    _ ≤ K * (D * (L*b) * (1+L*b)^(4*k+2)) := mul_le_mul_of_nonneg_left hyN hK
    _ = _ := by ring

end QG.Scalar.Dynamics.Einstein
