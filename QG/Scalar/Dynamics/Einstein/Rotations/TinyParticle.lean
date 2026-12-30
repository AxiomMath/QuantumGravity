import QG.Scalar.Dynamics.Einstein.Rotations.TinyFree

/-! Transport the first energy graph of the tiny launch to the particle
coordinates after subtracting the common vacuum. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields QG.Spectral
open QG.Geometry (freeEnergy)

set_option autoImplicit false

/-- A particle map fixing the vacuum uses its comparison bound only on
the vacuum-subtracted launch, retaining the full factor `L*b`. -/
theorem tiny_particle_first {c : Constants} {x : Realized c} (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (hF : x.F = S.fock c.hbar) (hJ : x.J x.o = x.o)
    (P : Unitary x.H x.H) (hP : P x.o = x.o) {n : ℕ} (z : Fin n → Label)
    (hU : ∃ k : ℕ, ∃ K ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {v y : x.H.E},
      Graph ((S.jointEnergy c.hbar 1).power k) v y →
      let R := x.F.scaling L
      x.F.energy.graphBound 1 (R.symm (P.symm (x.J (R v))) - v)
        (K * L^(-1/2 : ℝ) * ‖y‖)) :
    ∃ q : ℕ, ∃ C ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ a ∈ Submodule.span ℝ (range z), freeEnergy a = 1 →
      ∀ b : ℝ, 0 < b → b ≤ L^(-3/4 : ℝ) →
      let v := (x.F.scaling L).symm (P.symm (launch w (b • a) L))
      x.F.energy.graphBound 1 (v - S.displacement ((L*b) • amplitude c.hbar a) S.vac)
        (C * (L*b) * (1+L*b)^q * L^(-1/2 : ℝ)) := by
  obtain ⟨k, K, hK, hApply⟩ := hU
  obtain ⟨J, hJ₀, hJoint⟩ := tiny_launch_joint w A S B hx hF hJ k z
  obtain ⟨E, hE, hClose⟩ := tiny_launch_energy w A S B hx hF hJ 1 z
  let q := max (4*k+2) 6
  refine ⟨q, K*J+E, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hJoint, hClose] with L hL hJL hEL
  intro a ha haEnergy b hb hbL v
  let R := x.F.scaling L
  let V := R.symm (x.J.symm (launch w (b • a) L))
  let U := ((R.trans x.J).trans P.symm).trans R.symm
  let t := L*b
  let p := (1+t)^q
  let ρ := L^(-1/2 : ℝ)
  let f := S.displacement (t • amplitude c.hbar a) S.vac
  have hL₀ := zero_lt_one.trans_le hL
  have ht : 0 < t := mul_pos hL₀ hb
  have hBase : 1 ≤ 1+t := le_add_of_nonneg_right ht.le
  have ho : x.o = S.vac := (show x.o = x.F.o from x.Q.vacuum).trans (by rw [hF]; rfl)
  have hR : R x.o = x.o := scaling_vacuum x hL₀
  have hRInv : R.symm x.o = x.o := R.symm_apply_eq.mpr hR.symm
  have hPInv : P.symm x.o = x.o := P.symm_apply_eq.mpr hP.symm
  have hUVac : U S.vac = S.vac := by
    change R.symm (P.symm (x.J (R S.vac))) = S.vac
    rw [← ho, hR, hJ, hPInv, hRInv]
  have hUV : U V = v := by
    change R.symm (P.symm (x.J (R (R.symm (x.J.symm (launch w (b • a) L)))))) = v
    rw [R.apply_symm_apply, x.J.apply_symm_apply]
  have hSub : U (V - S.vac) - (V - S.vac) = v - V := by
    rw [map_sub, hUV, hUVac]
    abel
  obtain ⟨y, hy, hyn⟩ := (hJL a ha haEnergy b hb hbL).2
  have hMove := hApply hL hy
  change x.F.energy.graphBound 1 (U (V - S.vac) - (V - S.vac)) (K * ρ * ‖y‖) at hMove
  rw [hSub] at hMove
  have hLocal : x.F.energy.graphBound 1 (V - f) (E * t * (1+t)^6 * L^(-3/4 : ℝ)) := by
    simpa only [Nat.cast_one, show 4 * (1 : ℕ) + 2 = 6 by decide] using (hEL a ha haEnergy b hb hbL).1
  have hpJ : (1+t)^(4*k+2) ≤ p := pow_le_pow_right₀ hBase (le_max_left _ _)
  have hpE : (1+t)^6 ≤ p := pow_le_pow_right₀ hBase (le_max_right _ _)
  have hρ : L^(-3/4 : ℝ) ≤ ρ :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hyN : ‖y‖ ≤ J * t * p :=
    hyn.trans (mul_le_mul_of_nonneg_left hpJ (by positivity))
  change x.F.energy.graphBound 1 (v - f) ((K*J+E) * t * p * ρ)
  rw [show v - f = (v - V) + (V - f) by abel]
  obtain ⟨u, hu, huN⟩ := hMove
  obtain ⟨j, hj, hjN⟩ := hLocal
  have hGraph : Graph (x.F.energy.power 1) ((v - V) + (V - f)) (u + j) :=
    graphMem.mpr ((x.F.energy.power 1).graph.add_mem (graphMem.mp hu) (graphMem.mp hj))
  refine ⟨u + j, hGraph, ((norm_add_le u j).trans (add_le_add huN hjN)).trans ?_⟩
  calc
    _ ≤ K * ρ * (J * t * p) + E * t * p * ρ := add_le_add
      (mul_le_mul_of_nonneg_left hyN (by positivity))
      (mul_le_mul (mul_le_mul_of_nonneg_left hpE (by positivity)) hρ (by positivity) (by positivity))
    _ = _ := by ring

end QG.Scalar.Dynamics.Einstein
