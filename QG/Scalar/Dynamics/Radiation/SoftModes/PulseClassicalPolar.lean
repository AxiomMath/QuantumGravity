import QG.Scalar.Dynamics.Radiation.SoftModes.PulseClassicalSource

/-! The polarization of the ray coefficient is the physical symplectic
pairing with the cubic Hamiltonian vector field. -/

noncomputable section
namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields QG.Geometry
open private pulsePlane cubicRay_coeff from QG.Scalar.Fields.Returns.Laws.ScalarForceCoefficient
open private forceRay_second from QG.Geometry.Hamiltonian.ProjectedForce

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants}

private theorem pulse_polar_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (ha : AnalyticAt ℝ F 0) (u v : E) :
    let D (p : E) := rayCoeff 3 (fun t : ℝ => F (t • p))
    (D (u+v) + D (u-v) - 2 * D u) / 2 = -iteratedDeriv 2 (forceRay F u v) 0 / 2 := by
  intro D
  let M := fderiv ℝ (fderiv ℝ (fderiv ℝ F)) 0
  have hM (p : Fin 3 → E) :
      iteratedFDeriv ℝ 3 F 0 p = M (p 0) (p 1) (p 2) := by
    rw [iteratedFDeriv_succ_apply_right (n := 2),iteratedFDeriv_two_apply]
    rfl
  have hD (p : E) : D p = M p p p / 6 := by
    dsimp only [D, rayCoeff]
    rw [iteratedDeriv_ray ha,hM]
    norm_num
  have h₁ : M v u v = M u v v := by
    have h := ha.contDiffAt.iteratedFDeriv_comp_perm ![u,v,v] (Equiv.swap 0 1)
    rw [hM,hM] at h
    simpa [Equiv.swap_apply_def] using h
  have h₂ : M v v u = M u v v := by
    have h := ha.contDiffAt.iteratedFDeriv_comp_perm ![u,v,v] (Equiv.swap 0 2)
    rw [hM,hM] at h
    simpa [Equiv.swap_apply_def] using h
  rw [hD,hD,hD,forceRay_second ha,hM]
  simp only [map_add,map_sub,add_apply,sub_apply,h₁,h₂]
  change _ = - -M u v v / 2
  ring

/-- This uses the ray of the actual chart, with the full curvature
coefficient and no assumption about the separate species. -/
theorem pulse_cubicPair_polar (C : Chart c) (z v : Label) :
    cubicPair c z v = (cubicEnergy c (v+z) + cubicEnergy c (v-z) - 2 * cubicEnergy c v) / 2 := by
  let P := pulsePlane v z
  have hC (p : ℝ × ℝ) : rayCoeff 3 (fun t : ℝ => C.energy (P (t • p))) = cubicEnergy c (P p) := by
    simp_rw [map_smul]
    exact (cubic_vertex C _).2
  have h := pulse_polar_derivative (plane_bounds C P).energy (1,0) (0,1)
  dsimp only at h
  rw [hC,hC,hC,map_add,map_sub,
    show P (1,0) = v by simp [P,pulsePlane],show P (0,1) = z by simp [P,pulsePlane],
    cubicRay_coeff C v z] at h
  rw [h]
  ring

end QG.Scalar.Dynamics.Radiation
