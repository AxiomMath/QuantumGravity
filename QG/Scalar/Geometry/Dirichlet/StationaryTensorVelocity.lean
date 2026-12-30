import QG.Scalar.Geometry.Dirichlet.CandidateRay
import QG.Scalar.Geometry.Dirichlet.ConstraintGraphVelocity
import QG.Scalar.Geometry.Dirichlet.FieldResidualTangency
import QG.Scalar.Geometry.Dirichlet.ScalarEquation
import QG.Scalar.Geometry.Dirichlet.StationaryRateJets
import QG.Scalar.Geometry.Dirichlet.TensorRateCandidates
import QG.Scalar.Geometry.Dirichlet.TensorRateSymmetry

/-! Constraint tangency of the local ADM Hamiltonian vector identifies
its strong potential rates with the derivative of the stationary graph. -/

noncomputable section
open Filter Set Matrix
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

private theorem direction_eq_of_components (A B : Direction)
    (hm : A.metric = B.metric) (hP : A.momentum = B.momentum)
    (hφ : A.phi = B.phi) (hπ : A.pi = B.pi) : A = B := by
  cases A
  cases B
  simp only [Direction.mk.injEq] at *
  exact ⟨hm,hP,hφ,hπ⟩

/-- The ADM tensor velocities are the derivatives of the two reconstructed
stationary tensor slots with the actual reduced Hamiltonian free velocity. -/
theorem PhaseGradient.tensor_graph_velocity {c : Constants} {B : StationaryEnergy c}
    (G : PhaseGradient B) :
    ∃ r > 0, ∀ {y : Amp}, inBall G.radius y → SmoothEnergy y →
      xNorm 2 y + ‖B.w (coordinates 2 y)‖ < r →
      let a := B.lift y
      let v := vectorField (G.grad y)
      let X := generator c (Energy.data y) (Energy.potentials a) (1 + a.2.1) a.2.2
      ∃ u : Potential 2, (fderiv ℝ B.w (coordinates 2 y) (coordinates 2 v)).1 = u ∧
        ∀ (x : Space3) (i j : Axis),
          (X x).metric i j = kr i j * scalarValue x u.1 + c.kappa * velocity (G.grad y) (tt i j) x ∧
          (X x).momentum i j = c.kappa⁻¹ * velocity v (tt i j) x +
            longitudinal (fun k w => scalarValue w (vectorComponent k u.2)) i j x := by
  obtain ⟨R,r,hr,hRd,hrep,hgraph⟩ := B.constraint_graph_velocity
  obtain ⟨s,hs,hJ⟩ := B.hamiltonian_rate_bounds
  obtain ⟨p,hp,hcand⟩ := G.tensor_rate_candidates
  obtain ⟨q,hq,hregular⟩ := candidateRay_regularPoint_radius c
  refine ⟨min r (min s (min p q)), lt_min hr (lt_min hs (lt_min hp hq)), ?_⟩
  intro y hy hys hsmall a v X
  have hB : inBall B.radius y := ⟨hy.1,hy.2.trans_le G.subset⟩
  have hstat := (B.constrained y hB hys).1
  have hR := Energy.regularPoint_of_stationary hstat hys
  have hsR := hsmall.trans_le (min_le_left ..)
  have hsS := hsmall.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hsP := hsmall.trans_le ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have hsQ := hsmall.trans_le ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
  let A := B.w (coordinates 2 y)
  let W := fderiv ℝ B.w (coordinates 2 y) (coordinates 2 v)
  have hv : SmoothEnergy v := fun m => (vectorField_bound_of_spatial m
    (fun j => (spatialAxis_bound m j (G.grad_smoothEnergy hy hys (m + 1))).1)).1
  have hN (m : ℕ) : ContDiff ℝ m (1 + a.2.1) :=
    contDiff_const.add ((hstat.regular a.2.1 (auxiliarySlot_mem a (true,none))).1 m)
  have hsV (i : Axis) (m : ℕ) : ContDiff ℝ m (a.2.2 i) :=
    (hstat.regular (a.2.2 i) (auxiliarySlot_mem a (true,some i))).1 m
  have hJet := hJ hB hys hsS
  obtain ⟨u,Y,hY⟩ := hcand hy hys hsP
  refine ⟨(u,Y), hgraph hB hys hv hsR (u,Y) ?_, hY⟩
  let U : Auxiliary 2 := ((u,Y),W.2)
  obtain ⟨hG, hP⟩ := hamiltonianRateJets c (Energy.data y) (Energy.potentials a)
    (1 + a.2.1) a.2.2 hJet
  have hM (x : Space3) : candidateRayMetricRate c v U x = (X x).metric := by
    ext i j
    rw [(hY x i j).1]
    change scalarValue x u * kr i j + c.kappa * position v (tt i j) x = _
    rw [show position v (tt i j) x = velocity (G.grad y) (tt i j) x from
      congrFun (position_vectorField (G.grad y) (tt i j)) x]
    ring
  have hL (x : Space3) : candidateRayMomentumRate c v U x = (X x).momentum := by
    ext i j
    rw [(hY x i j).2]
    change velocity v (tt i j) x / c.kappa +
      longitudinal (fun k w => scalarValue w (vectorComponent k Y)) i j x = _
    rw [div_eq_mul_inv, mul_comm (velocity v (tt i j) x)]
  have hG' : MatSmooth 2 (candidateRayMetricRate c v U) := by
    intro i j
    simp_rw [hM]
    exact (hG i j).smooth 2
  have hP' : MatSmooth 1 (candidateRayMomentumRate c v U) := by
    intro i j
    simp_rw [hL]
    exact (hP i j).smooth 1
  have hDir (x : Space3) : candidateRayVelocity c v U x = X x := by
    apply direction_eq_of_components
    · exact hM x
    · exact hL x
    · change position v sc x = _
      rw [show position v sc x = velocity (G.grad y) sc x from
        congrFun (position_vectorField (G.grad y) sc) x]
      exact congrFun (G.scalar_configuration hy hys) x
    · exact congrFun (G.scalar_momentum hy hys) x
  have hSmall : ∀ᶠ t : ℝ in 𝓝 0, xNorm 2 (y + t • v) + ‖A + t • U‖ < r :=
    candidateRay_eventually_small (hys 2) (hv 2) hsR
  have hvS (t : ℝ) : SmoothEnergy (y + t • v) := fun m => x_add (hys m) (x_smul t (hv m))
  have hD : DifferentiableAt ℝ R (coordinates 2 y,A) := by
    apply hRd
    rw [Prod.norm_def]
    exact (max_le ((coordinates_norm_le_xNorm (hys 2)).trans
      (le_add_of_nonneg_right (norm_nonneg A))) (le_add_of_nonneg_left (xNorm_nonneg _ _))).trans_lt hsR
  have hdir (x : Space3) :
      direction c (candidateRayData y v) (candidateRayPotentials A U) x = X x :=
    (candidateRay_direction (hys 2) (hv 2) hR (realizeAux_contDiff_one A) (realizeAux_contDiff_one U) x).trans
      (hDir x)
  have hf := candidateRay_family hys hv hR (realizeAux_contDiff_one A) (realizeAux_contDiff_one U) hG' hP'
  obtain ⟨hh,hhP⟩ := component_smooth hys hstat 3
  have h0y : y + (0 : ℝ) • v = y := by simp
  have h0a : A + (0 : ℝ) • U = A := by simp
  intro b hb hb₀
  have hMix := representedResidual_constraint_tangent
    (y := fun t : ℝ => y + t • v) (u := fun t : ℝ => A + t • U)
    (candidateRay_coordinate_deriv (hys 2) (hv 2) A U)
    (by rwa [h0y,h0a])
    (hSmall.mono fun t ht => hrep _ _ (hvS t) ht)
    (hregular hys hv hR (realizeAux_contDiff_one A) (realizeAux_contDiff_one U) hG' hP' hsQ)
    (.of_forall hvS) (.of_forall fun t => realizeAux_contDiff_one (A + t • U))
    (by rwa [h0y,h0a]) hf
    (by rwa [h0y,h0a])
    (by rw [h0y,h0a]; exact fun i j => (hhP i j).of_le (by decide))
    (by rw [h0y]; exact position_smooth_order hys sc 3)
    (by rw [h0y]; exact velocity_smooth_order hys sc 2)
    (hN 3) (fun i => hsV i 3) (fun x => by rw [h0y,h0a]; exact hdir x) b hb hb₀
  rwa [h0y,h0a] at hMix

end QG.Scalar.Geometry.Dirichlet
