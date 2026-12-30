import QG.Scalar.Geometry.Dirichlet.StationaryRateJets
import QG.Scalar.Geometry.Dirichlet.TensorRateSymmetry
import QG.Scalar.Geometry.Dirichlet.MomentumTTEquation
import QG.Scalar.Geometry.Dirichlet.StrongLongitudinal

/-! Strong conformal and longitudinal representatives of the local ADM tensor rates. -/

noncomputable section
open MeasureTheory Matrix
open scoped ContDiff
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry QG.Geometry.Hamiltonian

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1400000

private theorem exists_conformalRate {A : Metric3}
    (hA : ∀ i j : Axis, SpatialLpJets 2 3 (fun x => A x i j)) :
    ∃ u : ScalarCompletion 2, ∀ x, scalarValue x u = (A x).trace / 3 := by
  have hj : SpatialLpJets 2 3 (fun x => (A x).trace / 3) :=
    (SpatialLpJets.sum Finset.univ fun i _ => hA i i).divConst 3
  have h6 := (sobolev_l6_of_memLp (hj.smooth 1) (fun i => (hj.diff i).value) (Or.inl hj.value)).1
  obtain ⟨u, hu, _⟩ := exists_scalar_of_smooth _ hj.smooth h6 (fun a _ ha => hj.mem a ha)
  exact ⟨u, hu⟩

private theorem spatialTensorL2_sub {A B : Metric3}
    (hA : ∀ i j, MemLp (fun x => A x i j) 2 volume)
    (hB : ∀ i j, MemLp (fun x => B x i j) 2 volume)
    (hD : ∀ i j, MemLp (fun x => (A x - B x) i j) 2 volume) :
    spatialTensorL2 (fun x => A x - B x) hD = spatialTensorL2 A hA - spatialTensorL2 B hB := by
  apply PiLp.ext
  rintro ⟨i,j⟩
  apply Lp.ext
  change ⇑(spatialTensorL2 (fun x => A x - B x) hD (i,j)) =ᵐ[volume]
    ⇑(spatialTensorL2 A hA (i,j) - spatialTensorL2 B hB (i,j))
  filter_upwards [spatialTensorL2_ae hD i j, spatialTensorL2_ae hA i j, spatialTensorL2_ae hB i j,
    Lp.coeFn_sub (spatialTensorL2 A hA (i,j)) (spatialTensorL2 B hB (i,j))] with x h₀ h₁ h₂ h₃
  rw [h₀, h₃]
  change A x i j - B x i j = spatialTensorL2 A hA (i,j) x - spatialTensorL2 B hB (i,j) x
  rw [h₁, h₂]

/-- On a fixed smaller ball of smooth entrances, the ADM tensor rates agree
pointwise with the free Hamiltonian velocity plus strong conformal and
longitudinal directions in the Euclidean order-two Dirichlet chart. -/
theorem PhaseGradient.tensor_rate_candidates {c : Constants} {B : StationaryEnergy c}
    (G : PhaseGradient B) :
    ∃ r > 0, ∀ {y : Amp}, inBall G.radius y → SmoothEnergy y →
      xNorm 2 y + ‖B.w (coordinates 2 y)‖ < r →
      let z := Energy.data y
      let a := B.lift y
      let p := Energy.potentials a
      let X := generator c z p (1 + a.2.1) a.2.2
      ∃ (u : ScalarCompletion 2) (Y : VectorField 2), ∀ (x : Space3) (i j : Axis),
        (X x).metric i j = kr i j * scalarValue x u + c.kappa * velocity (G.grad y) (tt i j) x ∧
        (X x).momentum i j = c.kappa⁻¹ * velocity (vectorField (G.grad y)) (tt i j) x +
          longitudinal (fun k w => scalarValue w (vectorComponent k Y)) i j x := by
  obtain ⟨r, hr, hmetric⟩ := G.metric_traceFree
  obtain ⟨s, hs, hmomentum⟩ := G.momentum_projection
  obtain ⟨q, hq, hbounds⟩ := B.hamiltonian_rate_bounds
  refine ⟨min (min r s) q, lt_min (lt_min hr hs) hq, ?_⟩
  intro y hy hyS hsmall z a p X
  let N := 1 + a.2.1
  let V := a.2.2
  have hsmall' := hsmall.trans_le (min_le_left _ _)
  have hb : inBall B.radius y := ⟨hy.1, hy.2.trans_le G.subset⟩
  have hJ := hbounds hb hyS (hsmall.trans_le (min_le_right _ _))
  obtain ⟨hA, hP⟩ := hamiltonianRateJets c z p N V hJ
  obtain ⟨u, hu⟩ := exists_conformalRate hA
  let v := vectorField (G.grad y)
  let D : Metric3 := fun x => Matrix.of fun i j => c.kappa⁻¹ * velocity v (tt i j) x
  let R : Metric3 := fun x => (X x).momentum - D x
  have hv : SmoothEnergy v := fun m => (vectorField_bound_of_spatial m
    (fun j => (spatialAxis_bound m j (G.grad_smoothEnergy hy hyS (m + 1))).1)).1
  have hD (i j : Axis) : SpatialLpJets 2 2 (fun x => D x i j) :=
    (show SpatialLpJets 2 2 (velocity v (tt i j)) from
      ⟨velocity_smooth_order hv (tt i j), fun l _ => (free_spatial_jets hv (tt i j) l).2.2⟩).scale _
  have hR (i j : Axis) : SpatialLpJets 2 2 (fun x => R x i j) := (hP i j).sub (hD i j)
  obtain ⟨hDT, hProj⟩ := hmomentum hy hyS (hsmall'.trans_le (min_le_right _ _)) (fun i j => (hP i j).value)
  have hstat := (B.constrained y hb hyS).1
  have hreg := Energy.regularPoint_of_stationary hstat hyS
  have hSymm (x : Space3) : (X x).momentum.IsSymm :=
    momentum_velocity_symmetric
      ⟨fun r => Matrix.isHermitian_iff_isSymm.mp (hreg.positive r).1, hreg.symmetric⟩
      (fun i j => (hJ.metric i j).smooth 2) (fun r => (hreg.positive r).det_pos)
      (hJ.lapse.smooth 2) _ x
  have hGauge := stationary_preserves_gauge hyS hstat
  have hTrace (x : Space3) : (R x).trace = 0 := by
    have hX := congrFun hGauge (none,x)
    change gaugeTrace c z p N V x = 0 at hX
    rw [← momentum_trace] at hX
    exact (Matrix.trace_sub _ _).trans (sub_eq_zero.mpr (hX.trans (hDT.trace x).symm))
  have hZero : spatialTT.starProjection (spatialTensorL2 R (fun i j => (hR i j).value)) = 0 := by
    rw [spatialTensorL2_sub (fun i j => (hP i j).value) hDT.squareIntegrable, map_sub, hProj,
      Submodule.starProjection_eq_self_iff.mpr (spatialTensorL2_weakTT hDT), sub_self]
  obtain ⟨Y, hY⟩ := exists_vectorField_of_longitudinal (fun i j => (hR i j).smooth)
    (fun i j => (hR i j).mem) (fun x => (hSymm x).sub (hDT.symmetric x)) hTrace hZero
  refine ⟨u,Y, fun x i j => ⟨?_, ?_⟩⟩
  · have he := congrArg (fun M : Mat3 => M i j)
      (hmetric hy hyS (hsmall'.trans_le (min_le_left _ _)) x)
    change (X x).metric i j - kr i j * (X x).metric.trace / 3 =
      c.kappa * velocity (G.grad y) (tt i j) x at he
    have hux : scalarValue x u = (X x).metric.trace / 3 := hu x
    rw [hux, ← mul_div_assoc]
    exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)
  · rw [hY i j x]
    change (X x).momentum i j = D x i j + ((X x).momentum i j - D x i j)
    ring

end QG.Scalar.Geometry.Dirichlet
