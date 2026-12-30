import QG.Scalar.Geometry.Radial.Evolution.RadialTensorMomentumReading
import QG.Scalar.Geometry.Dirichlet.MetricTTEquation

/-! Physical projection of the tensor momentum equation on the canonical
slab, and passage to its variation when the time and entrance derivatives
are supplied. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry
open QG.Geometry.Hamiltonian

set_option maxHeartbeats 1000000

/-- The strong physical time derivative of the free tensor momentum on
the true ADM slab is the flat TT projection of the native momentum
generator. The hypotheses specify physical Lebesgue L² representatives. -/
theorem radial_slab_tensor_momentum_projection {I : Set ℝ} {y f : ℝ → Amp} {d : ℝ}
    {solve : Solver} (hI : IsOpen I) (h : slab I y d f solve)
    {t : ℝ} (ht : t ∈ I) (u : ℝ → TensorL2) (v : TensorL2)
    (hu : ∀ s ∈ I, ∀ i j, ⇑(u s (i,j)) =ᵐ[volume] velocity (f s) (tt i j))
    (hv : HasDerivAt u v t)
    (hX : ∀ i j, MemLp (fun x => units.kappa *
      (generator units (Energy.data (f t)) (Energy.potentials (solve t (f t)))
        (1 + (solve t (f t)).2.1) (solve t (f t)).2.2 x).momentum i j) 2 volume) :
    v = spatialTT.starProjection (spatialTensorL2 (fun x => Matrix.of fun i j =>
      units.kappa * (generator units (Energy.data (f t)) (Energy.potentials (solve t (f t)))
        (1 + (solve t (f t)).2.1) (solve t (f t)).2.2 x).momentum i j) hX) := by
  let N : Metric3 := fun x => Matrix.of fun i j =>
    units.kappa * (generator units (Energy.data (f t)) (Energy.potentials (solve t (f t)))
      (1 + (solve t (f t)).2.1) (solve t (f t)).2.2 x).momentum i j
  have hNX : ∀ i j, MemLp (fun x => N x i j) 2 volume := hX
  have hRep (s : ℝ) (hs : s ∈ I) :
      ∃ H : SpatialTT (fun x => Matrix.of (fun i j => velocity (f s) (tt i j) x)),
        u s = spatialTensorL2 _ H.squareIntegrable := by
    have H : SpatialTT (fun x => Matrix.of (fun i j => velocity (f s) (tt i j) x)) := by
      simpa only [one_mul] using velocity_spatialTT (h.2 s hs).1.1 1
    refine ⟨H, ?_⟩
    ext ⟨i,j⟩ : 1
    exact Lp.ext ((hu s hs i j).trans (spatialTensorL2_ae H.squareIntegrable i j).symm)
  have hRange : ∀ᶠ s in 𝓝 t, u s ∈ spatialTT :=
    Filter.Eventually.mono (hI.mem_nhds ht) fun s hs => by
      obtain ⟨H, he⟩ := hRep s hs
      rw [he]
      exact spatialTensorL2_weakTT H
  have hV : v ∈ spatialTT := by
    apply spatialTT_closed.mem_of_tendsto hv.tendsto_slope_zero
    have htend : Tendsto (fun a : ℝ => t + a) (𝓝[≠] 0) (𝓝 t) := by
      have hc : Continuous (fun a : ℝ => t + a) := continuous_const.add continuous_id
      simpa only [add_zero] using hc.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (a := (0 : ℝ)))
    filter_upwards [htend.eventually hRange] with a ha
    exact spatialTT.smul_mem a⁻¹ (spatialTT.sub_mem ha hRange.self_of_nhds)
  have hE : spatialTT.starProjection v = spatialTT.starProjection (spatialTensorL2 N hNX) := by
    apply projectTT_eq_of_compact_tests
    intro q hq
    let test := tensorL2 q.val
    have hd := ((innerSL ℝ test).hasFDerivAt.comp_hasDerivAt t hv)
    have hd' : HasDerivAt (fun s => ⟪u s, test⟫_ℝ) ⟪v, test⟫_ℝ t := by
      have he (x : TensorL2) : (innerSL ℝ test) x = ⟪x, test⟫_ℝ := real_inner_comm x test
      apply (hd.congr_deriv (he v)).congr_of_eventuallyEq
      exact .of_forall fun s => (he (u s)).symm
    have hqRun := radial_slab_tensor_momentum_test hI h ht q hq
    have hqRun' : HasDerivAt (fun s => ⟪u s, test⟫_ℝ)
        ⟪spatialTensorL2 N hNX, test⟫_ℝ t := by
      rw [show test = tensorL2 q.val from rfl, spatialTensorL2_inner hNX q]
      simp only [N, dot3, Matrix.of_apply, mul_comm (units.kappa * _) _]
      apply hqRun.congr_of_eventuallyEq
      filter_upwards [hI.mem_nhds ht] with s hs
      obtain ⟨H, he⟩ := hRep s hs
      rw [he, spatialTensorL2_inner H.squareIntegrable q]
      simp only [dot3, Matrix.of_apply, mul_comm (velocity _ _ _) _]
    exact hd'.unique hqRun'
  rw [Submodule.starProjection_eq_self_iff.mpr hV] at hE
  exact hE

/-- Differentiating the physical projected time rates of the true family
at a fixed date commutes with the fixed spatial TT projection. The
ordered time/entrance interchange is stated as a premise on the strong
momentum rate (D). -/
theorem radial_tensor_momentum_projection_variation {D N : ℝ → TensorL2}
    {v R : TensorL2}
    (hRate : D =ᶠ[𝓝 0] fun z => spatialTT.starProjection (N z))
    (hv : HasDerivAt D v 0) (hN : HasDerivAt N R 0) :
    v = spatialTT.starProjection R := by
  have hp := (spatialTT.starProjection.hasFDerivAt.comp_hasDerivAt 0 hN)
  exact hv.unique (hp.congr_of_eventuallyEq hRate)

end QG.Scalar.Geometry.Dirichlet
