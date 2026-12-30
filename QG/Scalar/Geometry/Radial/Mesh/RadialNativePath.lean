import QG.Canonical.BlackHoles.Collapse
import QG.Scalar.Geometry.Flow.MetricTTPath
import QG.Scalar.Geometry.Dirichlet.Descent

/-! Physical time derivatives on the large radial continuation's own slabs. -/

noncomputable section
open Filter MeasureTheory Matrix Set
open scoped Topology

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry QG.Geometry.Hamiltonian

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private theorem spatialMetric_trace {z : Amp} (hz : SmoothEnergy z) (a : Aux) (x : Space3) :
    (spatialMetric units z a x).trace = 3 * (1 + a.1.1 x) := by
  simp only [Matrix.trace, Matrix.diag_apply, spatialMetric, Matrix.of_apply, kr, ite_true, mul_one,
    Finset.sum_add_distrib, ← Finset.mul_sum, position_tt_trace hz x, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, three_nsmul]
  ring

/-- Every actual admissible slab supplies the pointwise ADM rates in the
free metric and scalar rows, and the conformal increment rate in the
trace. The proof uses the open time buffer of that slab. -/
theorem radial_slab_free_metric_scalar_rates {I : Set ℝ} {y f : ℝ → Amp} {d : ℝ}
    {solve : Solver} (hI : IsOpen I) (h : slab I y d f solve)
    {t : ℝ} (ht : t ∈ I) (x : Space3) :
    let a := solve t (f t)
    let X := generator units (Energy.data (f t)) (Energy.potentials a) (1 + a.2.1) a.2.2 x
    (∀ i j, HasDerivAt (fun s => position (f s) (tt i j) x)
      (units.kappa⁻¹ * traceFree X.metric i j) t) ∧
    HasDerivAt (fun s => position (f s) sc x) X.phi t ∧
    HasDerivAt (fun s => velocity (f s) sc x) X.pi t ∧
    HasDerivAt (fun s => (solve s (f s)).1.1 x) (X.metric.trace / 3) t := by
  dsimp only
  let a (s : ℝ) := solve s (f s)
  let X := generator units (Energy.data (f t)) (Energy.potentials (a t)) (1 + (a t).2.1) (a t).2.2 x
  have hADM := ((h.2 t ht).2.2.2 x).1
  have hjet (i j : Axis) : HasDerivAt (fun s => spatialMetric units (f s) (a s) x i j)
      (X.metric i j) t := (hADM.1 i j).1
  have htrace : HasDerivAt (fun s => (spatialMetric units (f s) (a s) x).trace) X.metric.trace t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hjet i i
  have hscalar := hADM.2
  refine ⟨fun i j => ?_, hscalar.1, hscalar.2, ?_⟩
  · have hd : HasDerivAt (fun s => traceFree (spatialMetric units (f s) (a s) x) i j)
        (traceFree X.metric i j) t := by
      change HasDerivAt (fun s => spatialMetric units (f s) (a s) x i j -
        kr i j * (spatialMetric units (f s) (a s) x).trace / 3)
        (X.metric i j - kr i j * X.metric.trace / 3) t
      exact (hjet i j).sub ((htrace.const_mul (kr i j)).div_const 3)
    apply (hd.const_mul units.kappa⁻¹).congr_of_eventuallyEq
    filter_upwards [hI.mem_nhds ht] with s hs
    rw [traceFree_spatialMetric (h.2 s hs).1.1, ← mul_assoc,
      inv_mul_cancel₀ (kappa_pos units).ne', one_mul]
  · apply ((htrace.div_const 3).sub_const 1).congr_of_eventuallyEq
    filter_upwards [hI.mem_nhds ht] with s hs
    rw [spatialMetric_trace (h.2 s hs).1.1]
    ring

/-- The actual centre inherits the temporal derivative of the conformal
increment from its own motion. This uses only descent of the selected
stationary auxiliary along equal amplitudes. -/
theorem radial_centre_conformal_temporal_rate {P : ScalarModel.BH.Shape} {δ J : ℝ}
    {g : ScalarModel.BH.Geometry P δ} (A : Canonical.BH.Continuation g J) (t : ℝ) (x : Space3) :
    let a := A.a t
    let X := generator units (Energy.data (A.y t)) (Energy.potentials a) (1 + a.2.1) a.2.2 x
    HasDerivAt (fun s => (A.a s).1.1 x) (X.metric.trace / 3) t := by
  dsimp only
  obtain ⟨I, hI, _, hKI, _, _, _, d, hd, ε, hε, _, _, hSolve, hDesc, hMove⟩ :=
    A.moves {t} isCompact_singleton
  have ht : t ∈ I := hKI (Set.mem_singleton t)
  obtain ⟨hCentre, _, _, hSlab, _⟩ := hMove t (Set.mem_singleton t)
  have hNear : admissible (A.y t) ε (A.y t) :=
    ⟨(A.lift t).2.1, by simpa only [sub_self, xNorm_zero] using hε⟩
  let f (s : ℝ) := A.flow t s (A.y t)
  have hFlow : slab I A.y d f A.solve := (hSlab _ hNear).2
  have hAux (s : ℝ) (hs : s ∈ I) : A.solve s (f s) = A.a s := by
    rw [hDesc s hs _ _ (hFlow.2 s hs).1
      ⟨(A.lift s).2.1, by simpa only [sub_self, xNorm_zero] using hd⟩ (hCentre s hs), hSolve s hs]
  have hData : Energy.data (f t) = Energy.data (A.y t) := by
    have he := hCentre t ht
    exact data_congr he
  have hRate := (radial_slab_free_metric_scalar_rates hI hFlow ht x).2.2.2
  change HasDerivAt (fun s => (A.solve s (f s)).1.1 x)
    ((generator units (Energy.data (f t)) (Energy.potentials (A.solve t (f t)))
      (1 + (A.solve t (f t)).2.1) (A.solve t (f t)).2.2 x).metric.trace / 3) t at hRate
  rw [hData, hAux t ht] at hRate
  apply hRate.congr_of_eventuallyEq
  filter_upwards [hI.mem_nhds ht] with s hs
  rw [hAux s hs]

end QG.Scalar.Geometry
