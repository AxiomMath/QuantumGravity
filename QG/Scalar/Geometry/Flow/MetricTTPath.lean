import QG.Scalar.Geometry.Dirichlet.MetricTTEquation
import QG.Scalar.Geometry.Flow.EinsteinFlow

/-! The projected metric identity along the actual signed Einstein flow. -/

noncomputable section
open Filter MeasureTheory Matrix Set
open scoped Topology
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry
open QG.Geometry.Hamiltonian Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

/-- Opposite-signed dates on the enlarged interval share a strong
neighborhood on which the graph coordinates satisfy any smaller bound. -/
theorem EinsteinFlow.uniform_graph_entrance {c : Constants} (F : EinsteinFlow c) {r : ℝ}
    (hr : 0 < r) : ∃ d > 0, d ≤ F.size ∧
    ∀ {y : Amp} {δ t : ℝ}, SmoothEnergy y → xNorm 6 y ≤ δ → δ ∈ Ioc 0 d →
      |t| ≤ 4 * F.time / δ → xNorm 2 (F.flow y t) + ‖F.base.w (coordinates 2 (F.flow y t))‖ < r := by
  obtain ⟨K, hK, hquad⟩ := F.base.graph_quadratic
  let s := min (r / 3) K⁻¹
  have hs : 0 < s := lt_min (div_pos hr (by norm_num)) (inv_pos.mpr hK)
  have hG : 0 < F.growth := zero_lt_one.trans_le (F.bound_ge_one.trans F.sizes.2.2.1)
  let d := min F.size (s / F.growth)
  refine ⟨d, lt_min F.sizes.1 (div_pos hs hG), min_le_left _ _, ?_⟩
  intro y δ t hy hd hδ ht
  have hδF : δ ∈ Ioc 0 F.size := ⟨hδ.1,hδ.2.trans (min_le_left _ _)⟩
  obtain ⟨hf, hsize⟩ := F.solved y hy δ hd (F.public_size hδF)
  let z := F.flow y t
  have hz := hf.2 t (abs_le.mp ht)
  have hb : inBall F.base.radius z := ⟨hz.1.1, hz.1.2.trans_le (F.subset.trans F.gradient.subset)⟩
  have hC := coordinates_norm_le_xNorm (hz.2.1 2)
  have hx : xNorm 2 z ≤ s := calc
    _ ≤ xNorm 6 z := (lower_X (by decide) (hz.2.1 6)).2
    _ ≤ F.growth * δ := hsize t ht
    _ ≤ s := by
      rw [mul_comm]
      exact (le_div_iff₀ hG).mp (hδ.2.trans (min_le_right _ _))
  have hw := hquad (coordinates 2 z) (by
    rw [Metric.mem_ball, dist_zero_right]
    exact hC.trans_lt hb.2)
  have hsK : K * s ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le).trans_eq
      (mul_inv_cancel₀ hK.ne')
  calc
    _ ≤ s + K * s ^ 2 := add_le_add hx (hw.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hC.trans hx) _) hK.le))
    _ ≤ s + s := by nlinarith only [mul_le_mul_of_nonneg_right hsK hs.le]
    _ < r := by linarith only [hr, show s ≤ r / 3 from min_le_left _ _]

/-- The trace-free metric slot has exactly the free tensor position. -/
theorem traceFree_spatialMetric {c : Constants} {z : Amp} (hz : SmoothEnergy z)
    (a : Aux) (x : Space3) (i j : Axis) :
    traceFree (spatialMetric c z a x) i j = c.kappa * position z (tt i j) x := by
  have htrace : (spatialMetric c z a x).trace = 3 * (1 + a.1.1 x) := by
    simp only [Matrix.trace, Matrix.diag_apply, spatialMetric, Matrix.of_apply, kr, ite_true,
      mul_one, Finset.sum_add_distrib, ← Finset.mul_sum, position_tt_trace hz x, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, three_nsmul]
    ring
  change spatialMetric c z a x i j - kr i j * (spatialMetric c z a x).trace / 3 = _
  rw [htrace]
  simp only [spatialMetric, Matrix.of_apply]
  ring

/-- The trace-free metric rate at every point of the open signed slab
agrees with the local Hamiltonian metric rate in the same trace-free slots. -/
theorem EinsteinFlow.metric_traceFree_equations {c : Constants} (F : EinsteinFlow c) :
    ∃ d > 0, d ≤ F.size ∧
    ∀ {y : Amp} {δ : ℝ}, SmoothEnergy y → xNorm 6 y ≤ δ → δ ∈ Ioc 0 d →
      ∀ {t : ℝ}, |t| < 4 * F.time / δ → ∀ (x : Space3) (i j : Axis),
        let a := F.base.lift (F.flow y t)
        let V := generator c (Energy.data (F.flow y t)) (Energy.potentials a)
          (1 + a.2.1) a.2.2 x
        HasDerivAt (fun s => traceFree (spatialMetric c (F.flow y s)
          (F.base.lift (F.flow y s)) x) i j) (traceFree V.metric i j) t := by
  obtain ⟨r, hr, hmetric⟩ := F.gradient.metric_traceFree
  obtain ⟨d, hd, hdF, hsmall⟩ := F.uniform_graph_entrance hr
  refine ⟨d, hd, hdF, ?_⟩
  intro y δ hy he hδ t ht x i j a V
  have hδF : δ ∈ Ioc 0 F.size := ⟨hδ.1, hδ.2.trans hdF⟩
  have hf := (F.solved y hy δ he (F.public_size hδF)).1
  have hs := hf.2 t (abs_le.mp ht.le)
  have h := (solves_position_deriv hf (abs_lt.mp ht) (tt i j) x).const_mul c.kappa
  have hr := congrArg (fun A : Mat3 => A i j) (hmetric
    ⟨hs.1.1,hs.1.2.trans_le F.subset⟩ hs.2.1 (hsmall hy he hδ ht.le) x)
  change traceFree V.metric i j = _ at hr
  rw [hr]
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp ht)] with s hts
  exact traceFree_spatialMetric (hf.2 s (Ioo_subset_Icc_self hts)).2.1 _ x i j

end QG.Scalar.Geometry
