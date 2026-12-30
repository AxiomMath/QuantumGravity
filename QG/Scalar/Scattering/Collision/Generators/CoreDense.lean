import QG.Scalar.Scattering.Collision.Generators.Core
import QG.Recognition.Additivity

/-! Density of the finite energy and occupation core. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

private theorem spectrum_Iic_tendsto {H : Hilbert} (S : Spectrum H) (v : H.E) :
    Tendsto (fun N : ℕ => S.P (Set.Iic (N : ℝ)) v) atTop (𝓝 v) := by
  let := S.finite v
  have hmeasure := (tendsto_measure_Iic_atTop (S.law v)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)
  have hreal : Tendsto (fun N : ℕ => (S.law v).real (Set.Iic (N : ℝ))) atTop
      (𝓝 ((S.law v).real Set.univ)) :=
    (ENNReal.tendsto_toReal (measure_ne_top (S.law v) Set.univ)).comp hmeasure
  have hnorm : Tendsto (fun N : ℕ => ‖S.P (Set.Iic (N : ℝ)) v‖ ^ 2) atTop (𝓝 (‖v‖ ^ 2)) := by
    simpa only [S.mass _ _ measurableSet_Iic, S.mass _ _ MeasurableSet.univ, S.unit,
      one_apply_eq_self] using hreal
  have hdist (N : ℕ) : dist (S.P (Set.Iic (N : ℝ)) v) v =
      Real.sqrt (‖v‖ ^ 2 - ‖S.P (Set.Iic (N : ℝ)) v‖ ^ 2) := by
    have h := (Recognition.fromSpectral S).toEvents.nested
      (measurableSet_Iic (a := (N : ℝ))) MeasurableSet.univ (Set.subset_univ _) v
    change dist (S.P (Set.Iic (N : ℝ)) v) (S.P Set.univ v) =
      Real.sqrt (‖S.P Set.univ v‖ ^ 2 - ‖S.P (Set.Iic (N : ℝ)) v‖ ^ 2) at h
    rwa [S.unit, one_apply_eq_self] at h
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [hdist]
  simpa only [sub_self, Real.sqrt_zero] using
    ((tendsto_const_nhds (x := ‖v‖ ^ (2 : ℕ))).sub hnorm).sqrt

/-- Applying both cutoffs gives a vector with bounded energy and occupation. -/
theorem collisionCore_project_mem {c : Constants} (x : Realized c)
    (N : ℕ) (D : ℝ) (v : x.H.E) :
    x.F.energy.P (Set.Iic D) (x.F.number.P (Set.Iic (N : ℝ)) v) ∈ collisionCore x := by
  classical
  refine ⟨N, D, ?_, ?_⟩
  · unfold boundedEnergy
    simpa only [Set.inter_self, mul_apply_eq_comp] using
      (DFunLike.congr_fun (x.F.energy.inter (Set.Iic D) (Set.Iic D)
        measurableSet_Iic measurableSet_Iic) (x.F.number.P (Set.Iic (N : ℝ)) v)).symm
  · apply (finiteCount_iff N _).mpr
    intro n hn
    rw [x.F.totalEnergy _ measurableSet_Iic]
    filter_upwards [x.F.particles _ (measurable_fst measurableSet_Iic) n
      (x.F.number.P (Set.Iic (N : ℝ)) v), x.F.count (Set.Iic (N : ℝ)) measurableSet_Iic n v]
      with k hk hcount
    have hz : x.F.wave n (x.F.number.P (Set.Iic (N : ℝ)) v) k = 0 := by
      simpa only [Set.mem_Iic, Nat.cast_le, ite_eq_right (not_le_of_gt hn)] using hcount
    exact hk.trans (by simp only [hz, ite_self, Pi.zero_apply])

/-- The energy and occupation cutoffs taken at the same integer converge strongly. -/
theorem collisionCore_project_tendsto {c : Constants} (x : Realized c) (v : x.H.E) :
    Tendsto (fun N : ℕ => x.F.energy.P (Set.Iic (N : ℝ))
      (x.F.number.P (Set.Iic (N : ℝ)) v)) atTop (𝓝 v) := by
  have henergy := spectrum_Iic_tendsto x.F.energy v
  have hnumber := spectrum_Iic_tendsto x.F.number v
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp henergy _ (half_pos hε),
    Metric.tendsto_nhds.mp hnumber _ (half_pos hε)] with N hE hN
  let E := x.F.energy.P (Set.Iic (N : ℝ))
  let w := x.F.number.P (Set.Iic (N : ℝ)) v
  have hcontract : dist (E w) (E v) ≤ dist w v := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (Recognition.fromSpectral x.F.energy).toEvents.contract measurableSet_Iic (w - v)
  exact ((dist_triangle _ (E v) _).trans (add_le_add hcontract (le_refl _))).trans_lt
    (by simpa only [add_halves] using add_lt_add hN hE)

theorem dense_collisionCore {c : Constants} (x : Realized c) : Dense (collisionCore x) :=
  fun v => mem_closure_of_tendsto (collisionCore_project_tendsto x v)
    (Eventually.of_forall fun N => collisionCore_project_mem x N (N : ℝ) v)

end QG.Scalar.Scattering
