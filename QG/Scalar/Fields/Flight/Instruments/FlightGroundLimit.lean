import QG.Scalar.Fields.Operators.PlaneVacuum

/-! Strong commutation with the finite-plane Weyl action controls the vacuum leakage. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Approximation
open private packet packet_int from QG.Scalar.Fields.Operators.PlaneVacuum

set_option autoImplicit false

private theorem flight_average_commutator {H : Hilbert} {n : ℕ} (A : PlaneAction H n)
    (U : ℕ → Op H) (hu : ∀ i (y : H.E), ‖U i y‖ ≤ ‖y‖)
    (h : ∀ z v, Tendsto (fun i => U i (A.W z v) - A.W z (U i v)) atTop (𝓝 0))
    (v : H.E) :
    Tendsto (fun i => U i (A.average v) - A.average (U i v)) atTop (𝓝 0) := by
  let D (i : ℕ) (z : PhaseSpace n) := U i (packet A v z) - packet A (U i v) z
  have hInt (i : ℕ) : Integrable (D i) :=
    ((U i).integrable_comp (packet_int A v)).sub (packet_int A (U i v))
  have hIntegral (i : ℕ) : U i (A.average v) - A.average (U i v) = ∫ z, D i z := by
    change U i (∫ z, packet A v z) - (∫ z, packet A (U i v) z) = _
    rw [← (U i).integral_comp_comm (packet_int A v),
      ← integral_sub ((U i).integrable_comp (packet_int A v)) (packet_int A (U i v))]
  have hD (i : ℕ) (z : PhaseSpace n) :
      D i z = (weightG 1 z : ℂ) • (U i (A.W z v) - A.W z (U i v)) := by
    simp only [D, packet, map_smul, smul_sub]
  have hLimit :
      Tendsto (fun i => ∫ z, D i z) atTop (𝓝 (∫ _ : PhaseSpace n, (0 : H.E))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => weightG 1 z * (2 * ‖v‖))
      (Eventually.of_forall fun i => (hInt i).aestronglyMeasurable) ?_
      ((weightG_int (n := n) one_pos).mul_const _) ?_
    · refine Eventually.of_forall fun i => Eventually.of_forall fun z => ?_
      rw [hD, norm_smul, Complex.norm_real, Real.norm_of_nonneg (weightG_pos 1 z).le]
      apply mul_le_mul_of_nonneg_left _ (weightG_pos 1 z).le
      refine (norm_sub_le _ _).trans ?_
      rw [(A.W z).norm_map, two_mul]
      exact add_le_add ((hu i _).trans_eq ((A.W z).norm_map v)) (hu i v)
    · refine Eventually.of_forall fun z => ?_
      simpa only [hD, smul_zero] using (h z v).const_smul (weightG 1 z : ℂ)
  simpa only [hIntegral, integral_zero] using hLimit

theorem flight_ground_limit {H : Hilbert} {n : ℕ} (A : PlaneAction H n)
    (U : ℕ → Op H) (hu : ∀ i, ‖U i‖ ≤ 1)
    (h : ∀ z v, Tendsto (fun i => U i (A.W z v) - A.W z (U i v)) atTop (𝓝 0))
    (v : A.spectator.E) :
    let E := A.includeGround.toContinuousLinearMap
    Tendsto (fun i => U i (E v) - E (E.adjoint (U i (E v)))) atTop (𝓝 0) := by
  let E := A.includeGround.toContinuousLinearMap
  let : CompleteSpace A.ground := A.ground_closed.completeSpace_coe
  let R : Op H := A.groundᗮ.starProjection
  have hR (x : H.E) : R x = x - E (E.adjoint x) := by
    change A.groundᗮ.starProjection x = x - A.ground.subtypeL (A.ground.subtypeL.adjoint x)
    rw [Submodule.starProjection_orthogonal_val, Submodule.adjoint_subtypeL,
      Submodule.starProjection, ContinuousLinearMap.comp_apply]
  have hKill (x : H.E) : R (A.average x) = 0 := by
    have hGround : A.average x ∈ A.ground :=
      Submodule.le_topologicalClosure _ (LinearMap.mem_range_self A.average x)
    change A.groundᗮ.starProjection (A.average x) = 0
    rw [Submodule.starProjection_orthogonal_val,
      A.ground.starProjection_eq_self_iff.mpr hGround, sub_self]
  have hContract (i : ℕ) (x : H.E) : ‖U i x‖ ≤ ‖x‖ := by
    calc
      _ ≤ ‖U i‖ * ‖x‖ := (U i).le_opNorm x
      _ ≤ _ := mul_le_of_le_one_left (norm_nonneg x) (hu i)
  have hRange (x : H.E) : Tendsto (fun i => R (U i (A.average x))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero, map_sub, hKill, sub_zero] using
      (R.continuous.tendsto 0).comp (flight_average_commutator A U hContract h x)
  have hClose : E v ∈ closure (LinearMap.range A.average : Set H.E) :=
    (v : A.ground).property
  change Tendsto (fun i => U i (E v) - E (E.adjoint (U i (E v)))) atTop (𝓝 0)
  simp_rw [← hR]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp hClose (ε / 2) (half_pos hε)
  filter_upwards [Metric.tendsto_nhds.mp (hRange x) (ε / 2) (half_pos hε)] with i hi
  have hGap : dist (R (U i (E v))) (R (U i (A.average x))) ≤ dist (E v) (A.average x) := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]
    exact (A.groundᗮ.norm_starProjection_apply_le _).trans (hContract i _)
  refine (dist_triangle _ (R (U i (A.average x))) _).trans_lt ?_
  linarith only [hGap, hx, hi]

end QG.Scalar.Fields
