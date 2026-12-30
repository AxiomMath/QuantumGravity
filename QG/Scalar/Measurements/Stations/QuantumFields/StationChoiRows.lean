import QG.Scalar.Measurements.Stations.Writing.StationWriterStability
import QG.Witness.Idle

/-! Finite row assembly and convergence under writer resolvent normalization. -/

noncomputable section

open Filter QG.ScalarModel QG.Witness QG.Recognition
open scoped Classical Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {H K : Hilbert} {ι : Type} [Fintype ι]

/-- Put a family of bounded operators in separate idle coordinates. -/
def stationChoiRows (X : ι → Op H) : Between H (joint H ι) :=
  ∑ i, (idleAxis H i).comp (X i)

theorem stationChoiRows_apply (X : ι → Op H) (v : H.E) (i : ι) :
    (stationChoiRows X v) i = X i v := by
  simp only [stationChoiRows, sum_apply, lp.coeFn_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, idleAxis, lp.singleContinuousLinearMap_apply,
    lp.single_apply, Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem stationChoiRows_adjoint_apply (X : ι → Op H) (w : (joint H ι).E) :
    (stationChoiRows X).adjoint w = ∑ i, (X i).adjoint (w i) := by
  simp only [stationChoiRows, map_sum, ContinuousLinearMap.adjoint_comp, sum_apply,
    ContinuousLinearMap.comp_apply, idleAxisAdjoint]

theorem stationChoiRows_gram (X : ι → Op H) :
    (stationChoiRows X).adjoint.comp (stationChoiRows X) = ∑ i, (X i).adjoint * X i := by
  apply ContinuousLinearMap.ext
  intro v
  calc
    _ = ∑ i, (X i).adjoint ((stationChoiRows X v) i) := stationChoiRows_adjoint_apply X _
    _ = _ := by
      simp only [sum_apply, mul_apply_eq_comp]
      exact Finset.sum_congr rfl fun i _ => congrArg ((X i).adjoint) (stationChoiRows_apply X v i)

private theorem stationChoiRows_input_stability (A : Between H K) (x o : H.E) (y : K.E) :
    ‖(2 : ℝ) • x - (2 : ℝ) • stationWriterInv A o‖ ≤
      ‖A x - y‖ + 2 * ‖x + A.adjoint y - o‖ := by
  let R := stationWriterInv A
  have hRself : IsSelfAdjoint R := by
    unfold R stationWriterInv
    exact cfc_predicate _ _
  have hRA : ‖R.comp A.adjoint‖ ≤ 1 / 2 := by
    have hNorm : (2 : ℝ) * ‖A.comp R‖ ≤ 1 := by
      have h : ‖(2 : ℂ) • A.comp R‖ ≤ 1 := stationWriterInv_comp_norm_le A
      simpa only [norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num] using h
    have hAdj : (A.comp R).adjoint = R.comp A.adjoint := by
      rw [ContinuousLinearMap.adjoint_comp, show R.adjoint = R from hRself]
    rw [← hAdj, ContinuousLinearMap.adjoint.norm_map]
    linarith only [hNorm]
  have hInv : R (x + A.adjoint (A x)) = x :=
    congrArg (fun T : Op H => T x) (stationWriterInv_mul A)
  have hRes :
      x + A.adjoint (A x) - o = A.adjoint (A x - y) + (x + A.adjoint y - o) := by
    rw [map_sub]
    abel
  have hDiff : x - R o = R (A.adjoint (A x - y)) + R (x + A.adjoint y - o) := calc
    _ = R (x + A.adjoint (A x) - o) := by rw [map_sub, hInv]
    _ = _ := by rw [hRes, map_add]
  change ‖(2 : ℝ) • x - (2 : ℝ) • R o‖ ≤ _
  rw [← smul_sub, norm_smul_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), hDiff]
  calc
    _ ≤ 2 * (‖R (A.adjoint (A x - y))‖ + ‖R (x + A.adjoint y - o)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ 2 * ((1 / 2) * ‖A x - y‖ + 1 * ‖x + A.adjoint y - o‖) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add ((R.comp A.adjoint).le_of_opNorm_le hRA (A x - y))
          (R.le_of_opNorm_le (stationWriterInv_norm_le A) (x + A.adjoint y - o))) (by norm_num)
    _ = _ := by ring

/-- Resolvent normalization preserves the limiting rows on the tested
vector and makes the complementary output tend to zero. -/
theorem stationChoiRows_tendsto {α : Type*} (l : Filter α)
    (A : α → ι → Op H) (X : ι → Op H) (v : H.E)
    (hA : ∀ i, Tendsto (fun t => A t i v) l (𝓝 (X i v)))
    (hAdj : ∀ i, Tendsto (fun t => (A t i).adjoint (X i v)) l (𝓝 ((X i).adjoint (X i v))))
    (hX : (stationChoiRows X).adjoint.comp (stationChoiRows X) = 1) :
    let R (t : α) := (2 : ℝ) • stationWriterInv (stationChoiRows (A t))
    (∀ i, Tendsto (fun t => A t i (R t v)) l (𝓝 (X i v))) ∧
      Tendsto (fun t => v - R t v) l (𝓝 0) := by
  intro R
  let G (t : α) := stationChoiRows (A t)
  let w := stationChoiRows X v
  let x := (1 / 2 : ℝ) • v
  let y := (1 / 2 : ℝ) • w
  have hx : (2 : ℝ) • x = v := by norm_num [x, smul_smul]
  have hy : (2 : ℝ) • y = w := by norm_num [y, smul_smul]
  have hG : Tendsto (fun t => G t v) l (𝓝 w) := by
    simpa only [G, w, stationChoiRows, sum_apply, ContinuousLinearMap.comp_apply,
      Function.comp_apply] using
      tendsto_finsetSum Finset.univ (fun i _ => ((idleAxis H i).continuous.tendsto _).comp (hA i))
  have hUnit : (∑ i, (X i).adjoint (X i v)) = v := by
    have h := congrArg (fun T : Op H => T v) ((stationChoiRows_gram X).symm.trans hX)
    simpa only [sum_apply, mul_apply_eq_comp, one_apply_eq_self] using h
  have hGw : Tendsto (fun t => (G t).adjoint w) l (𝓝 v) := by
    have hSum := tendsto_finsetSum Finset.univ (fun i _ => hAdj i)
    rw [hUnit] at hSum
    refine hSum.congr fun t => ?_
    symm
    calc
      _ = ∑ i, (A t i).adjoint (w i) := stationChoiRows_adjoint_apply (A t) w
      _ = _ := Finset.sum_congr rfl fun i _ => congrArg ((A t i).adjoint) (stationChoiRows_apply X v i)
  have hGx : Tendsto (fun t => G t x) l (𝓝 y) := by
    simpa only [x, y, ContinuousLinearMap.map_smul_of_tower] using hG.const_smul (1 / 2 : ℝ)
  have hGy : Tendsto (fun t => (G t).adjoint y) l (𝓝 x) := by
    simpa only [x, y, ContinuousLinearMap.map_smul_of_tower] using hGw.const_smul (1 / 2 : ℝ)
  have hFirst : Tendsto (fun t => ‖G t x - y‖) l (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hGx.sub (tendsto_const_nhds (x := y))).norm
  have hxx : x + x = v := (two_smul ℝ x).symm.trans hx
  have hSecond : Tendsto (fun t => ‖x + (G t).adjoint y - v‖) l (𝓝 0) := by
    simpa only [hxx, sub_self, norm_zero] using
      (((tendsto_const_nhds (x := x)).add hGy).sub (tendsto_const_nhds (x := v))).norm
  have hOut : Tendsto (fun t => G t (R t v)) l (𝓝 w) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hBound : Tendsto (fun t => 2 * (‖G t x - y‖ + ‖x + (G t).adjoint y - v‖)) l (𝓝 0) := by
      simpa only [add_zero, mul_zero] using (hFirst.add hSecond).const_mul (2 : ℝ)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) hBound
    have hOutput : G t (R t v) = (2 : ℝ) • G t (stationWriterInv (G t) v) := by
      change G t ((2 : ℝ) • stationWriterInv (G t) v) = _
      exact (G t).map_smul_of_tower (2 : ℝ) _
    calc
      ‖G t (R t v) - w‖ = ‖(2 : ℝ) • G t (stationWriterInv (G t) v) - (2 : ℝ) • y‖ :=
        congrArg norm (congrArg₂ Sub.sub hOutput hy.symm)
      _ ≤ _ := stationWriterInv_stability (G t) x v y
  refine ⟨fun i => ?_, ?_⟩
  · have h := ((idleAxis H i).adjoint.continuous.tendsto w).comp hOut
    have hEnd : (idleAxis H i).adjoint w = X i v :=
      (idleAxisAdjoint i w).trans (stationChoiRows_apply X v i)
    rw [hEnd] at h
    exact h.congr fun t => (idleAxisAdjoint i (G t (R t v))).trans
      (stationChoiRows_apply (A t) (R t v) i)
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    have hBound : Tendsto (fun t => ‖G t x - y‖ + 2 * ‖x + (G t).adjoint y - v‖) l (𝓝 0) := by
      simpa only [mul_zero, add_zero] using hFirst.add (hSecond.const_mul (2 : ℝ))
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) hBound
    have h := stationChoiRows_input_stability (G t) x v y
    rwa [hx] at h


end QG.Scalar.Measurements.Stations
