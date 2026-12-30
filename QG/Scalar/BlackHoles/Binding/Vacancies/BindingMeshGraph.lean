import QG.Scalar.BlackHoles.Binding.Vacancies.BindingMesh
import QG.Spectral.Core
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Graph transfer through exact matching logarithmic bin cuts. The squared
norm of the error sums over orthogonal destination bins. -/

noncomputable section

open MeasureTheory Set ContinuousLinearMap
open QG.ScalarModel QG.Recognition QG.Spectral
open scoped BigOperators InnerProductSpace
open QG.Canonical.BindingRanges (stripWindow)

namespace QG.Scalar.Binding.BindingMesh

variable {H K : Hilbert}

private theorem bin_measurable (i : ℕ) (k : Fin (count i)) : MeasurableSet (bin i k) :=
  measurableSet_Ico

private def midpoint (i : ℕ) (k : Fin (count i)) : ℝ :=
  (Real.log (endpoint i k) + Real.log (endpoint i (k + 1 : ℕ))) / 2

private theorem dist_midpoint_le {i : ℕ} {k : Fin (count i)} {e : ℝ} (he : e ∈ bin i k) :
    |e - midpoint i k| ≤ Real.exp (-(i : ℝ)) / 2 := by
  have hw := width_le i k
  have hlo := he.1
  have hhi := he.2.le
  dsimp [midpoint] at *
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem bin_subset_strip (i : ℕ) (k : Fin (count i)) : bin i k ⊆ stripWindow i := by
  rw [← bin_cover]
  exact subset_iUnion (bin i) k

private theorem bin_boundedSum (A : Spectrum H) (i : ℕ) (v : H.E)
    (s : Finset (Fin (count i))) :
    IsBoundedBorel (∑ k ∈ s, ind (bin i k)) ∧
      A.bounded (∑ k ∈ s, ind (bin i k)) v = ∑ k ∈ s, A.P (bin i k) v := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hzero : IsBoundedBorel (0 : ℝ → ℂ) := bbConst 0
    refine ⟨hzero, ?_⟩
    apply graphUnique (graphBounded A hzero v)
    change Graph (A.mult (fun _ : ℝ => 0)) v 0
    simpa only [zero_smul] using graphConst A v 0
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    have hb := indBB (bin_measurable i k)
    refine ⟨bbAdd hb ih.1, ?_⟩
    have hadd := graphUnique (graphBounded A (bbAdd hb ih.1) v)
      (graphAdd hb.1 ih.1.1 (graphBounded A hb v) (graphBounded A ih.1 v))
    rwa [boundedInd A (bin_measurable i k), ih.2] at hadd

private theorem sum_bin_ind (i : ℕ) : (∑ k : Fin (count i), ind (bin i k)) = ind (stripWindow i) := by
  ext e
  rw [Finset.sum_apply]
  by_cases he : e ∈ stripWindow i
  · have he' : e ∈ ⋃ k : Fin (count i), bin i k := (bin_cover i).symm ▸ he
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp he'
    rw [Finset.sum_eq_single k]
    · simp [ind, hk, he]
    · intro j _ hj
      have hnj : e ∉ bin i j := fun hj' => Set.disjoint_left.mp (bin_disjoint i hj) hj' hk
      simp [ind, hnj]
    · simp
  · rw [show ind (stripWindow i) e = 0 by simp [ind, he]]
    exact Finset.sum_eq_zero fun k _ => by
      have hnk : e ∉ bin i k := fun hk => he (bin_subset_strip i k hk)
      simp [ind, hnk]

/-- The finite bin projections sum exactly to the assigned half-open strip. -/
theorem sum_bin_projections (A : Spectrum H) (i : ℕ) (v : H.E) :
    (∑ k : Fin (count i), A.P (bin i k) v) = A.P (stripWindow i) v := by
  rw [← (bin_boundedSum A i v Finset.univ).2, sum_bin_ind i,
    boundedInd A (show MeasurableSet (stripWindow i) from measurableSet_Ico)]

/-- Exact bin support transports the entire assigned spectral strip. -/
theorem map_strip (A : Spectrum K) (B : Spectrum H) (V : Between H K) (i : ℕ)
    (preserves : ∀ k : Fin (count i), ∀ u : H.E,
      B.P (bin i k) u = u → A.P (bin i k) (V u) = V u)
    {v : H.E} (hv : B.P (stripWindow i) v = v) :
    A.P (stripWindow i) (V v) = V v := by
  have hcut (k : Fin (count i)) : B.P (bin i k) (B.P (bin i k) v) = B.P (bin i k) v := by
    change (B.P (bin i k) * B.P (bin i k)) v = _
    rw [← B.inter _ _ (bin_measurable i k) (bin_measurable i k), inter_self]
  have hstrip (k : Fin (count i)) : A.P (stripWindow i) (V (B.P (bin i k) v)) =
      V (B.P (bin i k) v) := by
    have hi := A.inter (stripWindow i) (bin i k) measurableSet_Ico (bin_measurable i k)
    rw [inter_eq_right.mpr (bin_subset_strip i k)] at hi
    calc
      _ = A.P (stripWindow i) (A.P (bin i k) (V (B.P (bin i k) v))) :=
        congrArg (A.P (stripWindow i)) (preserves k _ (hcut k)).symm
      _ = A.P (bin i k) (V (B.P (bin i k) v)) :=
        (congrArg (fun T : Op K => T (V (B.P (bin i k) v))) hi).symm
      _ = _ := preserves k _ (hcut k)
  have hsum : (∑ k : Fin (count i), B.P (bin i k) v) = v :=
    (sum_bin_projections B i v).trans hv
  conv_lhs => rw [← hsum, map_sum, map_sum]
  simp only [hstrip, ← map_sum, hsum]

private theorem centered_bin_graph (A : Spectrum H) (i : ℕ) (k : Fin (count i)) {v : H.E}
    (hv : A.P (bin i k) v = v) :
    ∃ w, Graph A.operator v w ∧ A.P (bin i k) w = w ∧
      ‖w - midpoint i k • v‖ ≤ (Real.exp (-(i : ℝ)) / 2) * ‖v‖ := by
  let t := midpoint i k
  let S := bin i k
  let f (e : ℝ) : ℂ := ((e + -t : ℝ) : ℂ)
  have hf : Measurable f := Complex.measurable_ofReal.comp (measurable_id.add measurable_const)
  have hS : MeasurableSet S := bin_measurable i k
  change A.P S v = v at hv
  have hm (e : ℝ) : ‖(f * ind S) e‖ ≤ Real.exp (-(i : ℝ)) / 2 := by
    by_cases he : e ∈ S
    · simpa only [f, Pi.mul_apply, ind, Set.indicator_of_mem he, Pi.one_apply, mul_one,
        Complex.norm_real, Real.norm_eq_abs, ← sub_eq_add_neg] using dist_midpoint_le he
    · simpa only [Pi.mul_apply, ind, Set.indicator_of_notMem he, mul_zero, norm_zero] using
        (show 0 ≤ Real.exp (-(i : ℝ)) / 2 by positivity)
  have hb : IsBoundedBorel (f * ind S) := ⟨hf.mul (indBB hS).1, _, hm⟩
  let y := A.bounded (f * ind S) v
  have hshift : Graph (A.mult f) v y := by
    simpa only [boundedInd A hS, hv] using multOnBounded A hf (indBB hS) hb v
  let w := y + t • v
  have hw : Graph A.operator v w := by
    apply (shiftGraph A (-t) v w).mp
    change Graph (A.mult f) v ((y + t • v) + (-t) • v)
    simpa only [neg_smul, add_neg_cancel_right] using hshift
  refine ⟨w, hw, ?_, ?_⟩
  · have hp : Graph A.operator (A.P S v) (A.P S w) := projectionGraph hS freqMeas hw
    rw [hv] at hp
    exact graphUnique hp hw
  · change ‖y + t • v - t • v‖ ≤ _
    rw [add_sub_cancel_right]
    exact ((A.bounded (f * ind S)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (boundedNorm A hb (by positivity) hm) (norm_nonneg v))

private theorem bin_orthogonalFamily (A : Spectrum H) (i : ℕ) :
    OrthogonalFamily ℂ (fun k : Fin (count i) => (A.P (bin i k)).range)
      (fun k => (A.P (bin i k)).range.subtypeₗᵢ) := by
  apply OrthogonalFamily.of_pairwise
  intro j k hjk
  apply Submodule.isOrtho_iff_inner_eq.mpr
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  change ⟪A.P (bin i j) u, A.P (bin i k) v⟫_ℂ = 0
  rw [← (A.P (bin i j)).adjoint_inner_right,
    show (A.P (bin i j)).adjoint = A.P (bin i j) from (A.symm _ (bin_measurable i j)).star_eq]
  change ⟪u, (A.P (bin i j) * A.P (bin i k)) v⟫_ℂ = 0
  rw [← A.inter _ _ (bin_measurable i j) (bin_measurable i k),
    disjoint_iff_inter_eq_empty.mp (bin_disjoint i hjk), ← boundedInd A MeasurableSet.empty, indEmpty]
  have hz : A.bounded 0 v = 0 := by
    have hb : IsBoundedBorel (0 : ℝ → ℂ) := bbConst 0
    apply graphUnique (graphBounded A hb v)
    change Graph (A.mult (fun _ : ℝ => 0)) v 0
    simpa only [zero_smul] using graphConst A v 0
  rw [hz, inner_zero_right]

/-- On a strip-supported input, exact matching of bins gives both generator
graphs and a defect controlled by the logarithmic width. The factor is
independent of the number of bins. -/
theorem stripGraphComparison (A : Spectrum K) (B : Spectrum H) (V : Between H K) (i : ℕ)
    (preserves : ∀ k : Fin (count i), ∀ u : H.E,
      B.P (bin i k) u = u → A.P (bin i k) (V u) = V u)
    {v : H.E} (hv : B.P (stripWindow i) v = v) :
    ∃ w y, Graph B.operator v w ∧ Graph A.operator (V v) y ∧
      ‖y - V w‖ ≤ Real.exp (-(i : ℝ)) * ‖V‖ * ‖v‖ := by
  let u (k : Fin (count i)) := B.P (bin i k) v
  have hu (k : Fin (count i)) : B.P (bin i k) (u k) = u k := by
    change (B.P (bin i k) * B.P (bin i k)) v = _
    rw [← B.inter _ _ (bin_measurable i k) (bin_measurable i k), inter_self]
  choose w₀ hw₀ hw₀cut hw₀norm using fun k => centered_bin_graph B i k (hu k)
  choose y₀ hy₀ hy₀cut hy₀norm using fun k => centered_bin_graph A i k (preserves k _ (hu k))
  have huSum : (∑ k : Fin (count i), u k) = v := (sum_bin_projections B i v).trans hv
  have hvSum : (∑ k : Fin (count i), V (u k)) = V v := by rw [← map_sum, huSum]
  have hsumGraph {L : Hilbert} (S : Spectrum L)
      (v w : Fin (count i) → L.E) (hg : ∀ k, Graph S.operator (v k) (w k))
      (s : Finset (Fin (count i))) : Graph S.operator (∑ k ∈ s, v k) (∑ k ∈ s, w k) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (graphMem.mpr (S.operator.graph.zero_mem))
    | insert k s hk ih =>
      simpa only [Finset.sum_insert hk] using
        (graphMem.mpr (S.operator.graph.add_mem (graphMem.mp (hg k)) (graphMem.mp ih)))
  have hWB := hsumGraph B u w₀ hw₀ Finset.univ
  have hYA := hsumGraph A (fun k => V (u k)) y₀ hy₀ Finset.univ
  rw [huSum] at hWB
  rw [hvSum] at hYA
  refine ⟨∑ k, w₀ k, ∑ k, y₀ k, hWB, hYA, ?_⟩
  let d (k : Fin (count i)) := y₀ k - V (w₀ k)
  have hd (k : Fin (count i)) : A.P (bin i k) (d k) = d k := by
    simp only [d, map_sub, hy₀cut, preserves k _ (hw₀cut k)]
  have hdBound (k : Fin (count i)) : ‖d k‖ ≤ Real.exp (-(i : ℝ)) * ‖V‖ * ‖u k‖ := by
    let a := Real.exp (-(i : ℝ)) / 2
    let t := midpoint i k
    have hsplit : d k = (y₀ k - t • V (u k)) - V (w₀ k - t • u k) := by
      rw [map_sub, ← Complex.coe_smul t (u k), map_smul, Complex.coe_smul]
      dsimp only [d]
      abel
    rw [hsplit]
    calc
      _ ≤ ‖y₀ k - t • V (u k)‖ + ‖V (w₀ k - t • u k)‖ := norm_sub_le _ _
      _ ≤ a * (‖V‖ * ‖u k‖) + ‖V‖ * (a * ‖u k‖) := add_le_add
        ((hy₀norm k).trans (mul_le_mul_of_nonneg_left (V.le_opNorm _) (by positivity)))
        ((V.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hw₀norm k) (norm_nonneg _)))
      _ = _ := by dsimp [a]; ring
  rw [map_sum, ← Finset.sum_sub_distrib]
  change ‖∑ k, d k‖ ≤ _
  let dBin (k : Fin (count i)) : (A.P (bin i k)).range := ⟨d k, ⟨d k, hd k⟩⟩
  let uBin (k : Fin (count i)) : (B.P (bin i k)).range := ⟨u k, ⟨v, rfl⟩⟩
  have hdSq : ‖∑ k, d k‖ ^ 2 = ∑ k, ‖d k‖ ^ 2 :=
    (bin_orthogonalFamily A i).norm_sum dBin Finset.univ
  have huSq : ‖∑ k, u k‖ ^ 2 = ∑ k, ‖u k‖ ^ 2 :=
    (bin_orthogonalFamily B i).norm_sum uBin Finset.univ
  rw [huSum] at huSq
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [hdSq, mul_pow, huSq, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hdBound k) 2

/-- The transfer estimate with a supplied source generator output. -/
theorem stripGraphTransfer (A : Spectrum K) (B : Spectrum H) (V : Between H K) (i : ℕ)
    (preserves : ∀ k : Fin (count i), ∀ u : H.E,
      B.P (bin i k) u = u → A.P (bin i k) (V u) = V u)
    {v w : H.E} (hv : B.P (stripWindow i) v = v) (hw : Graph B.operator v w) :
    ∃ y, Graph A.operator (V v) y ∧
      ‖y - V w‖ ≤ Real.exp (-(i : ℝ)) * ‖V‖ * ‖v‖ := by
  obtain ⟨w', y, hw', hy, hn⟩ := stripGraphComparison A B V i preserves hv
  exact ⟨y, hy, graphUnique hw' hw ▸ hn⟩

/-- Localize the comparison to the strip projection and regard its graph
error as a bounded operator on the whole input space. Its output stays in
the matching destination strip. -/
theorem stripGraphDefect (A : Spectrum K) (B : Spectrum H) (V : Between H K) (i : ℕ)
    (preserves : ∀ k : Fin (count i), ∀ u : H.E,
      B.P (bin i k) u = u → A.P (bin i k) (V u) = V u) :
    ∃ D : Between H K, ‖D‖ ≤ Real.exp (-(i : ℝ)) * ‖V‖ ∧
      (∀ v, A.P (stripWindow i) (D v) = D v) ∧
      ∀ v w, Graph B.operator v w →
        Graph A.operator (V (B.P (stripWindow i) v)) (V (B.P (stripWindow i) w) + D v) := by
  let S := stripWindow i
  let P := B.P S
  let U := V.comp P
  have hS : MeasurableSet S := measurableSet_Ico
  have hP (v : H.E) : P (P v) = P v := by
    change (B.P S * B.P S) v = _
    rw [← B.inter _ _ hS hS, inter_self]
  have hboth (v : H.E) := stripGraphComparison A B V i preserves (hP v)
  have hdomB (v : H.E) : P v ∈ B.operator.domain :=
    (hboth v).choose_spec.choose_spec.1.choose
  have hdomA (v : H.E) : U v ∈ A.operator.domain :=
    (hboth v).choose_spec.choose_spec.2.1.choose
  let F : H.E →ₗ[ℂ] H.E := B.operator.toFun.comp (P.toLinearMap.codRestrict _ hdomB)
  let G : H.E →ₗ[ℂ] K.E := A.operator.toFun.comp (U.toLinearMap.codRestrict _ hdomA)
  have hF (v : H.E) : Graph B.operator (P v) (F v) := ⟨hdomB v, rfl⟩
  have hG (v : H.E) : Graph A.operator (U v) (G v) := ⟨hdomA v, rfl⟩
  let delta := G - V.toLinearMap.comp F
  have hnorm (v : H.E) : ‖delta v‖ ≤ (Real.exp (-(i : ℝ)) * ‖V‖) * ‖v‖ := by
    obtain ⟨y, hy, hb⟩ := stripGraphTransfer A B V i preserves (hP v) (hF v)
    change ‖G v - V (F v)‖ ≤ _
    rw [graphUnique (hG v) hy]
    exact hb.trans (mul_le_mul_of_nonneg_left ((fromSpectral B).toEvents.contract hS v) (by positivity))
  let D := delta.mkContinuous (Real.exp (-(i : ℝ)) * ‖V‖) hnorm
  refine ⟨D, opNorm_le_bound D (by positivity) hnorm, fun v => ?_, fun v w hw => ?_⟩
  · have hFp : Graph B.operator (P v) (P (F v)) := by
      simpa only [hP] using (show Graph B.operator (P (P v)) (P (F v)) from projectionGraph hS freqMeas (hF v))
    have hUp : A.P S (U v) = U v := map_strip A B V i preserves (hP v)
    have hGp : Graph A.operator (U v) (A.P S (G v)) := by
      simpa only [hUp] using (show Graph A.operator (A.P S (U v)) (A.P S (G v)) from
        projectionGraph hS freqMeas (hG v))
    change A.P S (G v - V (F v)) = G v - V (F v)
    rw [map_sub, graphUnique hGp (hG v), map_strip A B V i preserves (graphUnique hFp (hF v))]
  · have hFw : Graph B.operator (P v) (P w) := projectionGraph hS freqMeas hw
    change Graph A.operator (U v) (V (P w) + (G v - V (F v)))
    rw [graphUnique (hF v) hFw, show V (P w) + (G v - V (P w)) = G v by abel]
    exact hG v

end QG.Scalar.Binding.BindingMesh
