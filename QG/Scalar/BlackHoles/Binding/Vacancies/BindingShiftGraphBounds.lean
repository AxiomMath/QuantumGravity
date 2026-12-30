import QG.Scalar.BlackHoles.Binding.Vacancies.Shift
import QG.Spectral.Core

/-! Two-sided graph bounds for a unilateral shift whose copies of each label
lie in one bounded energy band. Graph estimates sum over labels only. -/

noncomputable section

open ContinuousLinearMap Filter Set MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Binding.BindingShiftGraphBounds

open private sourceSum coordinates coordinate_eq total mem_complement_iff graph_sum
  from QG.Scalar.BlackHoles.Binding.Vacancies.Shift

variable {H : Hilbert} {ι : Type} (D : ShiftLevels H ι)

/-- The closure of the sum of all depths of a single chain label. -/
def labelSpace (i : ι) : Submodule ℂ H.E :=
  (⨆ j : ℕ, (D.level j i).range).topologicalClosure

private instance labelComplete (i : ι) : CompleteSpace (labelSpace D i) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The orthogonal projection to the entire depth sum of one label. -/
def labelProjection (i : ι) : Op H := (labelSpace D i).starProjection

private theorem level_le_label (j : ℕ) (i : ι) : (D.level j i).range ≤ labelSpace D i :=
  (le_iSup (fun j : ℕ => (D.level j i).range) j).trans (Submodule.le_topologicalClosure _)

private theorem project_label (i : ι) (v : H.E) : labelProjection D i v ∈ labelSpace D i :=
  ((labelSpace D i).orthogonalProjectionOnto v).property

private theorem depth_map_zero_of_ne (i : ι) {j k : ℕ} (h : j ≠ k) (v : H.E) :
    D.level j i (D.level k i v) = 0 :=
  DFunLike.congr_fun (D.apart (fun he => h (congrArg Prod.fst he) : (j, i) ≠ (k, i))) v

/-- The depths of a single label converge unconditionally to its projection. -/
theorem sum_depths (i : ι) (v : H.E) : HasSum (fun j => D.level j i v) (labelProjection D i v) := by
  have hs := (sourceSum D v).summable.comp_injective
    (show Function.Injective (fun j : ℕ => some (j, i)) from fun _ _ h => by simpa using h)
  have hs' : Summable (fun j => D.level j i v) :=
    hs.congr (fun j => coordinate_eq D v (j, i))
  let w := ∑' j, D.level j i v
  have hw : HasSum (fun j => D.level j i v) w := hs'.hasSum
  have hwmem : w ∈ labelSpace D i := by
    apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hw
    exact Eventually.of_forall fun s => (labelSpace D i).sum_mem
      fun j _ => level_le_label D j i ⟨v, rfl⟩
  have hcomp : v - w ∈ (labelSpace D i)ᗮ := by
    rw [labelSpace, Submodule.orthogonal_closure, ← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro j
    have hlevel : IsStarProjection (D.level j i) := ⟨(D.projection j i).2, (D.projection j i).1⟩
    obtain ⟨_, hproj⟩ := isStarProjection_iff_eq_starProjection_range.mp hlevel
    rw [← Submodule.starProjection_apply_eq_zero_iff, ← hproj, map_sub]
    apply sub_eq_zero.mpr
    symm
    have hmap := hw.mapL (D.level j i)
    have hsingle : HasSum (fun k => D.level j i (D.level k i v)) (D.level j i (D.level j i v)) :=
      hasSum_single j fun k hk => depth_map_zero_of_ne D i hk.symm v
    exact (hmap.unique hsingle).trans (DFunLike.congr_fun hlevel.isIdempotentElem v)
  have he : labelProjection D i v = w := Submodule.eq_starProjection_of_mem_orthogonal hwmem hcomp
  rwa [he]

private theorem labelSpace_le_of_depths (i : ι) (K : Submodule ℂ H.E) (hK : IsClosed (K : Set H.E))
    (hdepth : ∀ j v, D.level j i v ∈ K) : labelSpace D i ≤ K :=
  Submodule.topologicalClosure_minimal _ (iSup_le fun j _ ⟨v, hv⟩ => hv ▸ hdepth j v) hK

private theorem label_preserved (T : Op H) (i : ι)
    (hdepth : ∀ j v, T (D.level j i v) ∈ labelSpace D i) :
    ∀ w ∈ labelSpace D i, T w ∈ labelSpace D i := by
  let K := (labelSpace D i).comap T.toLinearMap
  have hK : IsClosed (K : Set H.E) := (Submodule.isClosed_topologicalClosure _).preimage T.continuous
  exact fun _ hw => labelSpace_le_of_depths D i K hK hdepth hw

private theorem localized_correction_sum (T : Op H)
    (outside : ∀ v, (∀ j i, D.level j i v = 0) → T v = v) (v : H.E) :
    HasSum (fun i => (T - 1 : Op H) (labelProjection D i v)) ((T - 1 : Op H) v) := by
  let R : Op H := T - 1
  have hs := (sourceSum D v).mapL R
  have hsome : HasSum (fun p : ℕ × ι => R (D.level p.1 p.2 v)) (R v) := by
    have h := (Option.some_injective _).hasSum_iff (f := fun p => R ((coordinates D v p).val))
      (a := R v) ?_
    · exact (h.mpr hs).congr_fun fun p => congrArg R (coordinate_eq D v p).symm
    · rintro (none | p) hp
      · let z := (coordinates D v none).val
        have hz : z ∈ (total D)ᗮ := (coordinates D v none).property
        change R z = 0
        change T z - z = 0
        rw [outside z ((mem_complement_iff D z).mp hz), sub_self]
      · exact (hp ⟨p, rfl⟩).elim
  have hswap := (Equiv.prodComm ι ℕ).hasSum_iff.mpr hsome
  exact hswap.prod_fiberwise fun i => (sum_depths D i v).mapL R

private theorem bandProjection_label (S : Spectrum H) {l u : ℝ} (i : ι)
    (hdepth : ∀ j v, S.P (Icc l u) (D.level j i v) = D.level j i v) :
    ∀ w ∈ labelSpace D i, S.P (Icc l u) w = w := by
  let K := (S.P (Icc l u) - 1 : Op H).ker
  have hK : IsClosed (K : Set H.E) := (S.P (Icc l u) - 1 : Op H).isClosed_ker
  have h : labelSpace D i ≤ K := labelSpace_le_of_depths D i K hK fun j v =>
    sub_eq_zero.mpr (hdepth j v)
  exact fun _ hw => sub_eq_zero.mp (h hw)

private theorem labelProjection_cut (S : Spectrum H) {l u : ℝ} (i : ι)
    (hdepth : ∀ j v, S.P (Icc l u) (D.level j i v) = D.level j i v) (v : H.E) :
    labelProjection D i (S.P (Icc l u) v) = labelProjection D i v := by
  have hf : S.P (Icc l u) * labelProjection D i = labelProjection D i := by
    ext w
    exact bandProjection_label D S i hdepth _ (project_label D i w)
  have hP : IsSelfAdjoint (labelProjection D i) := isSelfAdjoint_starProjection _
  have he := congrArg star hf
  rw [star_mul, hP.star_eq, (S.symm _ measurableSet_Icc).star_eq] at he
  exact DFunLike.congr_fun he v

private theorem power_on_band (S : Spectrum H) {p l u : ℝ} (hp : 0 ≤ p) (hl : 0 ≤ l)
    (hlu : l ≤ u) {v : H.E} (hv : S.P (Icc l u) v = v) :
    ∃ w, Graph (S.power p) v w ∧ ‖w‖ ≤ (1 + u)^p * ‖v‖ := by
  let B := Icc l u
  have hB : MeasurableSet B := measurableSet_Icc
  let f := powerSymbol p * ind B
  have hb (e : ℝ) : ‖f e‖ ≤ (1 + u)^p := by
    by_cases he : e ∈ B
    · have he0 := hl.trans he.1
      simp only [f, Pi.mul_apply, powerSymbol, ind, indicator_of_mem he, Pi.one_apply,
        mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ 1 + e) p)]
      exact Real.rpow_le_rpow (by linarith) (add_le_add_right he.2 _) hp
    · simp only [f, Pi.mul_apply, ind, indicator_of_notMem he, mul_zero, norm_zero]
      exact Real.rpow_nonneg (by linarith) _
  have hf : IsBoundedBorel f := ⟨(powerMeas p).mul (indBB hB).1, _, hb⟩
  refine ⟨S.bounded f v, ?_, ?_⟩
  · change S.P B v = v at hv
    change Graph (S.mult (powerSymbol p)) v (S.bounded (powerSymbol p * ind B) v)
    simpa only [boundedInd S hB, hv] using multOnBounded S (powerMeas p) (indBB hB) hf v
  · exact ((S.bounded f).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (boundedNorm S hf (Real.rpow_nonneg (by linarith) _) hb) (norm_nonneg _))

private theorem cut_norm_le (S : Spectrum H) {q l u : ℝ} (hq : 0 ≤ q) (hl : 0 ≤ l)
    {v w : H.E} (hw : Graph (S.power q) v w) :
    ‖S.P (Icc l u) v‖ ≤ (1 + l)^(-q) * ‖w‖ := by
  let B := Icc l u
  have hB : MeasurableSet B := measurableSet_Icc
  have hb (e : ℝ) : ‖ind B e‖ ≤ (1 + l)^(-q) * ‖powerSymbol q e‖ := by
    by_cases he : e ∈ B
    · have h₁ : 0 < 1 + l := by linarith
      have he₁ : 0 ≤ 1 + e := by linarith [he.1]
      simp only [ind, indicator_of_mem he, Pi.one_apply, norm_one, powerSymbol, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg he₁ q), Real.rpow_neg h₁.le, inv_mul_eq_div]
      exact (one_le_div (Real.rpow_pos_of_pos h₁ q)).mpr
        (Real.rpow_le_rpow h₁.le (add_le_add_right he.1 _) hq)
    · simp only [ind, indicator_of_notMem he, norm_zero]
      positivity
  obtain ⟨z, hz, hn⟩ := graphOfDomination (indBB hB).1 (powerMeas q) hw
    (Real.rpow_nonneg (by positivity) _) (Eventually.of_forall hb)
  have he := graphUnique hz (graphBounded S (indBB hB) v)
  rw [boundedInd S hB] at he
  rwa [he] at hn

/-- The weight for transporting a localized correction from input order `q` to output order `p`. -/
def bandWeight (l u p q : ℝ) : ℝ := (1 + u)^p * (1 + l)^(-q)

/-- A contractive operator that preserves each label space and fixes the excluded
complement has a graph bound from summable label-band weights. -/
theorem graphBound_of_labelBands (T : Op H) (contract : ∀ v, ‖T v‖ ≤ ‖v‖)
    (outside : ∀ v, (∀ j i, D.level j i v = 0) → T v = v)
    (preserves : ∀ j i v, T (D.level j i v) ∈ labelSpace D i)
    (S : Spectrum H) (hS : S.nonnegative) (l u : ι → ℝ)
    (hl : ∀ i, 0 ≤ l i) (hlu : ∀ i, l i ≤ u i)
    (support : ∀ i j v, S.P (Icc (l i) (u i)) (D.level j i v) = D.level j i v)
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (weight : Summable fun i => bandWeight (l i) (u i) p q)
    {v w : H.E} (hw : Graph (S.power q) v w) :
    S.graphBound p (T v) ((1 + 2 * ∑' i, bandWeight (l i) (u i) p q) * ‖w‖) := by
  let R : Op H := T - 1
  let a (i : ι) := bandWeight (l i) (u i) p q
  let f (i : ι) := R (labelProjection D i v)
  have hR (i : ι) : f i ∈ labelSpace D i := by
    change T (labelProjection D i v) - labelProjection D i v ∈ labelSpace D i
    exact (labelSpace D i).sub_mem (label_preserved D T i (fun j w => preserves j i w)
      _ (project_label D i v)) (project_label D i v)
  have hnorm (i : ι) : ‖labelProjection D i v‖ ≤ (1 + l i)^(-q) * ‖w‖ := by
    rw [← labelProjection_cut D S i (support i) v]
    have hP : IsStarProjection (labelProjection D i) := isStarProjection_starProjection
    calc
      _ ≤ ‖labelProjection D i‖ * ‖S.P (Icc (l i) (u i)) v‖ := (labelProjection D i).le_opNorm _
      _ ≤ ‖S.P (Icc (l i) (u i)) v‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hP.norm_le (norm_nonneg _)
      _ ≤ _ := cut_norm_le S (hp.trans hpq) (hl i) hw
  have hc (i : ι) : ‖f i‖ ≤ 2 * ((1 + l i)^(-q) * ‖w‖) := by
    change ‖T (labelProjection D i v) - labelProjection D i v‖ ≤ _
    calc
      _ ≤ ‖T (labelProjection D i v)‖ + ‖labelProjection D i v‖ := norm_sub_le _ _
      _ ≤ (1 + l i)^(-q) * ‖w‖ + (1 + l i)^(-q) * ‖w‖ :=
        add_le_add ((contract _).trans (hnorm i)) (hnorm i)
      _ = _ := by ring
  have hg (i : ι) := power_on_band S hp (hl i) (hlu i)
    (bandProjection_label D S i (support i) _ (hR i))
  choose z hz hzn using hg
  have hle (i : ι) : ‖z i‖ ≤ (2 * a i) * ‖w‖ := by
    calc
      _ ≤ (1 + u i)^p * ‖f i‖ := hzn i
      _ ≤ (1 + u i)^p * (2 * ((1 + l i)^(-q) * ‖w‖)) :=
        mul_le_mul_of_nonneg_left (hc i) (Real.rpow_nonneg (by linarith [hl i, hlu i]) _)
      _ = _ := by unfold a bandWeight; ring
  have hmajorant : Summable (fun i => (2 * a i) * ‖w‖) := (weight.mul_left 2).mul_right _
  have hsumZ : Summable z := hmajorant.of_norm_bounded hle
  have hsumNorm : Summable (fun i => ‖z i‖) :=
    hmajorant.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  have hclosed : IsClosed {y : H.E × H.E | Graph (S.power p) y.1 y.2} := by
    rw [show {y : H.E × H.E | Graph (S.power p) y.1 y.2} = (S.power p).graph by
      ext y
      exact graphMem]
    exact powerClosed S p
  have hcorr : Graph (S.power p) (R v) (∑' i, z i) :=
    graph_sum hclosed (localized_correction_sum D T outside v) hsumZ.hasSum hz
  obtain ⟨w₀, hw₀, h₀⟩ := powerMono hS hpq hw
  have hsum : Graph (S.power p) (v + R v) (w₀ + ∑' i, z i) :=
    graphMem.mpr ((S.power p).graph.add_mem (graphMem.mp hw₀) (graphMem.mp hcorr))
  have he : v + R v = T v := by change v + (T v - v) = T v; abel
  rw [he] at hsum
  refine ⟨_, hsum, (norm_add_le _ _).trans ?_⟩
  calc
    _ ≤ ‖w‖ + ∑' i, ‖z i‖ := add_le_add h₀ (norm_tsum_le_tsum_norm hsumNorm)
    _ ≤ ‖w‖ + ∑' i, (2 * a i) * ‖w‖ := add_le_add le_rfl
      (hsumNorm.tsum_le_tsum hle hmajorant)
    _ = _ := by rw [tsum_mul_right, tsum_mul_left]; unfold a; ring

private theorem shift_preserves (j : ℕ) (i : ι) (v : H.E) :
    D.shift (D.level j i v) ∈ labelSpace D i := by
  let z : (D.level j i).toLinearMap.range := ⟨D.level j i v, ⟨v, rfl⟩⟩
  change D.shift z.val ∈ labelSpace D i
  rw [D.shift_successor]
  exact level_le_label D (j + 1) i (D.successor j i z).property

private theorem adjoint_preserves (j : ℕ) (i : ι) (v : H.E) :
    D.shift.toContinuousLinearMap.adjoint (D.level j i v) ∈ labelSpace D i := by
  cases j with
  | zero =>
    let z : (D.level 0 i).toLinearMap.range := ⟨D.level 0 i v, ⟨v, rfl⟩⟩
    change D.shift.toContinuousLinearMap.adjoint z.val ∈ labelSpace D i
    rw [D.adjoint_head]
    exact (labelSpace D i).zero_mem
  | succ j =>
    let z : (D.level (j + 1) i).toLinearMap.range := ⟨D.level (j + 1) i v, ⟨v, rfl⟩⟩
    change D.shift.toContinuousLinearMap.adjoint z.val ∈ labelSpace D i
    rw [D.adjoint_successor]
    exact level_le_label D j i ((D.successor j i).symm z).property

/-- One uniform pair of bounds for the shift and its adjoint, assuming only
whole-label spectral support and summability of the weighted band ratio. -/
theorem twoSided_of_summable (S : Spectrum H) (hS : S.nonnegative) (l u : ι → ℝ)
    (hl : ∀ i, 0 ≤ l i) (hlu : ∀ i, l i ≤ u i)
    (support : ∀ i j v, S.P (Icc (l i) (u i)) (D.level j i v) = D.level j i v)
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (weight : Summable fun i => bandWeight (l i) (u i) p q)
    {v w : H.E} (hw : Graph (S.power q) v w) :
    let C := 1 + 2 * ∑' i, bandWeight (l i) (u i) p q
    S.graphBound p (D.shift v) (C * ‖w‖) ∧
      S.graphBound p (D.shift.toContinuousLinearMap.adjoint v) (C * ‖w‖) := by
  have hF (v : H.E) : ‖D.shift.toContinuousLinearMap v‖ ≤ ‖v‖ := D.shift.norm_map v |>.le
  have hA (v : H.E) : ‖D.shift.toContinuousLinearMap.adjoint v‖ ≤ ‖v‖ := by
    have hbound : ‖D.shift.toContinuousLinearMap‖ ≤ 1 :=
      opNorm_le_bound _ zero_le_one fun v => by simpa only [one_mul] using hF v
    calc
      _ ≤ ‖D.shift.toContinuousLinearMap.adjoint‖ * ‖v‖ := le_opNorm _ _
      _ ≤ ‖v‖ := by
        rw [ContinuousLinearMap.adjoint.norm_map]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hbound (norm_nonneg v)
  exact ⟨graphBound_of_labelBands D _ hF D.shift_identityOutside (shift_preserves D)
      S hS l u hl hlu support hp hpq weight hw,
    graphBound_of_labelBands D _ hA D.adjoint_identityOutside (adjoint_preserves D)
      S hS l u hl hlu support hp hpq weight hw⟩

/-- A polynomial comparison of band endpoints and one summable inverse weight
give the two ordinary-energy graph-control estimates at every positive order. -/
theorem twoSided_of_polynomial_bands (S : Spectrum H) (hS : S.nonnegative) (l u : ι → ℝ)
    (hl : ∀ i, 0 ≤ l i) (hlu : ∀ i, l i ≤ u i)
    (support : ∀ i j v, S.P (Icc (l i) (u i)) (D.level j i v) = D.level j i v)
    {M r k : ℝ} (hM : 0 < M)
    (upper : ∀ i, 1 + u i ≤ M * (1 + l i)^r)
    (inverse : Summable fun i => (1 + l i)^(-k)) :
    ∀ p ≥ (0 : ℝ), ∃ q ≥ (0 : ℝ), ∃ C > (0 : ℝ), ∀ v : (S.power q).domain,
      S.graphBound p (D.shift v) (C * ‖S.power q v‖) ∧
        S.graphBound p (D.shift.toContinuousLinearMap.adjoint v) (C * ‖S.power q v‖) := by
  intro p hp
  let q := max p (r * p + k)
  have hpq : p ≤ q := le_max_left _ _
  have hnonneg (i : ι) : 0 ≤ bandWeight (l i) (u i) p q :=
    mul_nonneg (Real.rpow_nonneg (by linarith [hl i, hlu i]) _) (Real.rpow_nonneg (by linarith [hl i]) _)
  have hb (i : ι) : bandWeight (l i) (u i) p q ≤ M^p * (1 + l i)^(-k) := by
    have hl' : 0 < 1 + l i := by linarith [hl i]
    have hle : r * p + k ≤ q := le_max_right _ _
    have h₁ : 1 ≤ 1 + l i := by linarith [hl i]
    calc
      _ ≤ (M * (1 + l i)^r)^p * (1 + l i)^(-q) := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by linarith [hl i, hlu i]) (upper i) hp) (Real.rpow_nonneg hl'.le _)
      _ = M^p * (1 + l i)^(r*p-q) := by
        rw [Real.mul_rpow hM.le (Real.rpow_nonneg hl'.le _), ← Real.rpow_mul hl'.le,
          mul_assoc, ← Real.rpow_add hl']; congr 2
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h₁ (by linarith))
        (Real.rpow_nonneg hM.le _)
  have hsum := (inverse.mul_left (M^p)).of_nonneg_of_le hnonneg hb
  have hsum0 : 0 ≤ ∑' i, bandWeight (l i) (u i) p q := tsum_nonneg hnonneg
  refine ⟨q, hp.trans hpq, 1 + 2 * ∑' i, bandWeight (l i) (u i) p q, by linarith, ?_⟩
  intro v
  exact twoSided_of_summable D S hS l u hl hlu support hp hpq hsum ⟨v.property, rfl⟩

end QG.Scalar.Binding.BindingShiftGraphBounds
