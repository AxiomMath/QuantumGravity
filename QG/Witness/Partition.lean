import QG.Witness.Histories

/-! Pull back a record-dependent contraction through one instrument.
For a finite partition use complete positivity on each piece, then
sum the two diagonal masses before applying the norm bound. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Witness
open ScalarModel Recognition

variable {H K : Hilbert} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

private theorem eventCauchy (M : Operation H K) {T : Op K} (ht : ‖T‖ ≤ 1) (u v : H.E) :
    ‖⟪u,M.pull T v⟫_ℂ‖ ≤ Real.sqrt (⟪u,M.pull 1 u⟫_ℂ).re * Real.sqrt (⟪v,M.pull 1 v⟫_ℂ).re ∧
      0 ≤ (⟪u,M.pull 1 u⟫_ℂ).re := by
  obtain ⟨k⟩ := hasKraus M
  let V := stack k.V k.sum k.bound
  have he (B : Op K) : M.pull B = dilatedPull V B := operatorDiag fun w =>
    (k.reading B w).unique (dilatedPair V B w w)
  have hm (w : H.E) : (⟪w,M.pull 1 w⟫_ℂ).re = ‖V w‖ ^ 2 := by
    rw [he]
    change (⟪w,V.adjoint (V w)⟫_ℂ).re = _
    rw [ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hm,hm,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _),he]
  refine ⟨?_,sq_nonneg _⟩
  change ‖⟪u,V.adjoint (amplify k.index T (V v))⟫_ℂ‖ ≤ _
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (((amplify k.index T).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) ((amplifyBound _ _).trans ht))) (norm_nonneg _))

variable [StandardBorelSpace X] [StandardBorelSpace Y]
    (I : Instrument H K X Y) (A : SimpleFunc (X × Y) (Op K))

private theorem partitionMass (x : X) (u : H.E) :
    ∑ T ∈ A.range, (⟪u,(eventOn I (A ⁻¹' {T}) x).pull 1 u⟫_ℂ).re = ‖u‖ ^ 2 := by
  let D := fun T => (fun y => A (x,y)) ⁻¹' {T}
  have hd (T) : MeasurableSet (D T) :=
    measurable_prodMk_left (A.measurableSet_fiber T)
  have hu : ⋃ T ∈ A.range, D T = Set.univ :=
    Set.eq_univ_of_forall fun y => Set.mem_iUnion₂.mpr ⟨A (x,y), A.mem_range_self _, rfl⟩
  have ha : SigmaAdditive (fun E => ⟪u,(I.event x E).pull 1 u⟫_ℂ) := by
    intro E hE hp
    by_cases he : u = 0
    · simp [he]
    simp only [normalizedEntry u he]
    exact (I.countable x E hE hp _ _).mul_left _
  obtain ⟨ν,hν⟩ := ha.measure
  have hs := VectorMeasure.of_biUnion_finset (v := ν) (s := A.range)
    (Set.pairwiseDisjoint_fiber (fun y => A (x,y)) _) (fun T _ => hd T)
  rw [hu, hν _ .univ, I.total, one_apply_eq_self,inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow] at hs
  have he := congrArg Complex.re hs.symm
  simp only [Complex.re_sum, Complex.ofReal_re] at he
  exact (Finset.sum_congr rfl fun T _ => congrArg Complex.re (hν _ (hd T)).symm).trans he

def partitionPull (x : X) := ∑ T ∈ A.range, (eventOn I (A ⁻¹' {T}) x).pull T

theorem partitionMeas (u v : H.E) : Measurable fun x => ⟪u,partitionPull I A x v⟫_ℂ := by
  simp only [partitionPull,sum_apply,inner_sum]
  exact Finset.measurable_fun_sum _ fun T _ => eventOnMeas I (A.measurableSet_fiber T) T u v

theorem partitionBound (hA : ∀ y, ‖A y‖ ≤ 1) (x : X) : ‖partitionPull I A x‖ ≤ 1 := by
  have ht (T) (h : T ∈ A.range) : ‖T‖ ≤ 1 := by
    obtain ⟨y,rfl⟩ := SimpleFunc.mem_range.mp h
    exact hA y
  let M := fun T => eventOn I (A ⁻¹' {T}) x
  let f := fun u T => Real.sqrt (⟪u,(M T).pull 1 u⟫_ℂ).re
  have hs (u : H.E) : Real.sqrt (∑ T ∈ A.range, f u T ^ 2) = ‖u‖ := by
    have hm (T) (hT : T ∈ A.range) : f u T ^ 2 = (⟪u,(M T).pull 1 u⟫_ℂ).re :=
      Real.sq_sqrt (eventCauchy (M T) (ht T hT) u u).2
    rw [Finset.sum_congr rfl hm, partitionMass, Real.sqrt_sq (norm_nonneg _)]
  have h (u v : H.E) : ‖⟪u,partitionPull I A x v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ := by
    rw [partitionPull,sum_apply,inner_sum]
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum (fun T hT => (eventCauchy (M T) (ht T hT) u v).1)).trans
    exact (Real.sum_mul_le_sqrt_mul_sqrt _ (f u) (f v)).trans_eq (by rw [hs,hs])
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  have he := h (partitionPull I A x v) v
  rw [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),_root_.sq] at he
  rcases (norm_nonneg (partitionPull I A x v)).eq_or_lt with hz | hp
  · exact hz.ge.trans (norm_nonneg _)
  exact le_of_mul_le_mul_left he hp

theorem partitionRead (W : Ensemble H X) :
    (∫ y, ((advance W I).state y).read (A y) ∂(advance W I).law) =
      ∫ x, (W.state x).read (partitionPull I A x) ∂W.law := by
  classical
  let V := advance W I
  let D := fun T => A ⁻¹' {T}
  have hd := A.measurableSet_fiber
  have he (y) : (V.state y).read (A y) =
      ∑ T ∈ A.range, (D T).indicator (fun z => (V.state z).read T) y := by
    rw [Finset.sum_eq_single_of_mem (A y) (A.mem_range_self y),
      Set.indicator_of_mem (show y ∈ D (A y) from rfl)]
    intro T _ hT
    exact Set.indicator_of_notMem (show y ∉ D T from Ne.symm hT) _
  have hf (x) : (W.state x).read (partitionPull I A x) =
      ∑ T ∈ A.range, observed W I (D T) T x :=
    map_sum (readFunctional (W.state x)) _ _
  change (∫ y, (V.state y).read (A y) ∂V.law) = _
  simp_rw [he,hf]
  rw [integral_finsetSum _ fun T _ => (V.integrable T).indicator (hd T),
    integral_finsetSum _ fun T _ => observedInt W I (hd T) T]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [integral_indicator (hd T)]
  exact advanceRead W I (hd T) T

end QG.Witness
