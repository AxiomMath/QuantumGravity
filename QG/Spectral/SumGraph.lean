import QG.Spectral.Diagonal

/-! Constant labels on orthogonal Hilbert summands, including arbitrary
multiplicities and coinciding labels. All domain tests are on the
original carrier. -/

noncomputable section
open MeasureTheory
open scoped Classical InnerProductSpace ENNReal
namespace QG.Spectral
open ScalarModel Recognition

variable {H : Hilbert} {X ι : Type} [MeasurableSpace X] {S : Spectral H X}
    {G : ι → Type} [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)]
    {U : H.E ≃ₗᵢ[ℂ] lp G 2} {q : ι → X} {f : X → ℂ}

/-- Include one vector from one summand in the original carrier. -/
def directSumVector (U : H.E ≃ₗᵢ[ℂ] lp G 2) (j : Sigma G) : H.E :=
  U.symm (lp.single 2 j.1 j.2)

theorem directSumInner (U : H.E ≃ₗᵢ[ℂ] lp G 2) (j : Sigma G) (x : H.E) :
    ⟪directSumVector U j, x⟫_ℂ = ⟪j.2, U x j.1⟫_ℂ := by
  rw [← U.inner_map_map, directSumVector, U.apply_symm_apply, lp.inner_single_left]

theorem directSumTotal (U : H.E ≃ₗᵢ[ℂ] lp G 2) : Total (directSumVector U) := by
  rw [totalSpan, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro v hv
  apply U.injective
  rw [map_zero]
  apply lp.ext
  funext i
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [← directSumInner U ⟨i, U v i⟩]
  exact (Submodule.mem_orthogonal _ _).mp hv _ (Submodule.subset_span (Set.mem_range_self _))

private theorem directSumNorm (U : H.E ≃ₗᵢ[ℂ] lp G 2) (v : H.E) :
    HasSum (fun i => ‖U v i‖ ^ 2) (‖v‖ ^ 2) := by
  have hs := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp (U v))
  have ht := lp.norm_rpow_eq_tsum (by norm_num) (U v)
  norm_num [LinearIsometryEquiv.norm_map] at hs ht
  exact ht.symm ▸ hs.hasSum

variable (h : ∀ s : Set X, MeasurableSet s → ∀ (v : H.E) i,
    U (S.P s v) i = if q i ∈ s then U v i else 0)
include h

theorem directSumDiagonal :
    Diagonal S (directSumVector U) (fun j => q j.1) := by
  intro s hs j
  apply U.injective
  apply lp.ext
  funext i
  rw [h s hs, directSumVector, U.apply_symm_apply]
  by_cases he : i = j.1
  · by_cases hj : q j.1 ∈ s <;> simp [he, hj]
  · by_cases hj : q j.1 ∈ s <;> simp [hj, Pi.single_eq_of_ne he]

/-- The law collects the squared sector norms at each label. -/
theorem directSumLaw (v : H.E) :
    S.law v = Measure.sum (fun i => ENNReal.ofReal (‖U v i‖ ^ 2) • Measure.dirac (q i)) := by
  let := S.finite v
  ext s hs
  have hm := directSumNorm U (S.P s v)
  rw [← ENNReal.ofReal_toReal (measure_ne_top (S.law v) s), ← measureReal_def,
    S.mass _ _ hs, ← hm.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)
      hm.summable, Measure.sum_apply _ hs]
  refine tsum_congr fun i => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hs, h s hs]
  by_cases hi : q i ∈ s <;> simp [hi, Set.indicator]

/-- The graph iff includes both the sector equation and square summability,
since w lives on the full Hilbert space. -/
theorem directSumGraph (hf : Measurable f) (v w : H.E) :
    Graph (S.mult f) v w ↔ ∀ i, U w i = f (q i) • U v i := by
  rw [(directSumDiagonal h).graph (directSumTotal U) hf]
  simp only [directSumInner]
  constructor
  · intro he i
    apply ext_inner_left ℂ
    intro z
    rw [inner_smul_right]
    exact he ⟨i, z⟩
  · intro he j
    rw [he, inner_smul_right]

theorem directSumDomain (hf : Measurable f) (v : H.E) :
    v ∈ (S.mult f).domain ↔ Summable fun i => ‖f (q i) • U v i‖ ^ 2 := by
  let d (i : ι) := f (q i) • U v i
  have he : Memℓp d 2 ↔ Summable (fun i => ‖d i‖ ^ 2) := by
    rw [memℓp_gen_iff (by norm_num)]
    norm_num
  rw [graphExists, ← he]
  constructor
  · rintro ⟨w, hw⟩
    have heq : ⇑(U w) = d := funext ((directSumGraph h hf v w).mp hw)
    rw [← heq]
    exact lp.memℓp _
  · intro hd
    refine ⟨U.symm ⟨d, hd⟩, (directSumGraph h hf v _).mpr fun i => ?_⟩
    rw [U.apply_symm_apply]

theorem directSumMoment (hf : Measurable f) {v w : H.E} (hw : Graph (S.mult f) v w) :
    HasSum (fun i => ‖f (q i) • U v i‖ ^ 2) (‖w‖ ^ 2) := by
  simpa only [(directSumGraph h hf v w).mp hw] using directSumNorm U w

theorem directSumCore (hf : Measurable f) :
    IsGraphCore (S.mult f) (Submodule.span ℂ (Set.range (directSumVector U)) : Set H.E) :=
  (directSumDiagonal h).core (directSumTotal U) hf

omit h in
theorem basisLaw (b : HilbertBasis ι ℂ H.E) (q : ι → X) (v : H.E) :
    (basisResolution b q).law v =
      Measure.sum (fun i => ENNReal.ofReal (‖b.repr v i‖ ^ 2) • Measure.dirac (q i)) := by
  refine directSumLaw (U := b.repr) ?_ v
  intro s hs x i
  rw [← boundedInd _ hs, b.repr_apply_apply, b.repr_apply_apply,
    (basisDiagonal b q).boundedCoeff (indBB hs)]
  by_cases hi : q i ∈ s <;> simp [ind, hi]

end QG.Spectral
