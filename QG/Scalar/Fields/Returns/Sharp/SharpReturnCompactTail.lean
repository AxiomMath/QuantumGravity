import QG.Scalar.Fields.Returns.Sharp.SharpReturnPhysicalCountTail

/-! A common compact vacuum orbit controls the count tails whenever the
actual incident rows have the same local count law as that orbit. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson

variable {H : Hilbert}

private theorem spectral_tail_exists (A : Spectrum H) (v : H.E)
    {ε : ℝ} (hε : 0 < ε) : ∃ M : ℕ, ‖A.P (Ioi (M:ℝ)) v‖ < ε := by
  let ν := A.law v
  let := A.finite v
  have ht := tendsto_measure_iInter_atTop (μ := ν) (s := fun M : ℕ => Ioi (M:ℝ))
    (fun _ => measurableSet_Ioi.nullMeasurableSet)
    (fun i j hij => Ioi_subset_Ioi (Nat.cast_le.mpr hij))
    ⟨0, measure_ne_top _ _⟩
  have hempty : (⋂ M : ℕ, Ioi (M:ℝ)) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨M,hM⟩ := exists_nat_gt t
    exact hM.not_gt (mem_iInter.mp ht M)
  rw [hempty, measure_empty] at ht
  have hreal : Tendsto (fun M : ℕ => ν.real (Ioi (M:ℝ))) atTop (𝓝 0) := by
    simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  obtain ⟨M,hM⟩ := (hreal.eventually_lt_const (sq_pos_of_pos hε)).exists
  refine ⟨M, (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ?_⟩
  rwa [← A.mass _ _ measurableSet_Ioi]

/-- Every compact set of vectors has uniformly small spectral tails at
a common finite threshold. -/
theorem sharpReturn_compact_spectral_tail (A : Spectrum H) {K : Set H.E}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ u ∈ K, ‖A.P (Ioi (M:ℝ)) u‖ < ε := by
  let U (M : ℕ) : Set H.E := {u | ‖A.P (Ioi (M:ℝ)) u‖ < ε}
  have hU (M : ℕ) : IsOpen (U M) :=
    isOpen_lt (A.P (Ioi (M:ℝ))).continuous.norm continuous_const
  have hcover : K ⊆ ⋃ M, U M := fun u _ =>
    mem_iUnion.mpr (spectral_tail_exists A u hε)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU hcover
  refine ⟨s.sup id, fun u hu => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hu)
  obtain ⟨his, hiu⟩ := mem_iUnion.mp hi
  let := A.finite u
  have hset : Ioi ((s.sup id : ℕ) : ℝ) ⊆ Ioi (i:ℝ) :=
    Ioi_subset_Ioi (Nat.cast_le.mpr (Finset.le_sup (f := id) his))
  have hle : ‖A.P (Ioi ((s.sup id : ℕ) : ℝ)) u‖ ≤ ‖A.P (Ioi (i:ℝ)) u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [← A.mass _ _ measurableSet_Ioi]
    exact measureReal_mono hset
  exact hle.trans_lt hiu

/-- A common local count law on a compact reference orbit gives a finite
annular count test without any local number moment assumption. -/
theorem sharpReturn_boundedBand_lower_of_compact_law
    (S : Sectors H) {V : Set Space3} (hV : MeasurableSet V)
    {I : Set ℝ} (hI : IsCompact I) (u₀ : ℝ → H.E) (hcont : ContinuousOn u₀ I)
    {ι : Type*} (u : ℝ → ι → H.E) {μ : ℝ} (hμ : 0 < μ)
    (hNonvacuum : ∀ t ∈ I, ∀ i, μ ≤ ‖u t i-(sharpOffBand S V).starProjection (u t i)‖)
    (hLaw : ∀ t ∈ I, ∀ i,
      ((sharpBandCount V hV).spectral S).law (u t i) =
        ((sharpBandCount V hV).spectral S).law (u₀ t)) :
    ∃ M : ℕ, ∀ t ∈ I, ∀ i,
      μ/2 ≤ ‖((sharpBandCount V hV).spectral S).P (Ioc 0 (M:ℝ)) (u t i)‖ := by
  let A := (sharpBandCount V hV).spectral S
  obtain ⟨M, hM⟩ := sharpReturn_compact_spectral_tail A (hI.image_of_continuousOn hcont)
    (half_pos hμ)
  refine ⟨M, fun t ht i => ?_⟩
  have htail : ‖A.P (Ioi (M:ℝ)) (u t i)‖ < μ/2 := by
    have hnorm : ‖A.P (Ioi (M:ℝ)) (u t i)‖ = ‖A.P (Ioi (M:ℝ)) (u₀ t)‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp only [← A.mass _ _ measurableSet_Ioi]
      exact congrArg (fun ν : Measure ℝ => ν.real (Ioi (M:ℝ))) (hLaw t ht i)
    rw [hnorm]
    exact hM _ (mem_image_of_mem _ ht)
  have hnv := hNonvacuum t ht i
  rw [sharpBandCount_nonvacuum_split S hV M (u t i)] at hnv
  linarith only [hnv, norm_add_le (A.P (Ioc 0 (M:ℝ)) (u t i)) (A.P (Ioi (M:ℝ)) (u t i)), htail]

end QG.Scalar.Fields
