import QG.Scalar.Fields.Flight.Instruments.FlightCompactOperators

/-! Finite unions and bounded scalar multiples of strongly precompact operators. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

private theorem compactOperators_subseq_of_frequently {H : Hilbert} {D : Set (Op H)}
    (h : FlightCompactOperators D) {f : ℕ → Op H}
    (hf : ∃ᶠ n in atTop, f n ∈ D) :
    ∃ A : Op H, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ v, Tendsto (fun n => f (σ n) v) atTop (𝓝 (A v)) := by
  obtain ⟨ρ, hρ, hMem⟩ := extraction_of_frequently_atTop hf
  obtain ⟨A, σ, hσ, hStrong⟩ := h.2 (f ∘ ρ) hMem
  exact ⟨A, ρ ∘ σ, hρ.comp hσ, hStrong⟩

theorem FlightCompactOperators.union {H : Hilbert} {D E : Set (Op H)}
    (hD : FlightCompactOperators D) (hE : FlightCompactOperators E) :
    FlightCompactOperators (D ∪ E) := by
  obtain ⟨M, hM₀, hM⟩ := hD.1
  obtain ⟨N, _, hN⟩ := hE.1
  refine ⟨⟨max M N, hM₀.trans (le_max_left _ _), ?_⟩, ?_⟩
  · intro A hA
    have hMem : A ∈ D ∨ A ∈ E := hA
    rcases hMem with hA | hA
    · exact (hM A hA).trans (le_max_left _ _)
    · exact (hN A hA).trans (le_max_right _ _)
  · intro f hf
    have hFreq : ∃ᶠ n in atTop, f n ∈ D ∨ f n ∈ E := Frequently.of_forall hf
    rcases frequently_or_distrib.mp hFreq with hFreq | hFreq
    · exact compactOperators_subseq_of_frequently hD hFreq
    · exact compactOperators_subseq_of_frequently hE hFreq

theorem FlightCompactOperators.iUnion {H : Hilbert} {ι : Type} [Finite ι]
    {D : ι → Set (Op H)} (h : ∀ i, FlightCompactOperators (D i)) :
    FlightCompactOperators (⋃ i, D i) := by
  choose M hM using fun i => (h i).1
  obtain ⟨R, hR⟩ := Finite.bddAbove_range M
  refine ⟨⟨max 0 R, le_max_left _ _, ?_⟩, ?_⟩
  · intro A hA
    obtain ⟨i, hi⟩ := mem_iUnion.mp hA
    exact ((hM i).2 A hi).trans ((hR (mem_range_self i)).trans (le_max_right _ _))
  · intro f hf
    have hFreq : ∃ᶠ n in atTop, ∃ i, f n ∈ D i :=
      Frequently.of_forall fun n => mem_iUnion.mp (hf n)
    obtain ⟨i, hi⟩ := frequently_exists.mp hFreq
    exact compactOperators_subseq_of_frequently (h i) hi

theorem FlightCompactOperators.coefficients {H : Hilbert} {D : Set (Op H)}
    (h : FlightCompactOperators D) (R : ℝ) :
    FlightCompactOperators (insert 0 {X | ∃ A ∈ D, ∃ z : ℂ, ‖z‖ ≤ R ∧ X = z • A}) := by
  let E : Set (Op H) := {X | ∃ A ∈ D, ∃ z : ℂ, ‖z‖ ≤ R ∧ X = z • A}
  have hScaled : FlightCompactOperators E := by
    obtain ⟨M, hM₀, hM⟩ := h.1
    refine ⟨⟨max 0 R * M, mul_nonneg (le_max_left _ _) hM₀, ?_⟩, ?_⟩
    · rintro X ⟨A, hA, z, hz, rfl⟩
      rw [norm_smul]
      exact mul_le_mul (hz.trans (le_max_right _ _)) (hM A hA) (norm_nonneg _) (le_max_left _ _)
    · intro f hf
      choose A hA z hz hEq using hf
      obtain ⟨B, σ, hσ, hStrong⟩ := h.2 A hA
      have hBall (n : ℕ) : z (σ n) ∈ Metric.closedBall (0 : ℂ) R := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hz (σ n)
      obtain ⟨c, _, τ, hτ, hLimit⟩ := (isCompact_closedBall (0 : ℂ) R).tendsto_subseq hBall
      let ρ := σ ∘ τ
      refine ⟨c • B, ρ, hσ.comp hτ, fun v => ?_⟩
      have hProduct : Tendsto (fun n => (z (ρ n) • A (ρ n)) v) atTop (𝓝 ((c • B) v)) := by
        change Tendsto (fun n => z (ρ n) • A (ρ n) v) atTop (𝓝 (c • B v))
        have hzLimit : Tendsto (fun n => z (ρ n)) atTop (𝓝 c) := hLimit
        exact hzLimit.smul ((hStrong v).comp hτ.tendsto_atTop)
      exact hProduct.congr fun n => congrArg (fun X : Op H => X v) (hEq (ρ n)).symm
  have hZero : FlightCompactOperators ({0} : Set (Op H)) := by
    refine ⟨⟨0, le_rfl, ?_⟩, ?_⟩
    · intro X hX
      rw [mem_singleton_iff.mp hX, norm_zero]
    · intro f hf
      refine ⟨0, id, strictMono_id, fun v => ?_⟩
      have hConst : Tendsto (fun _ : ℕ => (0 : Op H) v) atTop (𝓝 ((0 : Op H) v)) :=
        tendsto_const_nhds
      exact hConst.congr fun n => congrArg (fun X : Op H => X v) (mem_singleton_iff.mp (hf n)).symm
  simpa only [singleton_union] using hZero.union hScaled

end QG.Scalar.Fields
