import QG.Scalar.Fields.Flight.Instruments.FlightCompactClosure

/-! Strong precompactness for finite sums of bounded commands. -/

noncomputable section

open Filter Set
open scoped Pointwise Topology

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

private theorem compactOperators_singleton {Y : Hilbert} (A : Op Y) :
    FlightCompactOperators ({A} : Set (Op Y)) := by
  refine ⟨⟨‖A‖, norm_nonneg _, ?_⟩, ?_⟩
  · intro B hB
    rw [mem_singleton_iff.mp hB]
  · intro f hf
    refine ⟨A, id, strictMono_id, fun v => ?_⟩
    have hConst : Tendsto (fun _ : ℕ => A v) atTop (𝓝 (A v)) := tendsto_const_nhds
    exact hConst.congr fun n =>
      congrArg (fun B : Op Y => B v) (mem_singleton_iff.mp (hf n)).symm

private theorem compactOperators_add {Y : Hilbert} {D E : Set (Op Y)}
    (hD : FlightCompactOperators D) (hE : FlightCompactOperators E) :
    FlightCompactOperators (D + E) := by
  obtain ⟨M, hM₀, hM⟩ := hD.1
  obtain ⟨N, hN₀, hN⟩ := hE.1
  refine ⟨⟨M + N, add_nonneg hM₀ hN₀, ?_⟩, ?_⟩
  · intro X hX
    obtain ⟨A, hA, B, hB, rfl⟩ := Set.mem_add.mp hX
    exact (norm_add_le _ _).trans (add_le_add (hM A hA) (hN B hB))
  · intro f hf
    choose A hA B hB hEq using fun n => Set.mem_add.mp (hf n)
    obtain ⟨A₀, σ, hσ, hAStrong⟩ := hD.2 A hA
    obtain ⟨B₀, τ, hτ, hBStrong⟩ := hE.2 (B ∘ σ) (fun n => hB (σ n))
    refine ⟨A₀ + B₀, σ ∘ τ, hσ.comp hτ, fun v => ?_⟩
    have hSum : Tendsto (fun n => (A (σ (τ n)) + B (σ (τ n))) v)
        atTop (𝓝 ((A₀ + B₀) v)) := by
      simpa only [add_apply, Function.comp_apply] using
        ((hAStrong v).comp hτ.tendsto_atTop).add (hBStrong v)
    exact hSum.congr fun n => congrArg (fun X : Op Y => X v) (hEq (σ (τ n)))

theorem FlightCompactOperators.commands {Y : Hilbert} {D : Set (Op Y)}
    (hD : FlightCompactOperators D) (ι : Type) [Fintype ι] (B : ℝ) :
    ∃ E : Set (Op Y), FlightCompactOperators E ∧
      ∀ G : ι → Op Y, (∀ i, G i = 0 ∨ ∃ A ∈ D, ∃ z : ℂ, ‖z‖ ≤ B ∧ G i = z • (1 + A)) →
        ∑ i, G i ∈ E := by
  classical
  let S : Set (Op Y) := ({1} : Set (Op Y)) + D
  have hS : FlightCompactOperators S := compactOperators_add (compactOperators_singleton 1) hD
  let Q : Set (Op Y) := insert 0 {X | ∃ A ∈ S, ∃ z : ℂ, ‖z‖ ≤ B ∧ X = z • A}
  have hQ : FlightCompactOperators Q := hS.coefficients B
  have hSum (s : Finset ι) : ∃ E : Set (Op Y), FlightCompactOperators E ∧
      ∀ G : ι → Op Y, (∀ i, G i ∈ Q) → (∑ i ∈ s, G i) ∈ E := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨{0}, compactOperators_singleton 0, fun G _ => by simp⟩
    | insert i s hi hs =>
      obtain ⟨E, hE, hMem⟩ := hs
      refine ⟨Q + E, compactOperators_add hQ hE, fun G hG => ?_⟩
      rw [Finset.sum_insert hi]
      exact Set.add_mem_add (hG i) (hMem G hG)
  obtain ⟨E, hE, hMem⟩ := hSum Finset.univ
  refine ⟨E, hE, fun G hG => hMem G ?_⟩
  intro i
  rcases hG i with hZero | ⟨A, hA, z, hz, hEq⟩
  · rw [hZero]
    exact mem_insert _ _
  · have hTranslate : 1 + A ∈ S := Set.add_mem_add (mem_singleton 1) hA
    exact mem_insert_of_mem _ ⟨1 + A, hTranslate, z, hz, hEq⟩

end QG.Scalar.Fields
