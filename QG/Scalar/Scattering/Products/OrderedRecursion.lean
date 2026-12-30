import QG.Scalar.Scattering.Products.OrderedBound

/-! Gram bounds for the ordered tensor recurrence with single and pair removals. -/

noncomputable section

open scoped BigOperators

namespace QG.Scalar.Scattering

open ScalarModel Recognition

variable {ι : Type} [LinearOrder ι] {H : Hilbert}

local notation "E" => H.E
local notation "K" => OrderedTensor H.E H.E

/-- The tensor response combines the two single removals and the increasing
pair removals. -/
def orderedTensorResponse (F : K →L[ℂ] K) (G : K →L[ℂ] E) (u r : ι → E)
    (b : Finset ι → E) (A : Finset ι) : K :=
  ∑ i ∈ A, (orderedPure (u i) (b (A.erase i)) +
    F (orderedPure (r i) (b (A.erase i))) +
    ∑ j ∈ A.filter (· < i),
      orderedPure (G (orderedPure (r j) (r i))) (b ((A.erase i).erase j)))

/-- A bounded response and recovery propagate the uniform Gram bound
from the incident singletons and the empty column to every subset. -/
theorem orderedBound_of_recursion (F : K →L[ℂ] K) (G R : K →L[ℂ] E)
    (u r : ι → ℝ → (ι → Amp) → E) (b : Finset ι → ℝ → (ι → Amp) → E)
    (hu : ∀ i, OrderedBound {i} (u i)) (hr : ∀ i, OrderedBound {i} (r i))
    (h0 : OrderedBound ∅ (b ∅))
    (h : ∀ A, A ≠ ∅ → ∀ t g, (∀ i, Amplitude (g i)) →
      b A t g = R (orderedTensorResponse (H := H) F G
        (fun i => u i t g) (fun i => r i t g) (fun B => b B t g) A)) :
    ∀ A, OrderedBound A (b A) := by
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hA : A = ∅
    · subst A
      exact h0
    · have hResponse : OrderedBound A (fun t g => orderedTensorResponse (H := H) F G
          (fun i => u i t g) (fun i => r i t g) (fun B => b B t g) A) := by
        unfold orderedTensorResponse
        apply OrderedBound.sum A
        intro i hi
        have hiCut : ({i} : Finset ι) ∪ A.erase i = A := by
          rw [Finset.singleton_union, Finset.insert_erase hi]
        have hiDisjoint : Disjoint ({i} : Finset ι) (A.erase i) :=
          Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i A)
        have hRest := ih (A.erase i) (Finset.erase_ssubset hi)
        have hSingle := (hu i).tensor hRest hiDisjoint
        have hCross := ((hr i).tensor hRest hiDisjoint).map F
        rw [hiCut] at hSingle hCross
        have hPairs : OrderedBound A (fun t g => ∑ j ∈ A.filter (· < i),
            orderedPure (G (orderedPure (r j t g) (r i t g))) (b ((A.erase i).erase j) t g)) := by
          apply OrderedBound.sum (A.filter (· < i))
          intro j hj
          obtain ⟨hjA, hji⟩ := Finset.mem_filter.mp hj
          have hjRest : j ∈ A.erase i := Finset.mem_erase.mpr ⟨ne_of_lt hji, hjA⟩
          have hjCut : ({j} : Finset ι) ∪ (A.erase i).erase j = A.erase i := by
            rw [Finset.singleton_union, Finset.insert_erase hjRest]
          have hPairCut : ({j} : Finset ι) ∪ {i} ∪ (A.erase i).erase j = A := by
            rw [Finset.union_comm ({j} : Finset ι) {i}, Finset.union_assoc, hjCut, hiCut]
          have hjiDisjoint : Disjoint ({j} : Finset ι) {i} :=
            Finset.disjoint_singleton_left.mpr (by simpa only [Finset.mem_singleton] using ne_of_lt hji)
          have hPairDisjoint : Disjoint (({j} : Finset ι) ∪ {i}) ((A.erase i).erase j) :=
            Finset.disjoint_union_left.mpr
              ⟨Finset.disjoint_singleton_left.mpr (Finset.notMem_erase j _),
                Finset.disjoint_singleton_left.mpr fun hi' =>
                  Finset.notMem_erase i A (Finset.mem_of_mem_erase hi')⟩
          have hTail := ih ((A.erase i).erase j)
            ((Finset.erase_ssubset hjRest).trans (Finset.erase_ssubset hi))
          have hPair := ((hr j).tensor (hr i) hjiDisjoint).map G
          simpa only [hPairCut] using hPair.tensor hTail hPairDisjoint
        exact (hSingle.add hCross).add hPairs
      exact (hResponse.map R).congr fun t g hg => (h A hA t g hg).symm

end QG.Scalar.Scattering
