import QG.Approximation.Regulators.TestLists
import QG.Approximation.Regulators.TransferCounts

/-! Choose every finite reference and site map before constructing the protected series. When the count stage is zero the comparison is unused. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator

variable {c : Constants} {H : Hilbert} {P : WeightedAxes} {Z : Cutoffs.Values H}
    {F : TestLists}

def eligibleAt (m : ℕ → ℕ) (A : Counts) := Cutoffs.eligible m A.g A.s

structure Selected (c : Constants) (P : WeightedAxes) (Z : Cutoffs.Values H) (F : TestLists) where
  m : ℕ → ℕ
  bands : Bands
  map : ∀ A : Counts, Box (eligibleAt m A) (eligibleAt m A) →
    Unitary (oscillatorSpace (A.g+A.s)) H
  test : ∀ A : Counts, 0 < eligibleAt m A →
    BandTest c P Z F (eligibleAt m A) (bands.input A) (bands.δ A) (map A)

theorem Prepares.select (h : Prepares c P Z F) : Nonempty (Selected c P Z F) := by
  have h₁ : ∀ j : ℕ, ∃ N : ℕ, ∀ A : Counts, 0 < j → N ≤ min A.g A.s →
      ∃ (I : BandList A) (δ : ℝ), 0 < δ ∧ ∃ U, BandTest c P Z F j I δ U := by
    intro j
    by_cases hj : 0 < j
    · obtain ⟨N,hN⟩ := h j hj
      exact ⟨N,fun A _ => hN A⟩
    exact ⟨0,fun _ h' => (hj h').elim⟩
  choose m hm using h₁
  let B : Counts := ⟨m 1+1,m 1+1,Nat.succ_pos _,Nat.succ_pos _⟩
  obtain ⟨_,_,_,V,_⟩ := hm 1 B Nat.one_pos (le_min (Nat.le_succ _) (Nat.le_succ _))
  have h₂ : ∀ A : Counts, ∃ (I : BandList A) (δ : ℝ) (_ : 0 < δ)
      (U : Box (eligibleAt m A) (eligibleAt m A) → Unitary (oscillatorSpace (A.g+A.s)) H),
      0 < eligibleAt m A → BandTest c P Z F (eligibleAt m A) I δ U := by
    intro A
    by_cases hj : 0 < eligibleAt m A
    · obtain ⟨I,δ,hδ,U,hU⟩ := hm _ A hj (Cutoffs.eligible_spec hj)
      exact ⟨I,δ,hδ,U,fun _ => hU⟩
    exact ⟨.idle A,1,zero_lt_one,fun _ => (transferCounts c A B).trans (V
      (fun _ => ⟨0,by simp⟩,fun _ => ⟨0,by simp⟩)),fun h' => (hj h').elim⟩
  choose I δ hδ U hU using h₂
  exact ⟨m,⟨I,δ,hδ⟩,U,hU⟩

namespace Selected

variable (S : Selected c P Z F)

def request (A : Counts) : Demand := countDemand (eligibleAt S.m A)

def here (s : Site) : Unitary (oscillatorSpace (s.g+s.s)) H :=
  S.map (counts s) (clipBox _ _ (siteParameters s))

theorem here_box {s : Site} (hs : InBox (eligibleAt S.m (counts s)) s) :
    S.here s = S.map (counts s) (inside s hs) := by
  change S.map (counts s) (clipBox _ _ (boxParameters (inside s hs))) = _
  rw [clipBox_parameters]

end Selected
end QG.Approximation
