import QG.Approximation.Regulators.FullDegrees

/-! Count tests use only local neighborhoods. Intersect the assigned sets with bounds independent of the two counts and keep all the original sample points. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator

variable {c : Constants} {n j : ℕ} {H : Hilbert} {P : WeightedAxes} {Z : Cutoffs.Values H}

structure TestLists where
  test : ∀ n, Cutoffs.Mixed n → ℕ → Set (Cutoffs.Sample n)
  nested : ∀ n w, Monotone (test n w)
  cover : ∀ n w z, ∃ k, test n w k ∈ 𝓝 z

namespace TestLists

variable (F : TestLists)

def bounded (hbar : ℝ) (n : ℕ) (w : Cutoffs.Mixed n) (j : ℕ) :=
  {z ∈ F.test n w j | w.length ≤ j ∧ sampleSize hbar z ≤ j}

theorem grows (hbar : ℝ) (n : ℕ) (w : Cutoffs.Mixed n) : Monotone (F.bounded hbar n w) :=
  fun _ _ h _ hz => ⟨F.nested n w h hz.1,hz.2.1.trans h,hz.2.2.trans (Nat.cast_le.mpr h)⟩

theorem covers (hbar : ℝ) (n : ℕ) (w : Cutoffs.Mixed n) (z : Cutoffs.Sample n) :
    ∃ j, F.bounded hbar n w j ∈ 𝓝 z := by
  obtain ⟨k,hk⟩ := F.cover n w z
  obtain ⟨l,hl⟩ := exists_nat_gt (sampleSize hbar z)
  refine ⟨max k (max w.length l),?_⟩
  filter_upwards [hk,(sampleSize_continuous hbar n).continuousAt.eventually
    (eventually_lt_nhds hl)] with y hy ht
  exact ⟨F.nested n w (le_max_left ..) hy, (le_max_left ..).trans (le_max_right ..),
    ht.le.trans (Nat.cast_le.mpr ((le_max_right ..).trans (le_max_right ..)))⟩

end TestLists

def countDemand (j : ℕ) : Demand := ⟨largeTest j,(largeTest j).α/2,half_pos (largeTest j).pos⟩

theorem countDemand_add (hj : 0 < j) : (countDemand j).ε + (countDemand j).ε = (j:ℝ)⁻¹ := by
  have h : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j from hj)
  simp only [countDemand,largeTest,max_eq_right h,add_halves]

/-- For a single count rectangle. The placement is fixed before the benchmark
realization and all products. No continuity of the placement is used. -/
def BandTest (c : Constants) (P : WeightedAxes) (Z : Cutoffs.Values H) (F : TestLists)
    (j : ℕ) {A : Counts} (I : BandList A) (δ : ℝ)
    (U : Box j j → Unitary (oscillatorSpace (A.g+A.s)) H) :=
  δ ≤ (countDemand j).ε ∧ ∀ (θ : Box j j) x, I.Benchmark c δ (boxParameters θ) x →
    ∀ n w, ∀ z ∈ F.bounded c.hbar n w j,
      dist (U θ (computed c.quantum (P.basis (A.box θ)) (coordinates _) x n w z))
        (Z n w z) ≤ (countDemand j).ε

def Prepares (c : Constants) (P : WeightedAxes) (Z : Cutoffs.Values H) (F : TestLists) :=
  ∀ j : ℕ, 0 < j → ∃ N : ℕ, ∀ A : Counts, N ≤ min A.g A.s →
    ∃ (I : BandList A) (δ : ℝ), 0 < δ ∧ ∃ U, BandTest c P Z F j I δ U

end QG.Approximation
