import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadContactSum

/-! Extension of the retained contact decomposition to a larger cutoff. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries

set_option autoImplicit false

variable {c : Constants} {N : ℕ}

set_option quotPrecheck false in
local notation "EndE" => Module.End ℂ (movingEnergyCore (completedSectors.fock c.hbar).energy)

/-- The contact is zero outside the two retained ranges and is the
corresponding original row inside them. -/
def BroadJointContact (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (δ a : ℝ) (j i : ℕ) {l : ℝ} (hl : 1 ≤ l) {f : Amp} (hf : Amplitude f) (F : EndE) : Prop :=
  let s := r (w.d+i)
  (s ≤ l^(98/100 : ℝ) ∧ F = 0) ∨
    (l^(98/100 : ℝ) ≤ s ∧ s ≤ l^32 ∧ BroadTaylorRow C w i δ a (r j) hl hf F) ∨
    (l^(102/100 : ℝ) ≤ s ∧ s ≤ l^32 ∧ BroadLowRow C w i hl hf F) ∨
    (l^32 ≤ s ∧ F = 0)

/-- Enlarging the upper cutoff preserves the contact sum with the actual
Taylor and low-frequency rows on their original index sets. -/
theorem BroadContactSum.extend {C : WickVertexCubeFamily N} {w : SplittingWindows N c}
    {δ a l : ℝ} {j : ℕ} {b : Bool} {hl : 1 ≤ l} {f : Amp} {hf : Amplitude f} {P : EndE}
    (h : BroadContactSum C w δ a j b hl hf P) {k : ℕ} (hk : 1 ≤ k) {I : Finset ℕ}
    (hI : ∀ i, i ∈ I ↔ newtonRawKeep w.d b j i ∧ r (w.d+i) ≤ (l^k)^32) :
    ∃ F : ℕ → EndE, P = (∑ i ∈ I, F i) ∧
      ∀ i ∈ I, BroadJointContact C w δ a j i hl hf (F i) := by
  obtain ⟨J, hJ, T, Q, hT, hQ, hP⟩ := h
  let K := J.filter fun i => r (w.d+i) < l^(102/100 : ℝ)
  let M := K.filter fun i => l^(98/100 : ℝ) ≤ r (w.d+i)
  let N' := J.filter fun i => l^(102/100 : ℝ) ≤ r (w.d+i)
  let F (i : ℕ) := (if i ∈ M then T i else 0) + (if i ∈ N' then Q i else 0)
  have hScale : l^32 ≤ (l^k)^32 := pow_le_pow_left₀ (zero_le_one.trans hl)
    (by simpa only [pow_one] using pow_le_pow_right₀ hl hk) _
  have hJI : J ⊆ I := by
    intro i hi
    obtain ⟨hKeep, hRadius⟩ := (hJ i).mp hi
    exact (hI i).mpr ⟨hKeep, hRadius.trans hScale⟩
  have hMJ : M ⊆ J := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hNJ : N' ⊆ J := Finset.filter_subset _ _
  have hFilter (A : Finset ℕ) (hAI : A ⊆ I) : I.filter (fun i => i ∈ A) = A :=
    Finset.ext fun i => by
      rw [Finset.mem_filter]
      exact ⟨And.right, fun hi => ⟨hAI hi, hi⟩⟩
  refine ⟨F, ?_, ?_⟩
  · change P = ∑ i ∈ I, ((if i ∈ M then T i else 0) + (if i ∈ N' then Q i else 0))
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
      hFilter M (hMJ.trans hJI), hFilter N' (hNJ.trans hJI)]
    exact hP
  · intro i hi
    by_cases hRadius : r (w.d+i) ≤ l^32
    · have hj : i ∈ J := (hJ i).mpr ⟨((hI i).mp hi).1, hRadius⟩
      by_cases hHigh : l^(102/100 : ℝ) ≤ r (w.d+i)
      · have hiN : i ∈ N' := Finset.mem_filter.mpr ⟨hj, hHigh⟩
        have hiM : i ∉ M := fun hiM => hHigh.not_gt
          (Finset.mem_filter.mp (Finset.mem_filter.mp hiM).1).2
        have hF : F i = Q i := by simp only [F, ite_eq_right hiM, ite_eq_left hiN, zero_add]
        rw [hF]
        exact Or.inr (Or.inr (Or.inl ⟨hHigh, hRadius, hQ i hiN⟩))
      · have hiK : i ∈ K := Finset.mem_filter.mpr ⟨hj, lt_of_not_ge hHigh⟩
        have hiN : i ∉ N' := fun hiN => hHigh (Finset.mem_filter.mp hiN).2
        by_cases hLow : l^(98/100 : ℝ) ≤ r (w.d+i)
        · have hiM : i ∈ M := Finset.mem_filter.mpr ⟨hiK, hLow⟩
          have hF : F i = T i := by simp only [F, ite_eq_left hiM, ite_eq_right hiN, add_zero]
          rw [hF]
          exact Or.inr (Or.inl ⟨hLow, hRadius, hT i hiM⟩)
        · have hiM : i ∉ M := fun hiM => hLow (Finset.mem_filter.mp hiM).2
          exact Or.inl ⟨(lt_of_not_ge hLow).le,
            by simp only [F, ite_eq_right hiM, ite_eq_right hiN, add_zero]⟩
    · have hj : i ∉ J := fun hj => hRadius ((hJ i).mp hj).2
      have hiM : i ∉ M := fun hiM => hj (hMJ hiM)
      have hiN : i ∉ N' := fun hiN => hj (hNJ hiN)
      exact Or.inr (Or.inr (Or.inr ⟨(lt_of_not_ge hRadius).le,
        by simp only [F, ite_eq_right hiM, ite_eq_right hiN, add_zero]⟩))

end QG.Scalar.Dynamics.Radiation
