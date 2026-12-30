import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadContacts

/-! Extension of the retained contact decomposition to a lower ray. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries

set_option autoImplicit false

variable {c : Constants} {N : ℕ}

set_option quotPrecheck false in
local notation "EndE" => Module.End ℂ (movingEnergyCore (completedSectors.fock c.hbar).energy)

/-- The Taylor alternative is restricted to the original middle range. -/
def BroadFlatContact (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (δ a : ℝ) (j i : ℕ) {l : ℝ} (hl : 1 ≤ l) {f : Amp} (hf : Amplitude f) (F : EndE) : Prop :=
  let s := r (w.d+i)
  (s ≤ l^(98/100 : ℝ) ∧ F = 0) ∨
    (l^(98/100 : ℝ) ≤ s ∧ s ≤ l^(102/100 : ℝ) ∧ s ≤ l^32 ∧
      BroadTaylorRow C w i δ a (r j) hl hf F) ∨
    (l^(102/100 : ℝ) ≤ s ∧ s ≤ l^32 ∧ BroadLowRow C w i hl hf F) ∨
    (l^32 ≤ s ∧ F = 0)

/-- Lowering the ray cutoff below the middle range and raising the upper
cutoff extends the contact sum by zero. -/
theorem BroadContactSum.extendLower {C : WickVertexCubeFamily N} {w : SplittingWindows N c}
    {δ a l : ℝ} {j raw : ℕ} {b : Bool} {hl : 1 ≤ l} {f : Amp} {hf : Amplitude f} {P : EndE}
    (h : BroadContactSum C w δ a j b hl hf P) {k : ℕ} (hk : 1 ≤ k)
    (hLower : r raw^(2/3 : ℝ) ≤ r j^(2/3 : ℝ)) (hm : r j^(2/3 : ℝ) ≤ l^(98/100 : ℝ))
    {I : Finset ℕ} (hI : ∀ i, i ∈ I ↔ newtonRawKeep w.d b raw i ∧ r (w.d+i) ≤ (l^k)^32) :
    ∃ F : ℕ → EndE, P = (∑ i ∈ I, F i) ∧
      ∀ i ∈ I, BroadFlatContact C w δ a j i hl hf (F i) := by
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
    exact (hI i).mpr ⟨⟨hKeep.1, hLower.trans hKeep.2⟩, hRadius.trans hScale⟩
  have hMJ : M ⊆ J := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hNJ : N' ⊆ J := Finset.filter_subset _ _
  have hFilter (A : Finset ℕ) (hAI : A ⊆ I) : I.filter (fun i => i ∈ A) = A :=
    Finset.ext fun i => by
      rw [Finset.mem_filter]
      exact ⟨And.right, fun hi => ⟨hAI hi, hi⟩⟩
  have hZero {i : ℕ} (hiM : i ∉ M) (hiN : i ∉ N') : F i = 0 := by
    simp only [F, ite_eq_right hiM, ite_eq_right hiN, add_zero]
  have hOutside {i : ℕ} (hi : i ∉ J) : F i = 0 :=
    hZero (fun h => hi (hMJ h)) (fun h => hi (hNJ h))
  refine ⟨F, ?_, ?_⟩
  · change P = ∑ i ∈ I, ((if i ∈ M then T i else 0) + (if i ∈ N' then Q i else 0))
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
      hFilter M (hMJ.trans hJI), hFilter N' (hNJ.trans hJI)]
    exact hP
  · intro i hi
    by_cases hRadius : r (w.d+i) ≤ l^32
    · by_cases hRay : r j^(2/3 : ℝ) ≤ r (w.d+i)
      · have hj : i ∈ J := (hJ i).mpr ⟨⟨((hI i).mp hi).1.1, hRay⟩, hRadius⟩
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
            exact Or.inr (Or.inl ⟨hLow, (lt_of_not_ge hHigh).le, hRadius, hT i hiM⟩)
          · have hiM : i ∉ M := fun hiM => hLow (Finset.mem_filter.mp hiM).2
            exact Or.inl ⟨(lt_of_not_ge hLow).le, hZero hiM hiN⟩
      · exact Or.inl ⟨(lt_of_not_ge hRay).le.trans hm,
          hOutside (fun hj => hRay ((hJ i).mp hj).1.2)⟩
    · exact Or.inr (Or.inr (Or.inr ⟨(lt_of_not_ge hRadius).le,
        hOutside (fun hj => hRadius ((hJ i).mp hj).2)⟩))

/-- The zero ray admits all shells of the given parity, including the added
shells below the original cutoff where the contact vanishes. -/
theorem BroadContactSum.extendZero {C : WickVertexCubeFamily N} {w : SplittingWindows N c}
    {δ a l : ℝ} {j : ℕ} {b : Bool} {hl : 1 ≤ l} {f : Amp} {hf : Amplitude f} {P : EndE}
    (h : BroadContactSum C w δ a j b hl hf P) {k : ℕ} (hk : 1 ≤ k)
    (hm : r j^(2/3 : ℝ) ≤ l^(98/100 : ℝ)) {I : Finset ℕ}
    (hI : ∀ i, i ∈ I ↔ newtonRawKeep w.d b 0 i ∧ r (w.d+i) ≤ (l^k)^32) :
    ∃ F : ℕ → EndE, P = (∑ i ∈ I, F i) ∧
      ∀ i ∈ I, BroadFlatContact C w δ a j i hl hf (F i) :=
  h.extendLower hk (Real.rpow_le_rpow (by unfold r; positivity)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.zero_le j)) (by norm_num)) hm hI

end QG.Scalar.Dynamics.Radiation
