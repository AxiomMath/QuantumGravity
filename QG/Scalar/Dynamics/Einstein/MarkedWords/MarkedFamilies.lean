import QG.Scalar.Dynamics.Einstein.MarkedWords.Transport

/-! Sequence tests for the common length threshold in the marked experiments. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Boson

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- The physical insertion is independent of the histories. -/
def CutInsertions (w : Field x) (S : Sectors x.H) : Prop :=
  ∀ L : ℕ → ℝ, Tendsto L atTop atTop → (∀ n, 0 < L n) →
    ∀ f, Probe c f → CutInsertion w S L f

/-- Marks may move with the scale. There is no fixed interior margin in
the singleton case of a regular history. -/
def FamilyTransport (w : Field x) (e : Canonical.Background x)
    (S : Sectors x.H) (T : History → Tangent) (U : Set History) : Prop :=
  ∀ (L : ℕ → ℝ) (d h : ℕ → History), Tendsto L atTop atTop →
    (∀ n, 0 < L n) → (∀ n, d n ∈ U) → (∀ n, Mark (d n) (h n)) →
    MarkTransport w e S T L h

/-- Uniformity over a family and all its choices of marks, from eventual
validity along every simultaneous choice. -/
theorem eventually_marked {α : Type} {U : Set History}
    (M : History → α → Prop) (P : ℝ → α → Prop)
    (hs : ∀ (L : ℕ → ℝ) (d : ℕ → History) (h : ℕ → α),
      Tendsto L atTop atTop → (∀ n, 0 < L n) → (∀ n, d n ∈ U) →
      (∀ n, M (d n) (h n)) → ∀ᶠ n in atTop, P (L n) (h n)) :
    ∀ᶠ L in atTop, ∀ d ∈ U, ∀ h, M d h → P L h := by
  by_contra hUniform
  have hBad (n : ℕ) : ∃ L : ℝ, (n : ℝ)+1 ≤ L ∧ ∃ d ∈ U, ∃ h, M d h ∧ ¬ P L h := by
    obtain ⟨L, hL, hFail⟩ := frequently_atTop.mp (not_eventually.mp hUniform) ((n : ℝ)+1)
    obtain ⟨d, hdFail⟩ := not_forall.mp hFail
    obtain ⟨hd, hhFail⟩ := not_imp.mp hdFail
    obtain ⟨h, hhFail⟩ := not_forall.mp hhFail
    exact ⟨L, hL, d, hd, h, not_imp.mp hhFail⟩
  choose L hLarge d hd h hm hFail using hBad
  have hL : Tendsto L atTop atTop :=
    tendsto_atTop_mono (fun n => (le_add_of_nonneg_right zero_le_one).trans (hLarge n))
      tendsto_natCast_atTop_atTop
  have hPos (n : ℕ) : 0 < L n :=
    (show 0 < (n : ℝ)+1 by positivity).trans_le (hLarge n)
  obtain ⟨n, hn⟩ := (hs L d h hL hPos hd hm).exists
  exact hFail n hn

theorem eventually_zip {U : Set History} (F : List Amp)
    (P : ℝ → List (History × Amp) → Prop)
    (hs : ∀ (L : ℕ → ℝ) (d : ℕ → History) (h : ℕ → List History),
      Tendsto L atTop atTop → (∀ n, 0 < L n) → (∀ n, d n ∈ U) →
      (∀ n, (h n).length = F.length) → (∀ n a, a ∈ h n → Mark (d n) a) →
      ∀ᶠ n in atTop, P (L n) ((h n).zip F)) :
    ∀ᶠ L in atTop, ∀ d ∈ U, ∀ h : List History, h.length = F.length →
      (∀ a ∈ h, Mark d a) → P L (h.zip F) := by
  let M (d : History) (h : List History) := h.length = F.length ∧ ∀ a ∈ h, Mark d a
  have h := eventually_marked (U := U) M (fun L h => P L (h.zip F)) fun L d h hL hp hd hm =>
    hs L d h hL hp hd (fun n => (hm n).1) (fun n => (hm n).2)
  exact h.mono fun _ h d hd k hk hMark => h d hd k ⟨hk, hMark⟩

end QG.Scalar.Dynamics.Einstein
