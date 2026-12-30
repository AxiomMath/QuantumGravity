import QG.Scalar.Dynamics.Einstein.MarkedWords.MarkedFamilies

/-! `sp:II:dy:fit-theorem`. After a strict extraction the finitely many energies can be
treated one interval at a time. A word requires the same extraction for every letter. -/

noncomputable section
open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson

set_option autoImplicit false

/-- If every sequence of marks has a strict subsequence of eventual
success, all marks satisfy the test above a common length threshold. -/
theorem eventually_marked_extract {α : Type} {U : Set History}
    (M : History → α → Prop) (P : ℝ → α → Prop)
    (hs : ∀ (L : ℕ → ℝ) (d : ℕ → History) (h : ℕ → α),
      Tendsto L atTop atTop → (∀ n, 0 < L n) → (∀ n, d n ∈ U) →
      (∀ n, M (d n) (h n)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᶠ n in atTop, P (L (φ n)) (h (φ n))) :
    ∀ᶠ L in atTop, ∀ d ∈ U, ∀ h, M d h → P L h := by
  by_contra hUniform
  have hBad (n : ℕ) : ∃ L : ℝ, (n : ℝ) + 1 ≤ L ∧ ∃ d ∈ U, ∃ h, M d h ∧ ¬ P L h := by
    obtain ⟨L, hL, hFail⟩ := frequently_atTop.mp (not_eventually.mp hUniform) ((n : ℝ) + 1)
    obtain ⟨d, hdFail⟩ := not_forall.mp hFail
    obtain ⟨hd, hhFail⟩ := not_imp.mp hdFail
    obtain ⟨h, hhFail⟩ := not_forall.mp hhFail
    exact ⟨L, hL, d, hd, h, not_imp.mp hhFail⟩
  choose L hLarge d hd h hm hFail using hBad
  have hL : Tendsto L atTop atTop :=
    tendsto_atTop_mono (fun n => (le_add_of_nonneg_right zero_le_one).trans (hLarge n))
      tendsto_natCast_atTop_atTop
  have hPos (n : ℕ) : 0 < L n :=
    (show 0 < (n : ℝ) + 1 by positivity).trans_le (hLarge n)
  obtain ⟨φ, _, hTail⟩ := hs L d h hL hPos hd hm
  obtain ⟨n, hn⟩ := hTail.exists
  exact hFail (φ n) hn

variable {c : Constants} {x : Realized c}

def ExtractedTransport (w : Field x) (e : Canonical.Background x)
    (S : Sectors x.H) (T : History → Tangent) (U : Set History) : Prop :=
  ∀ (L : ℕ → ℝ) (d h : ℕ → History), Tendsto L atTop atTop →
    (∀ n, 0 < L n) → (∀ n, d n ∈ U) → (∀ n, Mark (d n) (h n)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ MarkTransport w e S T (L ∘ φ) (h ∘ φ)

def WordTransport (w : Field x) (e : Canonical.Background x)
    (S : Sectors x.H) (T : History → Tangent) (L : ℕ → ℝ) :
    List Amp → (ℕ → List History) → Prop
  | [], _ => True
  | _ :: F, h =>
    MarkTransport w e S T L (fun n => (h n).headD []) ∧
      WordTransport w e S T L F (fun n => (h n).tail)

theorem FamilyTransport.extract {w : Field x} {e : Canonical.Background x}
    {S : Sectors x.H} {T : History → Tangent} {U : Set History} (h : FamilyTransport w e S T U) :
    ExtractedTransport w e S T U :=
  fun L d k hL hp hd hk => ⟨id,strictMono_id,h L d k hL hp hd hk⟩

end QG.Scalar.Dynamics.Einstein
