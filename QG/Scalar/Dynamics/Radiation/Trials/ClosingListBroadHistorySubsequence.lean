import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadSubsequence

/-! Reindex the centres and fitted endpoint together with the physical history. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields

set_option autoImplicit false

theorem BroadCentre.subseq {c : Constants} {L : ℕ → ℝ} {a : ℕ → Amp}
    (h : BroadCentre c L a) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    BroadCentre c (L ∘ φ) (a ∘ φ) := by
  obtain ⟨M, hM, hCentre⟩ := h
  exact ⟨M, hM, fun ε hε => hφ.eventually (hCentre ε hε)⟩

theorem BroadHistory.subseq {c : Constants} {x : Realized c} {f : Factors x} {S : Sectors x.H}
    {B : Shear c} {L b : ℕ → ℝ} {d : History} {a g : ℕ → Amp}
    (h : BroadHistory f S B L b d a g) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hL : ∀ᶠ n in atTop, 0 ≤ L n) :
    BroadHistory f S B (L ∘ φ) (b ∘ φ) d (a ∘ φ) (g ∘ φ) := by
  have hTop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  induction d generalizing a with
  | nil => exact hTop.eventually h
  | cons head d ih =>
    obtain ⟨z, T⟩ := head
    obtain ⟨u, p, q, v, hu, hp, he, hIn, hOut, hWait, hTail⟩ := h
    exact ⟨u ∘ φ, p ∘ φ, q ∘ φ, v ∘ φ, hu.subseq hTop, hp.subseq hTop, hTop.eventually he,
      hIn.subseq hφ hL, hOut.subseq hφ hL, hWait.subseq hφ hL, ih hTail⟩

theorem FittedReturn.subseq {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {d : History} {b : ℕ → ℝ} {y : ℕ → Amp}
    (h : FittedReturn e d b y) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    FittedReturn e d (b ∘ φ) (y ∘ φ) := by
  refine ⟨fun n => h.1 (φ n), ?_⟩
  intro m
  obtain ⟨ε, hε, hFit⟩ := h.2 m
  exact ⟨ε ∘ φ, hε.comp hφ, hφ.eventually hFit⟩

end QG.Scalar.Dynamics.Radiation
