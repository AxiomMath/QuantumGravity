import QG.Scalar.Dynamics.Einstein.MarkedWords.RegularOrbits
import QG.Scalar.Dynamics.Einstein.Rotations.RotationCut
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadSubsequence

/-! Restriction of the fitted orbit comparisons to strict subsequences. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Recognition
open private jointColumn_map_subseq forwardExpansion_subseq
  from QG.Scalar.Dynamics.Radiation.Trials.LargeBroadSubsequence

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {L : ℕ → ℝ} {φ : ℕ → ℕ}

/-- The restricted leading implementer propagates every joint column on
the subsequence and retains the restricted forward expansion. -/
theorem CutExpansion.subseq {H : Hilbert} {S : Sectors H} {h : ℝ}
    {U : ℕ → Unitary H H} {R : ℕ → Tangent} (hCut : CutExpansion S h L U R)
    (hφ : StrictMono φ) (hL : ∀ᶠ n in atTop, 0 ≤ L n) :
    CutExpansion S h (L ∘ φ) (U ∘ φ) (R ∘ φ) := by
  obtain ⟨V, hImpl, hForward, hBackward, hExpansion⟩ := hCut
  exact ⟨V ∘ φ, fun n => hImpl (φ n), jointColumn_map_subseq hL hφ hForward,
    jointColumn_map_subseq hL hφ hBackward, forwardExpansion_subseq hL hφ hExpansion⟩

theorem FittedCentre.subseq {y : ℕ → Amp} (h : FittedCentre c L y) (hφ : StrictMono φ) :
    FittedCentre c (L ∘ φ) (y ∘ φ) := by
  refine ⟨fun n => h.smooth (φ n), fun n => h.valid (φ n), ?_⟩
  intro m ε hε
  exact hφ.tendsto_atTop.eventually (h.size m ε hε)

theorem RotationLimit.subseq {R : ℕ → Tangent} (h : RotationLimit R) (hφ : StrictMono φ) :
    RotationLimit (R ∘ φ) := by
  obtain ⟨⟨K, hK⟩, hLimit⟩ := h
  exact ⟨⟨K, hφ.tendsto_atTop.eventually hK⟩, fun u hu => (hLimit u hu).comp hφ.tendsto_atTop⟩

theorem RotationCut.subseq {a g : ℕ → Amp} {U : ℕ → Unitary completedHilbert completedHilbert}
    (h : RotationCut c L a g U) (hφ : StrictMono φ) (hL : ∀ᶠ n in atTop, 0 ≤ L n) :
    RotationCut c (L ∘ φ) (a ∘ φ) (g ∘ φ) (U ∘ φ) := by
  obtain ⟨R, hLimit, hExpansion⟩ := h
  exact ⟨R ∘ φ, hLimit.subseq hφ, hExpansion.subseq hφ hL⟩

theorem RegularCut.subseq {x : Realized c} {f : Factors x} {A : Shear c} {S : Sectors x.H}
    {hl : ∀ n, 0 < L n} {y p : ℕ → Amp} {R : ℕ → Tangent}
    (h : RegularCut f A S hl y p R) (hφ : StrictMono φ) :
    RegularCut f A S (L := L ∘ φ) (fun n => hl (φ n)) (y ∘ φ) (p ∘ φ) (R ∘ φ) := by
  obtain ⟨hCut, K, hK⟩ := h
  exact ⟨hCut.subseq hφ (.of_forall fun n => (hl n).le), K, hφ.tendsto_atTop.eventually hK⟩

theorem ParticleDirections.subseq {S : History → Tangent} {k : ℕ → History} {i : ℕ}
    {R T V : ℕ → Tangent} (h : ParticleDirections c S k i R T V) (hφ : StrictMono φ) :
    ParticleDirections c S (k ∘ φ) i (R ∘ φ) (T ∘ φ) (V ∘ φ) := by
  intro f hf
  exact (h f hf).comp hφ.tendsto_atTop

end QG.Scalar.Dynamics.Einstein
