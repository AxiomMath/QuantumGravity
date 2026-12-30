import QG.Scalar.Dynamics.Radiation.Shares.BroadShareSum
import QG.Scalar.Dynamics.Radiation.Shares.BroadShareExpansion

/-! Restriction of the weighted bounds and coefficient limits along maps tending to infinity. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open Canonical.RadialDelay (Windows)

set_option autoImplicit false

variable {c : Constants} {W : Windows} {δ a : ℝ} {L b : ℕ → ℝ} {x : ℕ → Amp}
    {φ : ℕ → ℕ}

private theorem middle_input_subseq (h : MiddleInput b x) (hφ : Tendsto φ atTop atTop) :
    MiddleInput (b ∘ φ) (x ∘ φ) := by
  refine ⟨fun n => h.valid (φ n), fun n m => h.weighted (φ n) m, ?_⟩
  intro m
  obtain ⟨D, hD, hSize⟩ := h.size m
  exact ⟨D, hD, hφ.eventually hSize⟩

theorem BroadEntry.subseq (h : BroadEntry c L b x) (hφ : Tendsto φ atTop atTop) :
    BroadEntry c (L ∘ φ) (b ∘ φ) (x ∘ φ) := by
  obtain ⟨K, hK, hIntervals⟩ := h.intervals
  exact ⟨middle_input_subseq h.input hφ, ⟨K, hK, hφ.eventually hIntervals⟩⟩

theorem BroadSmall.subseq (h : BroadSmall b x) (hφ : Tendsto φ atTop atTop) :
    BroadSmall (b ∘ φ) (x ∘ φ) :=
  ⟨fun n => h.valid (φ n), fun n m => h.weighted (φ n) m,
    fun m ε hε => hφ.eventually (h.small m ε hε)⟩

theorem BroadShareExpansion.subseq {u : Amp} {v : ℕ → Amp}
    (h : BroadShareExpansion c W δ a L b x u v) (hφ : Tendsto φ atTop atTop) :
    BroadShareExpansion c W δ a (L ∘ φ) (b ∘ φ) (x ∘ φ) u (v ∘ φ) :=
  ⟨h.entry.subseq hφ, h.linear, middle_input_subseq h.quadratic hφ, h.error.subseq hφ⟩

theorem BroadCoefficientError.subseq {v : ℕ → Amp} (h : BroadCoefficientError c v)
    (hφ : Tendsto φ atTop atTop) : BroadCoefficientError c (v ∘ φ) :=
  fun m => ⟨hφ.eventually (h m).1, (h m).2.comp hφ⟩

theorem BroadShareSum.subseq {N : ℕ} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {B : Shear c} {k : ℕ → ℝ} {s : History}
    {u z : Amp} {v v' : ℕ → Amp} (h : BroadShareSum C w B L k s u v z v')
    (hφ : Tendsto φ atTop atTop) :
    BroadShareSum C w B (L ∘ φ) (k ∘ φ) s u (v ∘ φ) z (v' ∘ φ) := by
  unfold BroadShareSum at h ⊢
  have hRestricted := BroadCoefficientError.subseq h hφ
  exact hRestricted

end QG.Scalar.Dynamics.Radiation
