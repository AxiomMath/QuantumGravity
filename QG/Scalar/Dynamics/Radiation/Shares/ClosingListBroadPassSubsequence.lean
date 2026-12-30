import QG.Scalar.Dynamics.Radiation.Profiles.BroadProfilePass

/-! The retained arcs and their signed two-colour passes restrict to cofinal subsequences. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering

set_option autoImplicit false

theorem OpeningArc.subseq {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {δ a : ℝ} {j : ℕ → ℕ} {z : Bool}
    {L : ℕ → ℝ} {x : ℕ → Amp} {f : ℕ → ℝ → Amp}
    (h : OpeningArc C w δ a j z L x f) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    OpeningArc C w δ a (j ∘ φ) z (L ∘ φ) (x ∘ φ) (f ∘ φ) :=
  ⟨fun n => h.start (φ n), fun n => h.valid (φ n), fun n => h.weighted (φ n),
    hφ.eventually h.motion, fun m => hφ.eventually (h.growth m),
    fun m ε hε => hφ.eventually (h.drift m ε hε)⟩

end QG.Scalar.Dynamics.Einstein

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering Einstein

theorem BroadProfilePass.subseq {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {δ a : ℝ} {j : ℕ → ℕ} {z : Bool}
    {L : ℕ → ℝ} {x y : ℕ → Amp} (h : BroadProfilePass C w δ a j z L x y)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    BroadProfilePass C w δ a (j ∘ φ) z (L ∘ φ) (x ∘ φ) (y ∘ φ) := by
  obtain ⟨f, g, hf, hg, rfl⟩ := h
  exact ⟨f ∘ φ, g ∘ φ, hf.subseq hφ, hg.subseq hφ, rfl⟩

end QG.Scalar.Dynamics.Radiation
