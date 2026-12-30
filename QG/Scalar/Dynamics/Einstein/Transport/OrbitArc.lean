import QG.Scalar.Dynamics.Einstein.Opening.OpeningSymbol
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleInput

/-! A bounded signed path for the retained profiles, with estimates uniform in
the date. The radial terms drop out of the growth inequality. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ}

structure OrbitArc (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (δ a : ℝ) (j : ℕ → ℕ) (z : Bool) (L : ℕ → ℝ) (x : ℕ → Amp)
    (f : ℕ → ℝ → Amp) : Prop where
  start : ∀ n, f n 0 = x n
  valid : ∀ n s, Amplitude (f n s)
  weighted : ∀ n s m, Amplitude (weightAmp (labelWeight m) (f n s))
  motion : ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∃ (hL : 1 ≤ L n) (M T : Finset ℕ),
    OpeningRetained w.d (j n) z (L n) M T ∧
    ∀ s ∈ Icc (-1:ℝ) 1, normAmp (weightAmp (labelWeight 2) (f n s)) ≤ R ∧
      ∀ m, HasDerivAt (fun u => ampLp (weightAmp (labelWeight m) (L n • f n u)))
        (ampLp (weightAmp (labelWeight m)
          (openingSpeed C w δ a (j n) M T hL (valid n s)))) s
  growth : ∀ m, ∀ᶠ n in atTop, ∀ s ∈ Icc (-1:ℝ) 1,
    normAmp (weightAmp (labelWeight m) (f n s)) ≤ 2*normAmp (weightAmp (labelWeight m) (x n))
  drift : ∀ m, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc (-1:ℝ) 1,
    normAmp (weightAmp (labelWeight m) (f n s - x n)) ≤
      ε*normAmp (weightAmp (labelWeight (m+2)) (x n))

variable {C : WickVertexCubeFamily N} {w : SplittingWindows N c} {δ a : ℝ} {j : ℕ → ℕ}
    {z : Bool} {L b : ℕ → ℝ} {x : ℕ → Amp} {f : ℕ → ℝ → Amp}

theorem OrbitArc.input (h : OrbitArc C w δ a j z L x f) (hx : MiddleInput b x)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {s : ℕ → ℝ} (hs : ∀ n, s n ∈ Icc (-1:ℝ) 1) :
    MiddleInput (b ∘ φ) (fun n => f (φ n) (s n)) := by
  refine ⟨fun n => h.valid _ _,fun n => h.weighted _ _,?_⟩
  intro m
  obtain ⟨D,hD,hIn⟩ := hx.size m
  refine ⟨2*D,by positivity,?_⟩
  filter_upwards [hφ.eventually (h.growth m),hφ.eventually hIn] with n hg h₀
  rw [Function.comp_apply,mul_assoc]
  exact (hg _ (hs n)).trans (mul_le_mul_of_nonneg_left h₀ (by norm_num))

end QG.Scalar.Dynamics.Einstein
