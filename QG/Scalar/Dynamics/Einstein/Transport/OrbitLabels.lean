import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadLabels

/-! `sp:II:dy:fit`. The displaced centre along a bounded path has polynomial moments of
every order, also at nonzero limits. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation

set_option autoImplicit false

variable {c : Constants} {L : ℕ → ℝ} {y : ℕ → Amp}

structure OrbitLabels (c : Constants) (L : ℕ → ℝ) (y : ℕ → Amp) : Prop where
  smooth : ∀ᶠ n in atTop, SmoothEnergy (y n) ∧ Amplitude (toAmp c (y n))
  bounded : ∃ M : ℕ → ℝ, (∀ m, 0 ≤ M m) ∧ ∀ᶠ n in atTop, ∀ m, xNorm m (y n) ≤ M m
  size : ∀ᶠ n in atTop, normAmp (toAmp c (y n)) ≤ L n^(1/20000:ℝ)

theorem OrbitLabels.comp (h : OrbitLabels c L y) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    OrbitLabels c (L ∘ φ) (y ∘ φ) := by
  obtain ⟨M,hM,hPrice⟩ := h.bounded
  exact ⟨hφ.eventually h.smooth,⟨M,hM,hφ.eventually hPrice⟩,
    hφ.eventually h.size⟩

theorem OrbitLabels.positive (hL : Tendsto L atTop atTop) (h : OrbitLabels c L y) (m : ℕ) :
    ∀ᶠ n in atTop, normAmp (weightAmp (fun k => (1+‖k‖)^m) (toAmp c (y n))) ≤
      L n^(1/10000:ℝ) := by
  obtain ⟨M,_,hM⟩ := h.bounded
  filter_upwards [hL.eventually (broad_positive_price c m (M m)),h.smooth,hM,h.size]
    with n price hy hb hf
  exact (price hy.1 (hb m) hy.2 hf).2

end QG.Scalar.Dynamics.Einstein
