import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleTransport
import QG.Scalar.Dynamics.Einstein.MovingFrames.Composition

/-! Propagation of second variations on the moving annuli. The value
cost a and the differentiated cost b are separate because the fitted
scalar is taken out before varying either frame. -/

noncomputable section
open Filter

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {H : Hilbert} {E : Spectrum H} {s : ResponseScale}
    {k a b r q : ℕ → ℝ} {U V U' V' : ℕ → ℝ → Op H}

/-- Both experiments at one strength, acting on columns of arbitrary
price p. k is L√R for varying kicks and R for ideal moving frames. -/
structure ScaleJet (E : Spectrum H) (s : ResponseScale) (k a b : ℕ → ℝ)
    (U V : ℕ → ℝ → Op H) : Prop where
  rate : ∀ᶠ n in atTop, 0 ≤ k n
  strong : ∀ᶠ n in atTop, ResponseStrong (U n) ∧ ResponseStrong (V n)
  expand : ∀ {p u v}, ScalePair E s p u v →
    ∃ d e y z : ℕ → H.E,
      ScalePair E s (a * p) (fun n => U n 0 (u n)) (fun n => V n 0 (v n)) ∧
      ScalePair E s (k * (b * p)) d e ∧
      ScalePair E s (k * (k * (b * p))) y z ∧
      ∀ᶠ n in atTop, ResponseExpansion (fun t => U n t (u n)) (d n) (y n) ∧
        ResponseExpansion (fun t => V n t (v n)) (e n) (z n)

theorem ScaleJet.congr (h : ScaleJet E s k a b U V) (hU : U =ᶠ[atTop] U')
    (hV : V =ᶠ[atTop] V') : ScaleJet E s k a b U' V' := by
  refine ⟨h.rate, ?_, ?_⟩
  · filter_upwards [h.strong,hU,hV] with n hn hu hv
    rwa [← hu, ← hv]
  · intro p u v hp
    obtain ⟨d,e,y,z,h₀,h₁,h₂,hx⟩ := h.expand hp
    refine ⟨d,e,y,z,h₀.congr (hU.mono fun _ he => by simp only [he])
      (hV.mono fun _ he => by simp only [he]),h₁,h₂,?_⟩
    filter_upwards [hx,hU,hV] with n hn hu hv
    rwa [← hu, ← hv]

theorem ScaleJet.constant {A B : ℕ → Op H} (hk : ∀ᶠ n in atTop, 0 ≤ k n)
    (hb : ∀ᶠ n in atTop, 0 ≤ b n)
    (h : ∀ {p u v}, ScalePair E s p u v →
      ScalePair E s (a * p) (fun n => A n (u n)) (fun n => B n (v n))) :
    ScaleJet E s k a b (fun n _ => A n) (fun n _ => B n) := by
  refine ⟨hk, .of_forall fun n => ⟨?_,?_⟩, ?_⟩
  · exact fun {_ _} hF => ((A n).continuous.tendsto _).comp hF
  · exact fun {_ _} hF => ((B n).continuous.tendsto _).comp hF
  · intro p u v hp
    refine ⟨0,0,0,0,h hp,ScalePair.same (ScaleColumn.zero E s ?_),
      ScalePair.same (ScaleColumn.zero E s ?_),
      .of_forall fun n => ⟨ResponseExpansion.const _,ResponseExpansion.const _⟩⟩
    · filter_upwards [hk,hb,hp.actual.1] with n hn hbn hpn
      exact mul_nonneg hn (mul_nonneg hbn hpn)
    · filter_upwards [hk,hb,hp.actual.1] with n hn hbn hpn
      exact mul_nonneg hn (mul_nonneg hn (mul_nonneg hbn hpn))

theorem ScaleJet.one (E : Spectrum H) (s : ResponseScale)
    (hk : ∀ᶠ n in atTop, 0 ≤ k n) (hb : ∀ᶠ n in atTop, 0 ≤ b n) :
    ScaleJet E s k 1 b (fun _ _ => 1) (fun _ _ => 1) := by
  apply ScaleJet.constant hk hb
  intro p u v hp
  rw [one_mul]
  exact hp

end QG.Scalar.Fields
