import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseCubicDisplacement
import QG.Scalar.Dynamics.Einstein.Response.ResponseCurveIncrement

/-! Relative displaced frames along an inverse-scale response increment. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields

set_option autoImplicit false

/-- At a point within the half-width interval, the displaced frame along
an inverse-scale increment differs by a cubic relative displacement and
a unit phase. Both orientations of the relative displacement have the
same uniform cubic expansion contract. -/
theorem ResponseCurve.displacement {c : Constants} {x : Realized c} (w : Field x)
    {S : Sectors x.H} (hF : x.F = S.fock c.hbar) {s : ResponseScale} {G b : ℕ → ℝ}
    {y : ℕ → ℝ → Amp} (h : ResponseCurve G y) (hG : ∀ n, 1 ≤ G n)
    (hSlow : subpower atTop s.L G 0) (hb : ∀ᶠ n in atTop, |b n| ≤ responseWidth (G n)/2) :
    ∃ V : ℕ → ℝ → Unitary x.H x.H,
      ScaleCubic x.F.energy s V ∧ ScaleCubic x.F.energy s (fun n t => (V n t).symm) ∧
      (∀ n v, V n 0 v = v) ∧
      ∀ᶠ n in atTop, ∀ t : ℝ, |t| ≤ (s.L n)⁻¹ →
        ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ v,
          scaleDisplacement S (s.L n) (y n (b n+t)) v =
            z • scaleDisplacement S (s.L n) (y n (b n)) (V n t v) := by
  obtain ⟨d, e, r, hd, he, hIncrement⟩ := h.increment hG s.large hSlow hb
  let V := fun n (t : ℝ) => ((S.displacement (t^3 • (s.L n • r n t))).trans
    (S.displacement (t^2 • (s.L n • e n)))).trans (S.displacement (t • (s.L n • d n)))
  have hRest : ∀ᶠ n in atTop, ∀ t : ℝ, |t| ≤ (s.L n)⁻¹ → Amplitude (r n t) ∧
      Amplitude (weightAmp (labelWeight 1) (r n t)) ∧
      normAmp (weightAmp (labelWeight 1) (r n t)) ≤ s.L n :=
    hIncrement.mono fun n hn t ht => by
      obtain ⟨_, hr, hWeight, hNorm, _⟩ := hn t ht
      exact ⟨hr, hWeight, hNorm⟩
  obtain ⟨hV, hInv, hZero⟩ := scale_cubic_displaced_lines w hF hd he hRest
  refine ⟨V, hV, hInv, hZero, ?_⟩
  have hb' : ∀ᶠ n in atTop, |b n| < responseWidth (G n) :=
    hb.mono fun n hn => hn.trans_lt (half_lt_self (response_width_pos (hG n)))
  filter_upwards [h.regular, hb', hd.valid, he.valid, hIncrement]
    with n hReg hb hd he hIncrement t ht
  obtain ⟨hValue, hr, _, _, hEq⟩ := hIncrement t ht
  exact displaced_polynomial_phase S (s.L n) t (hReg _ hb).1 hValue hd.1 he.1 hr hEq

end QG.Scalar.Dynamics.Einstein
