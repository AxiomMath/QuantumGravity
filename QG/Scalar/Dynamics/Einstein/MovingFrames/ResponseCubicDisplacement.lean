import QG.Scalar.Dynamics.Einstein.Fluctuations.DisplacedPolynomial
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseCubicFlat
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseCubicLines
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseCubicProduct

/-! Cubic estimates and the scalar phase of a relative Weyl displacement. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1300000

private theorem scale_cubic_congr {H : Hilbert} {E : Spectrum H} {s : ResponseScale}
    {U V : ℕ → ℝ → Unitary H H} (h : ScaleCubic E s U)
    (hUV : ∀ᶠ n in atTop, ∀ t : ℝ, U n t = V n t) : ScaleCubic E s V := by
  refine ⟨?_, ?_⟩
  · filter_upwards [h.strong, hUV] with n hn hUV
    rw [← funext hUV]
    exact hn
  · intro u hu
    obtain ⟨d, e, ⟨j, hj⟩, hd, he, k, hBound⟩ := h.expand hu
    have hAtZero : ScaleColumn E s (fun n => (s.L n)^j) (fun n => V n 0 (u n)) :=
      hj.congr (hUV.mono fun n hn => congrArg (fun W : Unitary H H => W (u n)) (hn 0))
    refine ⟨d, e, ⟨j, hAtZero⟩, hd, he, ⟨k, ?_⟩⟩
    filter_upwards [hBound, hUV] with n hBound hUV t ht
    simpa only [hUV] using hBound t ht

/-- The three ordered displacement factors and their inverse have cubic
remainders on the full inverse-scale strength window. -/
theorem scale_cubic_displaced_lines {c : Constants} {x : Realized c} {s : ResponseScale}
    (w : Field x) {S : Sectors x.H} (hF : x.F = S.fock c.hbar)
    {d e : ℕ → Amp} {r : ℕ → ℝ → Amp} (hd : ScaleLabel s.L d) (he : ScaleLabel s.L e)
    (hr : ∀ᶠ n in atTop, ∀ t : ℝ, |t| ≤ (s.L n)⁻¹ → Amplitude (r n t) ∧
      Amplitude (weightAmp (labelWeight 1) (r n t)) ∧
      normAmp (weightAmp (labelWeight 1) (r n t)) ≤ s.L n) :
    let V := fun n (t : ℝ) => ((S.displacement (t^3 • (s.L n • r n t))).trans
      (S.displacement (t^2 • (s.L n • e n)))).trans (S.displacement (t • (s.L n • d n)))
    ScaleCubic x.F.energy s V ∧ ScaleCubic x.F.energy s (fun n t => (V n t).symm) ∧
      ∀ n u, V n 0 u = u := by
  intro V
  obtain ⟨h₃, g₃⟩ := displacement_cubic_flat hr S hF
  have h₁ := (ordinary_cubic_lines w hF hd 1).1
  have h₂ := (ordinary_cubic_lines w hF he 1).2
  have g₁ := (ordinary_cubic_lines w hF hd (-1)).1
  have g₂ := (ordinary_cubic_lines w hF he (-1)).2
  refine ⟨?_, ?_, ?_⟩
  · simpa only [one_mul] using (h₃.trans h₂).trans h₁
  · apply scale_cubic_congr (g₁.trans (g₂.trans g₃))
    filter_upwards [hd.valid, he.valid] with n hd he
    intro t
    simp only [V, LinearIsometryEquiv.symm_trans,
      S.displacement_symm (line_valid (line_valid hd.1 _) _),
      S.displacement_symm (line_valid (line_valid he.1 _) _),
      neg_mul, one_mul, neg_smul]
  · intro n u
    simp only [V, LinearIsometryEquiv.trans_apply, zero_pow (by decide : 3 ≠ (0 : ℕ)),
      zero_pow (by decide : 2 ≠ (0 : ℕ)), zero_smul, S.displacement_zero]

end QG.Scalar.Fields
