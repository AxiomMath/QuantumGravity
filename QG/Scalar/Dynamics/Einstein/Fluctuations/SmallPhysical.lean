import QG.Scalar.Dynamics.Einstein.Fluctuations.SmallKick
import QG.Scalar.Dynamics.Einstein.Fluctuations.SmallQuadratic
import QG.Scalar.Dynamics.Einstein.MarkedWords.TwoQuadratics
import QG.Scalar.Fields.Operators.Extension

/-! Uniform bounded-strength propagation for a literal physical kick. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open QG.Scalar.Dynamics.Einstein
  (cut_weyl_two_quadratics small_kick_ordinary_power small_kick_quadratic_power)

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c}

/-- Both signs of a bounded-strength kick preserve the same physical cut
energy graph with an arbitrarily small power of the dilation. -/
theorem mid_small_kick (w : Field x) (a : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    (z : Label) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ s : ℝ, |s| ≤ 1 → ∀ {u y : x.H.E},
      Graph (x.F.energy.power m) (x.J.symm u) y →
      x.F.energy.graphBound m
        (x.J.symm (w.W (s • dilate L (amplitude c.hbar z)) u)) (C * L^ε * ‖y‖) := by
  let τ : ℝ := -1/c.hbar
  obtain ⟨O, hO, hOrd⟩ := small_kick_ordinary_power c S z m
  obtain ⟨P, hP, hQuadPrice⟩ := small_kick_quadratic_power a S B z m (half_pos hε) |τ|
  refine ⟨O^2*P^2, by positivity, fun {L} hL s hs {u y} hy => ?_⟩
  have hL₀ := zero_lt_one.trans_le hL
  let f := dilate L (amplitude c.hbar z)
  let g := s • f
  let Q := (a.form (shift f)).quadraticPart
  have hf : Amplitude f := dilate_valid hL₀ (amplitude_valid c.quantum z)
  have hg : Amplitude g := line_valid hf s
  have hPull := congrArg x.J.symm (field_action x a S B hx w hg (x.J.symm u))
  rw [x.J.apply_symm_apply, x.J.symm_apply_apply] at hPull
  change x.J.symm (w.W g u) = a.W S B g (x.J.symm u) at hPull
  have hQuad (t : ℝ) (v : x.H.E) :
      (a.form (shift g)).quadraticPart.action S B t v = Q.action S B (t*s) v :=
    a.wick_quadratic_smul S B hf s t v
  have hSplit : a.W S B g (x.J.symm u) =
      S.displacement (((1/3 : ℝ)*s) • f) (Q.action S B (τ*(3/4)*s)
        (S.displacement (((2/3 : ℝ)*s) • f) (Q.action S B (τ*(1/4)*s) (x.J.symm u)))) := by
    have h := cut_weyl_two_quadratics a S B hg (x.J.symm u)
    change a.W S B g (x.J.symm u) =
      S.displacement ((1/3 : ℝ) • g) ((a.form (shift g)).quadraticPart.action S B (τ*(3/4))
        (S.displacement ((2/3 : ℝ) • g) ((a.form (shift g)).quadraticPart.action S B (τ*(1/4))
          (x.J.symm u)))) at h
    rw [hQuad (τ*(3/4)), hQuad (τ*(1/4))] at h
    simpa only [g, smul_smul] using h
  have hStrength (α : ℝ) (hα : |α| ≤ 1) : |α*s| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hα hs (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hTime (α : ℝ) (hα : |α| ≤ 1) : |τ*α*s| ≤ |τ| := by
    rw [mul_assoc, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hStrength α hα)
  change x.F.energy.graphBound m (x.J.symm (w.W g u)) _
  rw [hF] at hy ⊢
  rw [hPull, hSplit]
  obtain ⟨y₁, hy₁, hn₁⟩ := hQuadPrice hL (τ*(1/4)*s) (hTime _ (by norm_num)) hy
  obtain ⟨y₂, hy₂, hn₂⟩ := hOrd hL ((2/3)*s) (hStrength _ (by norm_num)) hy₁
  obtain ⟨y₃, hy₃, hn₃⟩ := hQuadPrice hL (τ*(3/4)*s) (hTime _ (by norm_num)) hy₂
  obtain ⟨y₄, hy₄, hn₄⟩ := hOrd hL ((1/3)*s) (hStrength _ (by norm_num)) hy₃
  refine ⟨y₄, hy₄, hn₄.trans ?_⟩
  let R := L^(ε/2)
  have hPR : 0 ≤ P*R := mul_nonneg hP.le (Real.rpow_nonneg hL₀.le _)
  calc
    _ ≤ O * ((P*R) * (O * ((P*R) * ‖y‖))) := mul_le_mul_of_nonneg_left
      (hn₃.trans (mul_le_mul_of_nonneg_left
        (hn₂.trans (mul_le_mul_of_nonneg_left hn₁ hO.le)) hPR)) hO.le
    _ = (O^2*P^2) * (R*R) * ‖y‖ := by ring
    _ = _ := by
      rw [show R*R = L^ε by dsimp only [R]; rw [← Real.rpow_add hL₀, show ε/2+ε/2 = ε by ring]]

end QG.Scalar.Fields
