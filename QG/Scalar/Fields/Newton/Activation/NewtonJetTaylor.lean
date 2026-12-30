import QG.Scalar.Fields.Newton.Activation.NewtonJetFourth
import QG.Scalar.Fields.Newton.Activation.NewtonPolynomialFourth
import QG.Scalar.Fields.Newton.Activation.NewtonInactiveExpansion

/-! Uniform polynomial substitution in a signed column. The Taylor
coefficients use the scalar at the centre. Only four local derivatives
and a spectral bound on values enter the final price. -/

noncomputable section

open Set
open scoped Polynomial

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private theorem line_cubic (p : ℝ[X]) {g : ℝ → ℝ} {a b u v : ℝ}
    (hg : HasDerivAt g a 0)
    (hb : HasDerivAt (fun r => p.eval (g 0) + deriv p.eval (g 0) * (g r - g 0) +
      u * ((g r - g 0) * (g r - g 0)) + v * ((g r - g 0) * (g r - g 0) * (g r - g 0))) b 0) :
    HasDerivAt (fun r => p.eval (g r)) b 0 := by
  have d := hg.sub_const (g 0)
  have q := d.mul d
  have h := (((hasDerivAt_const (0:ℝ) (p.eval (g 0))).fun_add
    (d.const_mul (deriv p.eval (g 0)))).fun_add (q.const_mul u)).fun_add ((q.mul d).const_mul v)
  have hp : HasDerivAt p.eval (deriv p.eval (g 0)) (g 0) := p.differentiableAt.hasDerivAt
  rw [hb.unique h]
  simp only [Pi.mul_apply, sub_self, mul_zero, zero_mul, zero_add, add_zero]
  exact hp.comp 0 hg

/-- A single bound for all polynomials satisfying the stage jet tests.
The operator spectrum can extend outside the derivative collar when
the scalar lies in the half collar. -/
theorem newton_jet_taylor {H : Hilbert} (S : Sectors H) (c : Constants)
    {d B : ℝ} (hd : 0 < d) (hB : 0 ≤ B) (C : ℝ) :
    ∃ D ≥ (1 : ℝ), ∀ (p : ℝ[X]) {L R : ℝ} {f : Amp} {T : Op H} {t : Amp → ℝ},
      1 ≤ L → NewtonSignedJet S c L f T t C → IsSelfAdjoint T → ‖T‖ ≤ R →
      |t f| ≤ d → (R ≤ d ∨ |t f| ≤ d / 2) →
      (∀ s ∈ Icc (-R) R, |p.eval s| ≤ B) →
      (∀ i ≤ 4, ∀ s ∈ Icc (-d) d, |iteratedDeriv i p.eval s| ≤ B) →
      NewtonSignedJet S c L f (Polynomial.aeval T p) (fun y => p.eval (t y)) D := by
  obtain ⟨K,hK,taylor⟩ := newton_polynomial_taylor hd hB
  let A := C + d
  let J := newtonJetFactor S c
  let Q := J*A*A
  let M := 32*A*A
  let E := K*(32*M*M)
  let P := K + K*A + K*Q + K*(J*Q*A)
  refine ⟨max 1 (max B (P + E)), le_max_left _ _, ?_⟩
  intro p L R f T t hL jet hT hR ht hMid hp hDeriv
  obtain ⟨u,v,h₀,h₁,h₂,h₃,err⟩ := taylor p ht hMid hp hDeriv
  have hK₀ := zero_le_one.trans hK
  obtain ⟨op,col⟩ := newton_polynomial_fourth hT hR p hK₀ hB hp err
  let s := t - fun _ => t f
  let Y := T - t f • 1
  have centre : NewtonSignedJet S c L f Y s A :=
    jet.sub ((NewtonSignedJet.const S c L f (t f)).mono ht)
  have square := centre.mul centre hL
  have cube := square.mul centre hL
  have h₀' := (NewtonSignedJet.const S c L f (p.eval (t f))).mono h₀
  have h₁' := (centre.smul (deriv p.eval (t f))).mono
    (mul_le_mul_of_nonneg_right h₁ centre.nonneg)
  have h₂' := (square.smul u).mono (mul_le_mul_of_nonneg_right h₂ square.nonneg)
  have h₃' := (cube.smul v).mono (mul_le_mul_of_nonneg_right h₃ cube.nonneg)
  have cubic := ((h₀'.add h₁').add h₂').add h₃'
  have hA := centre.nonneg
  have hE : 0 ≤ E := by unfold E M; positivity
  have hError := centre.fourth (sub_self _) hL
  have h := cubic.approx op hE (by
    intro G V w
    refine (col _).trans ((mul_le_mul_of_nonneg_left (hError w) hK₀).trans_eq ?_)
    exact (mul_assoc _ _ _).symm)
  refine (h.mono (le_max_right 1 (max B (P + E)))).revalue ?_ ?_
  · simp [s]
  intro g hg hw b hb
  obtain ⟨_, _, _, _, _, line, _⟩ := jet
  have d₀ := line.deriv g hg hw
  refine line_cubic p (u := u) (v := v) d₀ ?_
  simpa only [s, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply,
    zero_smul, add_zero] using hb

end QG.Scalar.Fields
