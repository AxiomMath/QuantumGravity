import QG.Scalar.Fields.Newton.Activation.NewtonJetLinear
import QG.Scalar.Fields.Newton.Activation.NewtonSignedJet

/-! Linear operations on the physical signed expansion. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields.NewtonSignedJet

open ScalarModel Boson

set_option autoImplicit false

variable {H : Hilbert} {S : Sectors H} {c : Constants}
    {L C B : ℝ} {f : Amp} {T Y : Op H} {t y : Amp → ℝ}

theorem nonneg (h : NewtonSignedJet S c L f T t C) : 0 ≤ C := by
  obtain ⟨_, _, _, _, bound, _⟩ := h
  exact (norm_nonneg _).trans bound.op

theorem mono (h : NewtonSignedJet S c L f T t C) (hCB : C ≤ B) :
    NewtonSignedJet S c L f T t B := by
  obtain ⟨D, U, Q, Z, bound, line, im⟩ := h
  exact ⟨D, U, Q, Z, bound.mono hCB, line.mono hCB,
    fun v => (im v).trans (mul_le_mul_of_nonneg_right hCB (sq_nonneg _))⟩

/-- Restriction to valid labels preserves the signed derivative because
the full line in every smooth direction consists of valid labels. -/
theorem congr (h : NewtonSignedJet S c L f T t C) (hf : Amplitude f)
    (hw : ∀ k, Amplitude (weightAmp (labelWeight k) f))
    (eq : ∀ z, Amplitude z → (∀ k, Amplitude (weightAmp (labelWeight k) z)) → t z = y z) :
    NewtonSignedJet S c L f T y C := by
  obtain ⟨D, U, Q, Z, bound, line, im⟩ := h
  rw [eq f hf hw] at bound
  refine ⟨D, U, Q, Z, bound, ⟨line.valid, line.weighted, line.price, line.stone, ?_⟩, im⟩
  intro g hg hgw
  refine (line.deriv g hg hgw).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
  refine (eq _ (amplitude_add hf (line_valid hg r)) (fun k => ?_)).symm
  have he : weightAmp (labelWeight k) (f + r • g) =
      weightAmp (labelWeight k) f + r • weightAmp (labelWeight k) g := by
    funext q
    simp only [weightAmp, Pi.add_apply, Pi.smul_apply, smul_add]
    rw [smul_comm]
  rw [he]
  exact amplitude_add (hw k) (line_valid (hgw k) r)

theorem const (S : Sectors H) (c : Constants) (L : ℝ) (f : Amp) (b : ℝ) :
    NewtonSignedJet S c L f (b • 1) (fun _ => b) |b| := by
  refine ⟨0, 0, 0, 0, NewtonJetBounds.const _ _ _, (NewtonJetLine.const S f b).mono
    (abs_nonneg _), ?_⟩
  intro v
  simp only [LinearMap.zero_apply, Submodule.coe_zero, inner_zero_right, Complex.zero_im, abs_zero]
  positivity

theorem add (h : NewtonSignedJet S c L f T t C) (k : NewtonSignedJet S c L f Y y B) :
    NewtonSignedJet S c L f (T + Y) (t + y) (C + B) := by
  obtain ⟨D, U, Q, Z, bound, line, im⟩ := h
  obtain ⟨D', U', Q', Z', bound', line', im'⟩ := k
  refine ⟨D+D', U+U', Q+Q', Z+Z', bound.add bound', line.add line', ?_⟩
  intro v
  rw [LinearMap.add_apply, Submodule.coe_add, inner_add_right, Complex.add_im, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (im v) (im' v))

theorem smul (h : NewtonSignedJet S c L f T t C) (a : ℝ) :
    NewtonSignedJet S c L f (a • T) (a • t) (|a| * C) := by
  obtain ⟨D, U, Q, Z, bound, line, im⟩ := h
  refine ⟨a • D, (a : ℂ) • U, (a : ℂ) • Q, (a : ℂ) • Z,
    bound.smul a, line.smul a, ?_⟩
  intro v
  simp only [LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (im v) (abs_nonneg _)

theorem sub (h : NewtonSignedJet S c L f T t C) (k : NewtonSignedJet S c L f Y y B) :
    NewtonSignedJet S c L f (T - Y) (t - y) (C + B) := by
  simpa only [neg_one_smul, abs_neg, abs_one, one_mul, sub_eq_add_neg] using
    h.add (k.smul (-1))

end QG.Scalar.Fields.NewtonSignedJet
