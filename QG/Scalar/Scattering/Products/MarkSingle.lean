import QG.Scalar.Scattering.Products.MarkComplex
import QG.Scalar.Scattering.Products.SingleOperator

/-! Complexified marks preserve the free single and the count projections. -/

noncomputable section

namespace QG.Scalar.Scattering

open ScalarModel Boson
open private realAmplitude_valid imagAmplitude_valid from QG.Scalar.Scattering.Products.MarkComplex

variable {c : Constants} {x : Realized c}

theorem markComplex_single (p : Packets x) (j : MarkKind) {g : Amp} (hg : Amplitude g) :
    markComplex j p.single g = p.single g := by
  have hComponent {u : Amp} (hu : Amplitude u) : markComponent j p.single u = p.single u := by
    have hImag : (-Complex.I) • p.single (Complex.I • u) = p.single u := by
      rw [single_smul p hu, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    cases j with
    | real => rfl
    | imaginary => exact hImag
    | both =>
      rw [markComponent, hImag, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  have hsplit : Complex.I • imagAmplitude g + realAmplitude g = g := by
    have hI : Complex.I * (-Complex.I / 2) = (2 : ℂ)⁻¹ := by
      rw [← mul_div_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_div]
    simp only [realAmplitude, imagAmplitude, RCLike.real_smul_eq_coe_smul (K := ℂ),
      RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_inv, Complex.ofReal_ofNat, smul_smul, hI, ← smul_add]
    rw [show g - realMate g + (g + realMate g) = (2 : ℂ) • g by
      rw [two_smul]
      abel, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  rw [markComplex, hComponent (realAmplitude_valid hg), hComponent (imagAmplitude_valid hg),
    add_comm, ← single_linear p (imagAmplitude_valid hg) (realAmplitude_valid hg), hsplit]

theorem markComplex_map (T : Op x.H) (d e : Amp → x.H.E)
    (h : ∀ g, Amplitude g → T (d g) = e g) (j : MarkKind) {g : Amp} (hg : Amplitude g) :
    T (markComplex j d g) = markComplex j e g := by
  have hComponent {u : Amp} (hu : Amplitude u) :
      T (markComponent j d u) = markComponent j e u := by
    have hReal := h u hu
    have hImag := h (Complex.I • u) (amplitude_smul _ hu)
    cases j <;> simp only [markComponent, RCLike.real_smul_eq_coe_smul (K := ℂ),
      map_smul, map_add, hReal, hImag]
  simp only [markComplex, map_add, map_smul, hComponent (realAmplitude_valid hg),
    hComponent (imagAmplitude_valid hg)]

theorem markComplex_counts (p : Packets x) (d : Amp → x.H.E)
    (h : ∀ g, Amplitude g → x.F.number.P {1} (d g) = p.single g ∧ finiteCount x 2 (d g))
    (j : MarkKind) {g : Amp} (hg : Amplitude g) :
    x.F.number.P {1} (markComplex j d g) = p.single g ∧ finiteCount x 2 (markComplex j d g) := by
  refine ⟨(markComplex_map (x.F.number.P {1}) d p.single
    (fun f hf => (h f hf).1) j hg).trans (markComplex_single p j hg), ?_⟩
  exact markComplex_map (x.F.number.P (Set.Iic (2 : ℝ))) d d (fun f hf => (h f hf).2) j hg

end QG.Scalar.Scattering
