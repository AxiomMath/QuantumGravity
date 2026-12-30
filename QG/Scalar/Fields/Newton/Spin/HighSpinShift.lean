import QG.Scalar.Fields.Newton.Spin.NewtonSpinInsert

/-! Symmetry and coherent translation of the degree-two spin symbol. -/

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

/-- The polarized two-spin insertion and a symmetric one-spin coefficient
give the same linear term in the translated coherent symbol. -/
theorem high_spin_shift (u : ℝ) (X : ValidAmp → NewtonSpin 1) (Z : ValidAmp → NewtonSpin 2)
    (P : ValidAmp → NewtonSpin 1 →L[ℂ] NewtonSpin 2)
    (C : NewtonSpin 1 →L[ℂ] NewtonSpin 1) (H : NewtonSpin 2)
    (hC : C.adjoint = C)
    (hX : ∀ x z : ValidAmp, X ⟨x.1+z.1, amplitude_add x.2 z.2⟩ = X x + X z)
    (hZ : ∀ x z : ValidAmp,
      Z ⟨x.1+z.1, amplitude_add x.2 z.2⟩ = Z x + Z z + P x (X z))
    (hP : ∀ x, P x (X x) = (2 : ℂ) • Z x) :
    let Y := fun x => (P x).adjoint H + C (X x)
    let F := fun a b => (u : ℂ)^2 *
      (⟪Z a, H⟫_ℂ + ⟪H, Z b⟫_ℂ + ⟪X a, C (X b)⟫_ℂ)
    (∀ x z, (⟪Y x, X z⟫_ℂ).re = (⟪Y z, X x⟫_ℂ).re) ∧
      ∀ (x : ValidAmp) (g : Amp),
        (∀ z : ValidAmp, pairAmp g z.val = (-Complex.I) * (u : ℂ)^2 * ⟪Y x, X z⟫_ℂ) →
        ∀ a b : ValidAmp,
          F ⟨a.val+x.val, amplitude_add a.2 x.2⟩ ⟨b.val+x.val, amplitude_add b.2 x.2⟩ - F a b =
            (-Complex.I) * (pairAmp a.val g - pairAmp g b.val) +
              (((pairAmp x.val g).im : ℝ) : ℂ) := by
  intro Y F
  have hPol (x z : ValidAmp) : P x (X z) = P z (X x) := by
    have h : Z ⟨x.val+z.val, amplitude_add x.2 z.2⟩ =
        Z ⟨z.val+x.val, amplitude_add z.2 x.2⟩ :=
      congrArg Z (Subtype.ext (add_comm x.val z.val))
    rw [hZ x z, hZ z x, add_comm (Z z) (Z x)] at h
    exact add_left_cancel h
  have hInnerC (x z : ValidAmp) : ⟪C (X x), X z⟫_ℂ = ⟪X x, C (X z)⟫_ℂ := by
    simpa only [hC] using C.adjoint_inner_left (X z) (X x)
  have hRight (x z : ValidAmp) :
      ⟪Y x, X z⟫_ℂ = ⟪H, P x (X z)⟫_ℂ + ⟪X x, C (X z)⟫_ℂ := by
    dsimp only [Y]
    rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left, hInnerC]
  have hLeft (x z : ValidAmp) :
      ⟪X z, Y x⟫_ℂ = ⟪P x (X z), H⟫_ℂ + ⟪X z, C (X x)⟫_ℂ := by
    dsimp only [Y]
    rw [inner_add_right, ContinuousLinearMap.adjoint_inner_right]
  constructor
  · intro x z
    have hc : (⟪X x, C (X z)⟫_ℂ).re = (⟪X z, C (X x)⟫_ℂ).re := by
      rw [← hInnerC x z, ← inner_conj_symm (C (X x)) (X z), Complex.conj_re]
    rw [hRight x z, hRight z x, hPol x z]
    simp only [Complex.add_re, hc]
  · intro x g hPair a b
    have hc : (⟪X x, C (X x)⟫_ℂ).im = 0 := by
      have h := congrArg Complex.im ((inner_conj_symm (C (X x)) (X x)).trans (hInnerC x x))
      rw [Complex.conj_im] at h
      linarith only [h]
    have hDiag : ((⟪Y x, X x⟫_ℂ).re : ℂ) =
        ⟪Z x, H⟫_ℂ + ⟪H, Z x⟫_ℂ + ⟪X x, C (X x)⟫_ℂ := by
      rw [hRight, hP, inner_smul_right, ← inner_conj_symm (Z x) H]
      apply Complex.ext
      · simp [Complex.add_re, two_mul]
        rw [← inner_conj_symm (Z x) H, Complex.conj_re]
      · simp [Complex.add_im, hc]
        rw [← inner_conj_symm (Z x) H, Complex.conj_im, neg_add_cancel]
    have hTranslate :
        F ⟨a.val+x.val, amplitude_add a.2 x.2⟩ ⟨b.val+x.val, amplitude_add b.2 x.2⟩ - F a b =
          (u : ℂ)^2 * (⟪X a, Y x⟫_ℂ + ⟪Y x, X b⟫_ℂ + ((⟪Y x, X x⟫_ℂ).re : ℂ)) := by
      rw [hDiag, hLeft x a, hRight x b]
      dsimp only [F]
      rw [hZ a x, hZ b x, hX a x, hX b x, hPol a x, hPol b x]
      simp only [inner_add_left, inner_add_right, map_add]
      ring
    have hPairLeft (z : ValidAmp) : pairAmp z.val g =
        Complex.I * (u : ℂ)^2 * ⟪X z, Y x⟫_ℂ := by
      rw [← pair_conj g z.val, hPair z]
      simp only [map_mul, map_neg, Complex.conj_I, neg_neg, map_pow,
        Complex.conj_ofReal, inner_conj_symm]
    have hScalar : (((pairAmp x.val g).im : ℝ) : ℂ) =
        (u : ℂ)^2 * ((⟪Y x, X x⟫_ℂ).re : ℂ) := by
      rw [← pair_conj g x.val, Complex.conj_im, hPair x, mul_assoc, neg_mul,
        Complex.neg_im, Complex.I_mul_im, neg_neg, ← Complex.ofReal_pow,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.ofReal_mul]
    rw [hTranslate, hPairLeft a, hPair b, hScalar]
    linear_combination ((u : ℂ)^2 * (⟪X a, Y x⟫_ℂ + ⟪Y x, X b⟫_ℂ)) * Complex.I_sq

end QG.Scalar.Fields
