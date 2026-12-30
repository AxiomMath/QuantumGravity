import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourExpShell
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-! Bounded evolution with a decreasing exponential energy weight. -/

noncomputable section

open Set NormedSpace
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel

variable {H : Hilbert}

local instance closingColourFlowRat : NormedAlgebra ℚ (Op H) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

/-- The relative form commutator propagates the exponential norm for
either signed time. The half-energy in the form is the same operator
whose adjoint square generates the weight. -/
theorem rareReturn_closing_colour_exp_contraction
    (A J : Op H) (hA : IsSelfAdjoint A) {C θ₀ : ℝ} (hC : 0 ≤ C) (hθ₀ : 0 ≤ θ₀)
    (hBound : ∀ θ ∈ Icc (0 : ℝ) θ₀, ∀ x y : H.E,
      let G := exp (θ • (J.adjoint * J))
      ‖⟪x, G (A y) - A (G y)⟫_ℂ‖ ≤ C*θ * (‖J x‖ * ‖J (G y)‖))
    (τ : ℝ) (u : H.E) :
    ‖exp ((θ₀ * Real.exp (-(|τ| * C))) • (J.adjoint * J))
        (exp (τ • (Complex.I • A)) u)‖ ≤ ‖exp (θ₀ • (J.adjoint * J)) u‖ := by
  let : InnerProductSpace ℝ H.E := InnerProductSpace.rclikeToReal ℂ H.E
  let κ := |τ| * C
  let θ (s : ℝ) := θ₀ * Real.exp (-κ*s)
  let B := J.adjoint * J
  let T := τ • (Complex.I • A)
  let G (s : ℝ) := exp (θ s • B)
  let U (s : ℝ) := exp (s • T)
  let v (s : ℝ) := U s u
  let z (s : ℝ) := G s (v s)
  have hκ : 0 ≤ κ := mul_nonneg (abs_nonneg _) hC
  have hθD (s : ℝ) : HasDerivAt θ (-κ*θ s) s := by
    have h := (((hasDerivAt_id s).const_mul (-κ)).exp).const_mul θ₀
    rw [show -κ*θ s = θ₀ * (Real.exp (-κ*s) * (-κ*1)) by
      dsimp only [θ]
      ring]
    exact h
  have hθI (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : θ s ∈ Icc (0 : ℝ) θ₀ := by
    refine ⟨mul_nonneg hθ₀ (Real.exp_nonneg _), ?_⟩
    exact mul_le_of_le_one_right hθ₀
      (Real.exp_le_one_iff.mpr (by exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ) hs.1))
  have hGD (s : ℝ) : HasDerivAt G ((-κ*θ s) • (B * G s)) s := by
    exact (hasDerivAt_exp_smul_const' (𝕂 := ℝ) B (θ s)).scomp s (hθD s)
  have hvD (s : ℝ) : HasDerivAt v (T (v s)) s := by
    have h := ((ContinuousLinearMap.apply ℂ H.E u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      s (hasDerivAt_exp_smul_const' (𝕂 := ℝ) T s)
    exact h
  have hzD (s : ℝ) : HasDerivAt z ((-κ*θ s) • B (z s) + G s (T (v s))) s := by
    let R := ContinuousLinearMap.restrictScalarsL ℂ H.E H.E ℝ ℝ
    have hR := R.hasFDerivAt.comp_hasDerivAt s (hGD s)
    have h := hR.clm_apply (hvD s)
    exact h
  have hSelf (v : H.E) : (⟪v, A v⟫_ℂ).im = 0 := by
    have hAdj : A.adjoint = A := hA.star_eq
    have h : ⟪v, A v⟫_ℂ = conj ⟪v, A v⟫_ℂ := by
      rw [inner_conj_symm]
      conv_lhs => rw [← ContinuousLinearMap.adjoint_inner_left, hAdj]
    have hi := congrArg Complex.im h
    rw [Complex.conj_im] at hi
    linarith
  have hRe (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      (⟪z s, (-κ*θ s) • B (z s) + G s (T (v s))⟫_ℂ).re ≤ 0 := by
    have hClip : (⟪z s,B (z s)⟫_ℂ).re = ‖J (z s)‖^2 := by
      change (⟪z s,J.adjoint (J (z s))⟫_ℂ).re = _
      rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      norm_cast
    have hError := hBound (θ s) (hθI s hs) (z s) (v s)
    change ‖⟪z s,G s (A (v s)) - A (z s)⟫_ℂ‖ ≤
      C*θ s * (‖J (z s)‖ * ‖J (z s)‖) at hError
    let err := ⟪z s,G s (A (v s)) - A (z s)⟫_ℂ
    have hExpand : ⟪z s, G s (T (v s))⟫_ℂ =
        (τ : ℂ) * (Complex.I * (err + ⟪z s,A (z s)⟫_ℂ)) := by
      change ⟪z s, G s (τ • (Complex.I • A (v s)))⟫_ℂ = _
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, map_smul,
        inner_smul_right, inner_smul_right]
      simp only [err, inner_sub_right, sub_add_cancel]
      rfl
    have hTerm : ((τ : ℂ) * (Complex.I * (err + ⟪z s,A (z s)⟫_ℂ))).re ≤
        κ*θ s * ‖J (z s)‖^2 := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.I_re, Complex.I_im, one_mul, zero_sub, Complex.add_im, hSelf, add_zero]
      calc
        τ * -err.im ≤ |τ * -err.im| := le_abs_self _
        _ ≤ |τ| * ‖err‖ := by
          rw [abs_mul, abs_neg]
          exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm err) (abs_nonneg _)
        _ ≤ _ := (mul_le_mul_of_nonneg_left hError (abs_nonneg _)).trans_eq (by
          dsimp only [κ]
          ring)
    have hDamp : (⟪z s, (-κ*θ s) • B (z s)⟫_ℂ).re = (-κ*θ s) * ‖J (z s)‖^2 := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]
      change (((-κ*θ s : ℝ) : ℂ) * ⟪z s, B (z s)⟫_ℂ).re = _
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hClip]
    rw [inner_add_right, Complex.add_re, hDamp, hExpand]
    linarith
  have hDeriv (s : ℝ) :
      HasDerivAt (fun s => ‖z s‖^2)
        (2 * (⟪z s, (-κ*θ s) • B (z s) + G s (T (v s))⟫_ℂ).re) s := by
    have h := (hzD s).norm_sq
    rw [real_inner_eq_re_inner ℂ] at h
    exact h
  have hAnti : AntitoneOn (fun s => ‖z s‖^2) (Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun s _ => (hDeriv s).continuousAt.continuousWithinAt)
      (fun s _ => (hDeriv s).differentiableAt.differentiableWithinAt)
    intro s hs
    rw [(hDeriv s).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hRe s (interior_subset hs))
  have h := hAnti (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num) (by norm_num)
  have hN : ‖z 1‖ ≤ ‖z 0‖ := by
    nlinarith only [h, norm_nonneg (z 0), norm_nonneg (z 1)]
  simpa only [z, G, v, U, B, T, θ, κ, mul_one, mul_zero, Real.exp_zero, zero_smul, one_smul,
    exp_zero, one_apply_eq_self] using hN

end QG.Scalar.Fields
