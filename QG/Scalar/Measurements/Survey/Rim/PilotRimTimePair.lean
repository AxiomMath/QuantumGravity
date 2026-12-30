import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.Prod

/-! The two-date imaginary pairing and its Hessian on the product with the maximum norm. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open ContinuousLinearMap Filter Set
open scoped InnerProductSpace Topology

set_option autoImplicit false

local notation "p₁" => ContinuousLinearMap.fst ℝ ℝ ℝ
local notation "p₂" => ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem rimTime_pair_derivative {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {u v : ℝ → E} {u' v' : E} {p : ℝ × ℝ}
    (hu : HasDerivAt u u' p.1) (hv : HasDerivAt v v' p.2) :
    HasFDerivAt (fun s : ℝ × ℝ => (⟪u s.1,v s.2⟫_ℂ).im)
      ((⟪u',v p.2⟫_ℂ).im • p₁ + (⟪u p.1,v'⟫_ℂ).im • p₂) p := by
  have dU := hu.hasFDerivAt.comp p (p₁).hasFDerivAt
  have dV := hv.hasFDerivAt.comp p (p₂).hasFDerivAt
  have h := Complex.imCLM.hasFDerivAt.comp p (dU.inner ℂ dV)
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro s
  change (⟪u p.1,s.2 • v'⟫_ℂ + ⟪s.1 • u',v p.2⟫_ℂ).im =
    (⟪u',v p.2⟫_ℂ).im*s.1 + (⟪u p.1,v'⟫_ℂ).im*s.2
  simp only [Complex.add_im, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left,
    inner_smul_real_right]
  simp only [RCLike.ofReal_eq_complex_ofReal, smul_eq_mul, Complex.im_ofReal_mul]
  ring

private theorem rimTime_im_inner_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : E) : ‖(⟪u,v⟫_ℂ).im‖ ≤ ‖u‖*‖v‖ := by
  rw [Real.norm_eq_abs]
  exact (Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _)

private theorem rimTime_row_bound (a b : ℝ) : ‖a • p₁ + b • p₂‖ ≤ ‖a‖ + ‖b‖ := by
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_smul a p₁).trans_le (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..)))
    ((norm_smul b p₂).trans_le (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..))))

/-- Bound the time Hessian by the two diagonal pairings and the two mixed pairings. -/
theorem pilotRimTime_pairHessian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {I : Set ℝ} (hI : IsOpen I)
    (g₀ g₁ g₂ : ℝ → E)
    (d₀ : ∀ t ∈ I, HasDerivAt g₀ (g₁ t) t)
    (d₁ : ∀ t ∈ I, HasDerivAt g₁ (g₂ t) t)
    {A B C : ℝ} (h₀ : ∀ t ∈ I, ‖g₀ t‖ ≤ A) (h₁ : ∀ t ∈ I, ‖g₁ t‖ ≤ B)
    (h₂ : ∀ t ∈ I, ‖g₂ t‖ ≤ C) :
    let q := fun p : ℝ × ℝ => (⟪g₀ p.1,g₀ p.2⟫_ℂ).im
    ∀ p ∈ I ×ˢ I, DifferentiableAt ℝ q p ∧ DifferentiableAt ℝ (fderiv ℝ q) p ∧
      ‖fderiv ℝ (fderiv ℝ q) p‖ ≤ 2*(A*C + B^2) := by
  intro q p hp
  let a := fun s : ℝ × ℝ => (⟪g₁ s.1,g₀ s.2⟫_ℂ).im
  let b := fun s : ℝ × ℝ => (⟪g₀ s.1,g₁ s.2⟫_ℂ).im
  let A' := (⟪g₂ p.1,g₀ p.2⟫_ℂ).im • p₁ + (⟪g₁ p.1,g₁ p.2⟫_ℂ).im • p₂
  let B' := (⟪g₁ p.1,g₁ p.2⟫_ℂ).im • p₁ + (⟪g₀ p.1,g₂ p.2⟫_ℂ).im • p₂
  have dq (s : ℝ × ℝ) (hs : s ∈ I ×ˢ I) : HasFDerivAt q (a s • p₁ + b s • p₂) s :=
    rimTime_pair_derivative (d₀ s.1 hs.1) (d₀ s.2 hs.2)
  have da : HasFDerivAt a A' p := rimTime_pair_derivative (d₁ p.1 hp.1) (d₀ p.2 hp.2)
  have db : HasFDerivAt b B' p := rimTime_pair_derivative (d₀ p.1 hp.1) (d₁ p.2 hp.2)
  have hGradient : HasFDerivAt (fderiv ℝ q) (A'.smulRight p₁ + B'.smulRight p₂) p := by
    apply ((da.smul_const p₁).add (db.smul_const p₂)).congr_of_eventuallyEq
    filter_upwards [(hI.prod hI).mem_nhds hp] with s hs
    exact (dq s hs).fderiv
  refine ⟨(dq p hp).differentiableAt,hGradient.differentiableAt,?_⟩
  have hPair {u v : E} {a b : ℝ} (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ b) :
      ‖(⟪u,v⟫_ℂ).im‖ ≤ a*b :=
    (rimTime_im_inner_bound u v).trans (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu))
  have hL : ‖A'‖ ≤ A*C + B^2 := by
    calc
      _ ≤ ‖(⟪g₂ p.1,g₀ p.2⟫_ℂ).im‖ + ‖(⟪g₁ p.1,g₁ p.2⟫_ℂ).im‖ := rimTime_row_bound _ _
      _ ≤ C*A + B*B := add_le_add (hPair (h₂ p.1 hp.1) (h₀ p.2 hp.2))
        (hPair (h₁ p.1 hp.1) (h₁ p.2 hp.2))
      _ = _ := by ring
  have hR : ‖B'‖ ≤ A*C + B^2 := by
    calc
      _ ≤ ‖(⟪g₁ p.1,g₁ p.2⟫_ℂ).im‖ + ‖(⟪g₀ p.1,g₂ p.2⟫_ℂ).im‖ := rimTime_row_bound _ _
      _ ≤ B*B + A*C := add_le_add (hPair (h₁ p.1 hp.1) (h₁ p.2 hp.2))
        (hPair (h₀ p.1 hp.1) (h₂ p.2 hp.2))
      _ = _ := by ring
  rw [hGradient.fderiv]
  calc
    _ ≤ ‖A'.smulRight p₁‖ + ‖B'.smulRight p₂‖ := norm_add_le (A'.smulRight p₁) (B'.smulRight p₂)
    _ = ‖A'‖*‖p₁‖ + ‖B'‖*‖p₂‖ := by rw [norm_smulRight_apply, norm_smulRight_apply]
    _ ≤ ‖A'‖ + ‖B'‖ := add_le_add
      (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..))
      (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..))
    _ ≤ _ := by simpa only [two_mul] using add_le_add hL hR

end QG.Scalar.Measurements.Stations
