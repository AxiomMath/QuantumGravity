import QG.Scalar.Fields.Reconstruction.StrongSourceODE
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Order.ProjIcc

/-! Correct the moving symplectic form on the finite terminal list in the
operator norm on its original real coefficient Hilbert space. -/

noncomputable section

open Set
open scoped NNReal
open QG.Scalar.Fields

namespace QG.Scalar.Evaporation.TerminalSymplecticPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private abbrev ROp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E →L[ℝ] E

private def adjointCLM : ROp E →L[ℝ] ROp E :=
  { toFun := ContinuousLinearMap.adjoint
    map_add' := map_add ContinuousLinearMap.adjoint
    map_smul' := fun r A => by simp
    cont := ContinuousLinearMap.adjoint.continuous }

/-- Moving congruence by the original row form. The same continuously
differentiable correction has a dimension-free operator norm bound. -/
theorem exists_congruence (Ω Ω' K : ℝ → ROp E) (c : ℝ≥0)
    (hΩ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Ω (Ω' t) t)
    (hK : Continuous K) (hc : ∀ t, ‖K t‖ ≤ c)
    (hCompatibility : ∀ t ∈ Icc (0 : ℝ) 1,
      (K t).adjoint * Ω t + Ω' t + Ω t * K t = 0) :
    ∃ D : ℝ → ROp E, D 0 = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt D (K t * D t) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (D t).adjoint * Ω t * D t = Ω 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ‖D t - 1‖ ≤ gronwallBound 0 c c t := by
  let A (t : ℝ) := ContinuousLinearMap.mul ℝ (ROp E) (K t)
  have hAc (u : ROp E) : Continuous (fun t => A t u) := hK.mul continuous_const
  have hA (t : ℝ) : ‖A t‖ ≤ c := (ContinuousLinearMap.opNorm_mul_apply_le _ _ _).trans (hc t)
  obtain ⟨v, hv, hDeriv, hSize⟩ := boundedLinearODE_on_Icc A K zero_le_one (0 : ROp E) c c hAc hK hA hc
  let D (t : ℝ) := v t + 1
  have hD0 : D 0 = 1 := by simp [D, hv]
  have hD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt D (K t * D t) t := by
    simpa only [D, A, ContinuousLinearMap.mul_apply', mul_add, mul_one] using (hDeriv t ht).add_const 1
  have hAdj (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => (D s).adjoint) ((K t * D t).adjoint) t :=
    (adjointCLM (E := E)).hasFDerivAt.comp_hasDerivAt t (hD t ht)
  let W (t : ℝ) := (D t).adjoint * Ω t * D t
  have hW (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt W 0 t := by
    have hd := ((hAdj t ht).mul (hΩ t ht)).mul (hD t ht)
    apply hd.congr_deriv
    rw [← ContinuousLinearMap.star_eq_adjoint, star_mul, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint]
    calc
      _ = (D t).adjoint * ((K t).adjoint * Ω t + Ω' t + Ω t * K t) * D t := by noncomm_ring
      _ = 0 := by rw [hCompatibility t ht, mul_zero, zero_mul]
  have hConst := constant_of_has_deriv_right_zero
    (fun t ht => (hW t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hW t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
  refine ⟨D, hD0, hD, fun t ht => ?_, fun t ht => ?_⟩
  · have h := hConst t ht
    dsimp only [W] at h
    rw [hD0] at h
    simpa only [← ContinuousLinearMap.star_eq_adjoint, star_one, one_mul, mul_one] using h
  · simpa only [D, add_sub_cancel_right, sub_zero, norm_zero] using hSize t ht

/-- The inverse of the moving skew form gives the half-speed correcting
generator with the exact sign dictated by the congruence equation. -/
theorem compatibility_of_skew_inverse (Ω Ω' B : ROp E)
    (hΩ : Ω.adjoint = -Ω) (hΩ' : Ω'.adjoint = -Ω')
    (hL : Ω * B = 1) :
    let K := (-(1 / 2) : ℝ) • (B * Ω')
    K.adjoint * Ω + Ω' + Ω * K = 0 := by
  have hLeft : B.adjoint * Ω = -1 := by
    have h := congrArg star hL
    rw [star_mul, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      hΩ, mul_neg, star_one] at h
    exact neg_eq_iff_eq_neg.mp h
  have hRight : (B * Ω').adjoint * Ω = Ω' := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_mul, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint, hΩ']
    simp only [neg_mul, mul_assoc, hLeft, mul_neg_one, neg_neg]
  dsimp only
  change star ((-(1 / 2) : ℝ) • (B * Ω')) * Ω + Ω' +
    Ω * ((-(1 / 2) : ℝ) • (B * Ω')) = 0
  rw [star_smul, star_trivial, ContinuousLinearMap.star_eq_adjoint, smul_mul_assoc, hRight,
    mul_smul_comm, ← mul_assoc Ω B, hL, one_mul]

  module

/-- Inverting the perturbed real form has a uniform cost independent
of the size of the ordinary detector list. -/
theorem unit_and_inverse_bound (J : (ROp E)ˣ) (Ω : ROp E)
    (hNear : ‖((↑J⁻¹ : ROp E) * (Ω - J))‖ ≤ 1 / 2) :
    IsUnit Ω ∧ ‖Ring.inverse Ω‖ ≤ 2 * ‖(↑J⁻¹ : ROp E)‖ := by
  let M : ROp E := (↑J⁻¹ : ROp E) * (Ω - ↑J)
  have hM : ‖M‖ ≤ 1 / 2 := hNear
  have hEq : (↑J : ROp E) * (1 - (-M)) = Ω := by
    rw [sub_neg_eq_add, mul_add, mul_one]
    dsimp only [M]
    rw [← mul_assoc, J.mul_inv, one_mul, add_sub_cancel]
  have hUnit : IsUnit Ω := by
    let U := Units.oneSub (-M) (by rw [norm_neg]; exact hM.trans_lt (by norm_num))
    exact ⟨J * U, hEq⟩
  let B := Ring.inverse Ω
  have hB : Ω * B = 1 := Ring.mul_inverse_cancel Ω hUnit
  have hLinear : B = (↑J⁻¹ : ROp E) - M * B := by
    have heq : (↑J : ROp E) * B + (Ω - ↑J) * B = 1 := by rw [← add_mul, add_sub_cancel, hB]
    have h := congrArg (fun A : ROp E => (↑J⁻¹ : ROp E) * A) heq
    simp only [mul_add, ← mul_assoc (↑J⁻¹ : ROp E) (↑J : ROp E), J.inv_mul, one_mul,
      mul_one, ← mul_assoc (↑J⁻¹ : ROp E) (Ω - ↑J)] at h
    change B + M * B = (↑J⁻¹ : ROp E) at h
    exact eq_sub_of_add_eq h
  have hBound : ‖B‖ ≤ ‖(↑J⁻¹ : ROp E)‖ + ‖M‖ * ‖B‖ := by
    calc
      ‖B‖ = ‖(↑J⁻¹ : ROp E) - M * B‖ := congrArg norm hLinear
      _ ≤ ‖(↑J⁻¹ : ROp E)‖ + ‖M * B‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add le_rfl (norm_mul_le M B)
  exact ⟨hUnit, by linarith [hBound, mul_le_mul_of_nonneg_right hM (norm_nonneg B)]⟩

/-- The closed-interval congruence for a uniformly small perturbation of
the original symplectic form. The correction is driven by the genuine
inverse of the moving form and its derivative. -/
theorem exists_correction (J : (ROp E)ˣ) (Ω Ω' : ℝ → ROp E) (a : ℝ≥0)
    (hStart : Ω 0 = J)
    (hΩ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Ω (Ω' t) t)
    (hDeriv : ContinuousOn Ω' (Icc (0 : ℝ) 1))
    (hSkew : ∀ t ∈ Icc (0 : ℝ) 1, (Ω t).adjoint = -Ω t ∧ (Ω' t).adjoint = -Ω' t)
    (hNear : ∀ t ∈ Icc (0 : ℝ) 1, ‖(↑J⁻¹ : ROp E) * (Ω t - J)‖ ≤ 1 / 2)
    (hBound : ∀ t ∈ Icc (0 : ℝ) 1, ‖Ω' t‖ ≤ a) :
    let c : ℝ := ‖(↑J⁻¹ : ROp E)‖ * a
    ∃ D : ℝ → ROp E, D 0 = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt D (((-(1 / 2) : ℝ) • (Ring.inverse (Ω t) * Ω' t)) * D t) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (D t).adjoint * Ω t * D t = J) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ‖D t - 1‖ ≤ gronwallBound 0 c c t := by
  let c : ℝ≥0 := ⟨‖(↑J⁻¹ : ROp E)‖ * a, by positivity⟩
  let K₀ (t : ℝ) := (-(1 / 2) : ℝ) • (Ring.inverse (Ω t) * Ω' t)
  let K (t : ℝ) := K₀ ((projIcc 0 1 zero_le_one t : Icc (0 : ℝ) 1) : ℝ)
  have hAgree (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : K t = K₀ t := by
    simp only [K, projIcc_of_mem _ ht]
  have hInvCont : ContinuousOn (fun t => Ring.inverse (Ω t)) (Icc (0 : ℝ) 1) := by
    intro t ht
    obtain ⟨u, hu⟩ := (unit_and_inverse_bound J (Ω t) (hNear t ht)).1
    have h := NormedRing.inverse_continuousAt u
    rw [hu] at h
    exact h.comp_continuousWithinAt ((hΩ t ht).continuousAt.continuousWithinAt)
  have hCont : Continuous K := (continuousOn_iff_continuous_domRestrict.mp
    ((hInvCont.mul hDeriv).const_smul (-(1 / 2) : ℝ))).comp continuous_projIcc
  have hc (t : ℝ) : ‖K t‖ ≤ c := by
    let s := projIcc 0 1 (show (0 : ℝ) ≤ 1 from zero_le_one) t
    change ‖K₀ s‖ ≤ c
    obtain ⟨_, hinv⟩ := unit_and_inverse_bound J (Ω s) (hNear s s.property)
    have hNorm : ‖Ring.inverse (Ω s) * Ω' s‖ ≤ (2 * ‖(↑J⁻¹ : ROp E)‖) * a :=
      (norm_mul_le _ _).trans
        (mul_le_mul hinv (hBound s s.property) (norm_nonneg _) (by positivity))
    dsimp only [K₀]
    rw [norm_smul, Real.norm_eq_abs, show |(-(1 / 2) : ℝ)| = 1 / 2 by norm_num]
    exact (mul_le_mul_of_nonneg_left hNorm (by norm_num)).trans_eq (by
      change (1 / 2 : ℝ) * (2 * ‖(↑J⁻¹ : ROp E)‖ * a) = ‖(↑J⁻¹ : ROp E)‖ * a
      ring)
  obtain ⟨D, hD0, hD, hPreserve, hSize⟩ := exists_congruence Ω Ω' K c hΩ hCont hc (by
    intro t ht
    rw [hAgree t ht]
    obtain ⟨hW, hDot⟩ := hSkew t ht
    exact compatibility_of_skew_inverse _ _ _ hW hDot
      (Ring.mul_inverse_cancel _ (unit_and_inverse_bound J (Ω t) (hNear t ht)).1))
  refine ⟨D, hD0, fun t ht => ?_, fun t ht => (hPreserve t ht).trans hStart, hSize⟩
  simpa only [hAgree t ht, K₀] using hD t ht

end QG.Scalar.Evaporation.TerminalSymplecticPath
