import QG.Scalar.Laboratory.Newton.Flow.NewtonDilationCost
import QG.Scalar.Laboratory.Newton.Flow.NewtonDilationPairing
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelRules
import QG.Scalar.Laboratory.Newton.Flow.NewtonJetComposition

/-! Dilation of the strong jets of a Hamiltonian and its weak variations. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Laboratory

open Scattering QG.Scalar.Geometry.Dirichlet
open private weakNorm weakNorm_nonneg from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048

private abbrev E := ↥freeSpace

/-- Rescaling preserves the exact order-zero weak Hessian price.
Higher strong jets cost a constant uniform over the scale interval. -/
theorem newton_kernel_dilation (S : ℝ) (k : ℕ) :
    ∃ K > (0 : ℝ), ∀ {s : ℝ} (hs : 1 ≤ s), s ≤ S → ∀ {x : E} {f : E → ℝ} {A B C : ℝ},
      (∀ z, HasFDerivAt f (trialWeakPhasePair (newtonGradient f z)) z) →
      NewtonKernelJets k (newtonPhaseDilation (zero_lt_one.trans_le hs) x) f A B C →
      NewtonKernelJets k x (fun z => s⁻¹ * f (newtonPhaseDilation (zero_lt_one.trans_le hs) z))
        (K * A) (K * B) ((if k = 0 then 1 else K) * C) := by
  obtain ⟨L, hL, hCost⟩ := newton_dilation_cost S
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let K := L * L ^ k
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  intro s hs hS x f A B C hp hJets
  let hs₀ : 0 < s := zero_lt_one.trans_le hs
  let D := newtonPhaseDilation hs₀
  let Dinv := newtonPhaseDilation (inv_pos.mpr hs₀)
  let F := fun z => s⁻¹ * f (D z)
  let P := (max 1 ‖D‖) ^ k
  have hD : ‖D‖ ≤ L := (hCost hs hS).1
  have hDinv : ‖Dinv‖ ≤ L := (hCost hs hS).2
  have hP : P ≤ L ^ k := pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _))
    (max_le hL hD) _
  have hPK : P ≤ K := hP.trans (le_mul_of_one_le_left (pow_nonneg hL₀.le _) hL)
  have hPC : P ≤ if k = 0 then 1 else K := by
    by_cases hk : k = 0
    · simp only [hk, P, pow_zero, ite_eq_left, le_refl]
    · simpa only [ite_eq_right hk] using hPK
  have hInv₀ : 0 ≤ s⁻¹ := inv_nonneg.mpr hs₀.le
  have hInv : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  have hRoot : s⁻¹ * Real.sqrt s ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr hs)) hInv₀).trans_eq
      (inv_mul_cancel₀ hs₀.ne')
  have hRoot₂ : s⁻¹ * Real.sqrt s * Real.sqrt s = 1 := by
    rw [mul_assoc, ← pow_two, Real.sq_sqrt hs₀.le, inv_mul_cancel₀ hs₀.ne']
  have hWeak (v : E) : weakNorm (D v) = Real.sqrt s * weakNorm v :=
    newtonPhaseDilation_weakNorm hs₀ v
  have hPull {g : E → ℝ} {M : ℝ} (h : NewtonJets k (D x) g M) :
      NewtonJets k x (fun z => s⁻¹ * g (D z)) (s⁻¹ * (M * P)) := by
    simpa only [abs_of_nonneg hInv₀, Function.comp_apply, smul_eq_mul] using
      (h.comp_linear D).const_smul s⁻¹
  have hValue := hPull hJets.value
  have hDiff := hJets.value.smooth.differentiable (by simp)
  have hDeriv (z : E) :
      HasFDerivAt F (trialWeakPhasePair (Dinv (newtonGradient f (D z)))) z :=
    newton_dilated_pair hs₀ (hp (D z))
  have hGradient : newtonGradient F = Dinv ∘ (newtonGradient f ∘ D) :=
    funext fun z => newton_gradient_eq (hDeriv z)
  have hFirst (v : E) :
      (fun z => fderiv ℝ F z v) = fun z => s⁻¹ * fderiv ℝ f (D z) (D v) := by
    funext z
    exact DFunLike.congr_fun (((hDiff (D z)).hasFDerivAt.comp z D.hasFDerivAt).const_mul s⁻¹).fderiv v
  have hSecond (v w : E) :
      (fun z => fderiv ℝ (fderiv ℝ F) z v w) =
        fun z => s⁻¹ * fderiv ℝ (fderiv ℝ f) (D z) (D v) (D w) := by
    funext z
    rw [← newton_variation_fderiv hValue.smooth z v w, hFirst w]
    have h := (newton_variation_hasFDerivAt hJets.value.smooth (D z) (D w)).comp z D.hasFDerivAt
    exact DFunLike.congr_fun (h.const_mul s⁻¹).fderiv v
  have hA := hJets.value.nonneg
  have hB := hJets.gradient.nonneg
  have hC := hJets.nonneg
  change NewtonKernelJets k x F (K * A) (K * B) ((if k = 0 then 1 else K) * C)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hGradient]
    exact hDeriv x
  · refine hValue.mono ?_
    calc
      _ = s⁻¹ * (P * A) := by ring
      _ ≤ 1 * (K * A) := by gcongr
      _ = _ := one_mul _
  · rw [hGradient]
    have h := hJets.gradient.comp_linear D
    refine ⟨Dinv.contDiff.comp h.smooth, fun i hi => ?_⟩
    calc
      _ ≤ ‖Dinv‖ * ‖iteratedFDeriv ℝ i (newtonGradient f ∘ D) x‖ :=
        Dinv.norm_iteratedFDeriv_comp_left ((contDiff_infty.mp h.smooth i).contDiffAt) le_rfl
      _ ≤ L * (B * L ^ k) := by
        exact mul_le_mul hDinv ((h.bound i hi).trans (mul_le_mul_of_nonneg_left hP hB))
          (norm_nonneg _) hL₀.le
      _ = K * B := by dsimp only [K]; ring
  · intro v
    rw [hFirst v]
    refine (hPull (hJets.first (D v))).mono ?_
    have hv := weakNorm_nonneg v
    rw [hWeak]
    calc
      _ = (s⁻¹ * Real.sqrt s) * (P * B * weakNorm v) := by ring
      _ ≤ 1 * (K * B * weakNorm v) := by gcongr
      _ = _ := one_mul _
  · intro v w
    rw [hSecond v w]
    refine (hPull (hJets.second (D v) (D w))).mono ?_
    have hv := weakNorm_nonneg v
    have hw := weakNorm_nonneg w
    rw [hWeak, hWeak]
    calc
      _ = (s⁻¹ * Real.sqrt s * Real.sqrt s) * (P * C * weakNorm v * weakNorm w) := by ring
      _ = P * C * weakNorm v * weakNorm w := by rw [hRoot₂, one_mul]
      _ ≤ _ := by gcongr
  · exact mul_nonneg ((pow_nonneg (zero_le_one.trans (le_max_left 1 ‖D‖)) k).trans hPC) hC

end QG.Scalar.Laboratory
