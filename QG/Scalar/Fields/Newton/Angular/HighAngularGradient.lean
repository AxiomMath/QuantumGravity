import QG.Scalar.Fields.Newton.Angular.HighDirectionalGradient
import QG.Scalar.Laboratory.Newton.Flow.NewtonCutPair

/-! Weak derivative bounds and spectral support for the physical angular gradient. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Fields

open QG.Scalar.Laboratory Scattering Geometry.Dirichlet
open private weakNorm weakNorm_nonneg weakHilbert
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private weakHilbert_injective
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinLocalizationAdjoint
open private trialWeakPhasePair_left_injective
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledGradientPullback
open private weak_norm_of_tests from QG.Scalar.Fields.Newton.Angular.HighDirectionalGradient

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private abbrev E := ↥freeSpace

private local instance {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup

private local instance {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] F) := ContinuousLinearMap.toNormedSpace

private theorem gradient_cut {g : E → ℝ} (hp : NewtonKernelPair g) (N : ℕ)
    (hCut : g ∘ newtonCut N = g) (x : E) :
    newtonCut N (newtonGradient g x) = newtonGradient g x := by
  have hAt := (hp (newtonCut N x)).comp x (newtonCut N).hasFDerivAt
  rw [hCut] at hAt
  have hPair (v : E) :
      trialWeakPhasePair (newtonGradient g x) v =
        trialWeakPhasePair (newtonGradient g (newtonCut N x)) (newtonCut N v) :=
    DFunLike.congr_fun ((hp x).unique hAt) v
  apply trialWeakPhasePair_left_injective
  intro v
  rw [newtonCut_pair, hPair (newtonCut N v), newtonCut_idem, ← hPair v]

/-- A scalar invariant under a spectral cutoff has its physical gradient
and its first two derivatives valued in the same cutoff range. -/
theorem high_angular_gradient_cut {g : ↥freeSpace → ℝ} (hp : NewtonKernelPair g)
    (hG : ContDiff ℝ ∞ (newtonGradient g)) (N : ℕ) (hCut : g ∘ newtonCut N = g) (x : ↥freeSpace) :
    newtonCut N (newtonGradient g x) = newtonGradient g x ∧
    (∀ v, newtonCut N (fderiv ℝ (newtonGradient g) x v) =
      fderiv ℝ (newtonGradient g) x v) ∧
    ∀ v w, newtonCut N (fderiv ℝ (fderiv ℝ (newtonGradient g)) x v w) =
      fderiv ℝ (fderiv ℝ (newtonGradient g)) x v w := by
  have hEq : newtonCut N ∘ newtonGradient g = newtonGradient g :=
    funext (gradient_cut hp N hCut)
  have hIterated (n : ℕ) (v : Fin n → E) :
      newtonCut N (iteratedFDeriv ℝ n (newtonGradient g) x v) =
        iteratedFDeriv ℝ n (newtonGradient g) x v := by
    have h := (newtonCut N).iteratedFDeriv_comp_left
      (contDiff_infty.mp hG n).contDiffAt (x := x) le_rfl
    rw [hEq] at h
    exact (DFunLike.congr_fun h v).symm
  refine ⟨gradient_cut hp N hCut x, fun v => ?_, fun v w => ?_⟩
  · simpa only [iteratedFDeriv_one_apply] using hIterated 1 (fun _ => v)
  · have h := hIterated 2 ![v, w]
    rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply] at h
    exact h

/-- Testing an iterated gradient derivative adds the pairing vector in
the last scalar derivative slot. -/
private theorem gradient_pair_test {g : E → ℝ} (hp : NewtonKernelPair g)
    (hG : ContDiff ℝ ∞ (newtonGradient g)) (x : E) {n : ℕ} (v : Fin n → E) (w : E) :
    trialWeakPhasePair (iteratedFDeriv ℝ n (newtonGradient g) x v) w =
      iteratedFDeriv ℝ (n + 1) g x (Fin.snoc v w) := by
  have hF : fderiv ℝ g = trialWeakPhasePair ∘ newtonGradient g :=
    funext fun z => (hp z).fderiv
  rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last, hF,
    trialWeakPhasePair.iteratedFDeriv_comp_left (contDiff_infty.mp hG n).contDiffAt le_rfl]
  rfl

private theorem weak_multilinear_bound {n : ℕ} {C : ℝ}
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ) (hC : 0 ≤ C)
    (hUnit : ∀ v, (∀ i, weakNorm (v i) ≤ 1) → |D v| ≤ C) (v : Fin n → E) :
    |D v| ≤ C * ∏ i, weakNorm (v i) := by
  have hNonneg : 0 ≤ ∏ i, weakNorm (v i) := Finset.prod_nonneg fun i _ => weakNorm_nonneg _
  by_cases hZero : ∃ i, weakNorm (v i) = 0
  · obtain ⟨i, hi⟩ := hZero
    have hVi : v i = 0 := weakHilbert_injective ((norm_eq_zero.mp hi).trans (map_zero _).symm)
    rw [D.map_coord_zero i hVi, abs_zero]
    exact mul_nonneg hC hNonneg
  let r (i : Fin n) := weakNorm (v i)
  have hr (i : Fin n) : 0 < r i := (weakNorm_nonneg _).lt_of_ne fun h => hZero ⟨i, h.symm⟩
  let z (i : Fin n) := (r i)⁻¹ • v i
  have hz (i : Fin n) : weakNorm (z i) ≤ 1 := by
    change ‖weakHilbert ((r i)⁻¹ • v i)‖ ≤ 1
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr i).le)]
    change (r i)⁻¹ * r i ≤ 1
    rw [inv_mul_cancel₀ (hr i).ne']
  have he : (fun i => r i • z i) = v := by
    funext i
    change r i • ((r i)⁻¹ • v i) = v i
    rw [smul_smul, mul_inv_cancel₀ (hr i).ne', one_smul]
  calc
    |D v| = |D (fun i => r i • z i)| := by rw [he]
    _ = (∏ i, r i) * |D z| := by
      rw [D.map_smul_univ, smul_eq_mul, abs_mul, abs_of_nonneg hNonneg]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hUnit z hz) hNonneg).trans_eq (mul_comm _ _)

/-- Scalar tests through order three bound the weak norm of the gradient
and both variations, with one weak norm factor per input direction. -/
theorem high_angular_gradient_weak {g : ↥freeSpace → ℝ} (hp : NewtonKernelPair g)
    (hG : ContDiff ℝ ∞ (newtonGradient g)) (x : ↥freeSpace) {C : ℝ} (hC : 0 ≤ C)
    (hTests : ∀ k ≤ 3, ∀ v : Fin k → ↥freeSpace, (∀ i, weakNorm (v i) ≤ 1) →
      |iteratedFDeriv ℝ k g x v| ≤ C) :
    weakNorm (newtonGradient g x) ≤ C ∧
    (∀ v, weakNorm (fderiv ℝ (newtonGradient g) x v) ≤ C * weakNorm v) ∧
    ∀ v w, weakNorm (fderiv ℝ (fderiv ℝ (newtonGradient g)) x v w) ≤
      C * weakNorm v * weakNorm w := by
  have hBound {n : ℕ} (hn : n ≤ 2) (v : Fin n → E) :
      weakNorm (iteratedFDeriv ℝ n (newtonGradient g) x v) ≤ C * ∏ i, weakNorm (v i) := by
    have hNonneg : 0 ≤ C * ∏ i, weakNorm (v i) :=
      mul_nonneg hC (Finset.prod_nonneg fun i _ => weakNorm_nonneg _)
    suffices h : _ ≤ (C * ∏ i, weakNorm (v i)) / 1 by simpa only [div_one] using h
    apply weak_norm_of_tests zero_lt_one hNonneg
    intro w hw
    rw [gradient_pair_test hp hG]
    have h := weak_multilinear_bound (iteratedFDeriv ℝ (n + 1) g x) hC
      (hTests _ (by omega)) (Fin.snoc v w)
    rw [Fin.prod_univ_castSucc, Fin.snoc_last, ← mul_assoc] at h
    simp only [Fin.snoc_castSucc] at h
    exact h.trans (mul_le_of_le_one_right hNonneg hw)
  refine ⟨?_, fun v => ?_, fun v w => ?_⟩
  · simpa only [iteratedFDeriv_zero_apply, Finset.univ_eq_empty, Finset.prod_empty, mul_one] using
      hBound (n := 0) (by omega) Fin.elim0
  · simpa only [iteratedFDeriv_one_apply, Fin.prod_univ_one] using
      hBound (n := 1) (by omega) (fun _ => v)
  · have h := hBound (n := 2) le_rfl ![v, w]
    rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply, Fin.prod_univ_two, ← mul_assoc] at h
    exact h

end QG.Scalar.Fields
