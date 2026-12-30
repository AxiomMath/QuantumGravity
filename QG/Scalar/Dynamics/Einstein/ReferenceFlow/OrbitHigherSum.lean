import QG.Scalar.Laboratory.Newton.Flow.NewtonJets
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinLocalizationAdjoint

/-! Weak Hessian jet prices for the sum over the two active rows. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Dynamics.Einstein

open Scattering Geometry.Dirichlet QG.Scalar.Laboratory
open private weakHilbert weakNorm weakNorm_nonneg
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private weakHilbert_injective
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinLocalizationAdjoint

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

private theorem orbit_higher_unit_test (v : E) : ∃ a : E, weakNorm a ≤ 1 ∧ v = weakNorm v • a := by
  by_cases hZero : weakNorm v = 0
  · have hv : v = 0 :=
      weakHilbert_injective ((norm_eq_zero.mp hZero).trans (map_zero _).symm)
    exact ⟨0, by simp [weakNorm], by simp [hv]⟩
  · have hPos := lt_of_le_of_ne' (weakNorm_nonneg v) hZero
    refine ⟨(weakNorm v)⁻¹ • v, ?_, ?_⟩
    · change ‖weakHilbert ((weakNorm v)⁻¹ • v)‖ ≤ 1
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hPos.le)]
      exact (inv_mul_cancel₀ hZero).le
    · rw [smul_smul, mul_inv_cancel₀ hZero, one_smul]

/-- Unit weak Hessian tests on each of at most two rows give the
bilinear weak Hessian jet estimate of their sum. -/
theorem orbit_higher_sum {k : ℕ} {x : E} {C : ℝ} (hC : 0 ≤ C)
    (B : Finset ℕ) (hB : B.card ≤ 2) (f : ℕ → E → ℝ)
    (hRows : ∀ i ∈ B, ContDiff ℝ ∞ (f i) ∧ ∀ v w, weakNorm v ≤ 1 → weakNorm w ≤ 1 →
      NewtonJets k x (fun z => fderiv ℝ (fderiv ℝ (f i)) z v w) C) :
    ∀ v w, NewtonJets k x (fun z => fderiv ℝ (fderiv ℝ (fun y => ∑ i ∈ B, f i y)) z v w)
      (2*C*weakNorm v*weakNorm w) := by
  intro v w
  let g (i : ℕ) (z : E) := fderiv ℝ (fderiv ℝ (f i)) z v w
  have hFirst : fderiv ℝ (fun y => ∑ i ∈ B, f i y) = ∑ i ∈ B, fderiv ℝ (f i) := by
    funext z
    rw [Finset.sum_apply]
    exact fderiv_fun_sum fun i hi => ((hRows i hi).1.differentiable (by simp)).differentiableAt
  have hSum : (fun z => fderiv ℝ (fderiv ℝ (fun y => ∑ i ∈ B, f i y)) z v w) =
      fun z => ∑ i ∈ B, g i z := by
    funext z
    have hDiff (i : ℕ) (hi : i ∈ B) : DifferentiableAt ℝ (fderiv ℝ (f i)) z :=
      ((hRows i hi).1.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
    rw [hFirst, fderiv_sum (A := fun i => fderiv ℝ (f i)) (𝕜 := ℝ) (u := B) (x := z) hDiff]
    simp only [sum_apply, g]
  obtain ⟨v₀, hv₀, hv⟩ := orbit_higher_unit_test v
  obtain ⟨w₀, hw₀, hw⟩ := orbit_higher_unit_test w
  let P := C*weakNorm v*weakNorm w
  have hP : 0 ≤ P := mul_nonneg (mul_nonneg hC (weakNorm_nonneg _)) (weakNorm_nonneg _)
  have hJet (i : ℕ) (hi : i ∈ B) : NewtonJets k x (g i) P := by
    let a := weakNorm v * weakNorm w
    have ha : 0 ≤ a := mul_nonneg (weakNorm_nonneg _) (weakNorm_nonneg _)
    have hScale : g i = fun z => a • fderiv ℝ (fderiv ℝ (f i)) z v₀ w₀ := by
      funext z
      calc
        _ = fderiv ℝ (fderiv ℝ (f i)) z (weakNorm v • v₀) (weakNorm w • w₀) :=
          congrArg₂ (fun v w => fderiv ℝ (fderiv ℝ (f i)) z v w) hv hw
        _ = _ := by simp only [map_smul, smul_apply, smul_smul, a, mul_comm]
    rw [hScale]
    have hScaled := ((hRows i hi).2 v₀ w₀ hv₀ hw₀).const_smul a
    simpa only [abs_of_nonneg ha, a, P, mul_comm (weakNorm v * weakNorm w) C, mul_assoc] using hScaled
  rw [hSum]
  refine ⟨ContDiff.sum fun i hi => (hJet i hi).smooth, fun j hj => ?_⟩
  rw [iteratedFDeriv_fun_sum_apply fun i hi =>
    (contDiff_infty.mp (hJet i hi).smooth j).contDiffAt]
  have hCount : (B.card : ℝ) ≤ 2 := by exact_mod_cast hB
  calc
    _ ≤ ∑ i ∈ B, ‖iteratedFDeriv ℝ j (g i) x‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ B, P := Finset.sum_le_sum fun i hi => (hJet i hi).bound j hj
    _ = (B.card : ℝ)*P := by simp
    _ ≤ 2*P := mul_le_mul_of_nonneg_right hCount hP
    _ = 2*C*weakNorm v*weakNorm w := by dsimp only [P]; ring

end QG.Scalar.Dynamics.Einstein
