import QG.Scalar.Scattering.Collision.Mixed.MixedAdjustmentSmoothness
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment
import QG.Scalar.Scattering.Collision.Generators.FixedTotalSignedTrialWickSecant

/-! The normalized Picard coordinate and the physical log-mass
coordinate use the same rest fibre. -/

noncomputable section
open Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private physicalRestCentre physicalRestCentre_massParameter
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment
open private restTrialPoint from QG.Scalar.Scattering.Collision.Generators.FixedTotalSignedTrialWickSecant

theorem physicalRestCentre_exp_eq_restTrialPoint (c : Constants) (x : ℝ) :
    physicalRestCentre c ⟨Real.exp x, Real.exp_pos x⟩ = restTrialPoint c x := by
  let t : PositiveMassParameter := ⟨Real.exp x, Real.exp_pos x⟩
  have hm : 0 < c.mass * Real.sqrt t.val := mul_pos (planck_pos c) (Real.sqrt_pos.mpr t.property)
  have h := physicalRestCentre_massParameter c t
  change c.G * invariantMass (c.mass * Real.sqrt t.val, 0) ^ 2 / c.hbar = Real.exp x at h
  rw [invariantMass_rest _ hm.le, ← logCollision_exp_logMass c x] at h
  have hSq : (c.mass * Real.sqrt t.val)^2 = Real.exp (logMassOfLogCollision c x)^2 :=
    mul_left_cancel₀ c.gravity.ne' (mul_right_cancel₀ c.quantum.ne'
      ((div_eq_div_iff c.quantum.ne' c.quantum.ne').mp h))
  have hEq : c.mass * Real.sqrt t.val = Real.exp (logMassOfLogCollision c x) := by
    simpa only [abs_of_pos hm, abs_of_pos (Real.exp_pos (logMassOfLogCollision c x))] using
      (sq_eq_sq_iff_abs_eq_abs _ _).mp hSq
  apply Subtype.ext
  exact Prod.ext hEq rfl

/-- Undo the normalization used in the Picard metric without changing
the logarithmic variable of the generator jets. -/
theorem mixedAdjustmentProfile_comp_exp_eq {T : ℝ} (r : MixedAdjustmentTrial T) :
    (fun x => mixedAdjustmentProfile r (Real.exp x)) =
      fun x => Real.exp ((3/2 : ℝ) * x) * mixedAdjustmentLogProfile r x := by
  funext x
  rw [mixedAdjustmentProfile_pos r ⟨Real.exp x, Real.exp_pos x⟩]
  simp only [mixedAdjustmentLogProfile, mixedProfileWeight,
    Real.exp_mul, mul_comm (3/2 : ℝ) x]

/-- Bounded derivatives in the normalized coordinate carry the original
(t^{3/2}) weight to each physical profile derivative. -/
theorem exists_mixedAdjustmentPhysicalLogJet_bound {T : ℝ} (r : MixedAdjustmentTrial T)
    (k : ℕ) (hr : ContDiff ℝ k (mixedAdjustmentLogProfile r)) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j ≤ k, ∀ x, ‖iteratedDeriv j (mixedAdjustmentLogProfile r) x‖ ≤ B) :
    ContDiff ℝ k (fun x => mixedAdjustmentProfile r (Real.exp x)) ∧
      ∃ C ≥ (0 : ℝ), ∀ j ≤ k, ∀ x,
        ‖iteratedDeriv j (fun y => mixedAdjustmentProfile r (Real.exp y)) x‖ ≤
          C * Real.exp ((3/2 : ℝ)*x) := by
  rw [mixedAdjustmentProfile_comp_exp_eq]
  have hE : ContDiff ℝ k (fun x => Real.exp ((3/2 : ℝ)*x)) := by fun_prop
  refine ⟨hE.mul hr, B * (5/2 : ℝ)^k, by positivity, ?_⟩
  intro j hj x
  have hj' : (j : WithTop ℕ∞) ≤ k := by exact_mod_cast hj
  rw [iteratedDeriv_fun_mul (hE.of_le hj').contDiffAt (hr.of_le hj').contDiffAt]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) *
        ((3/2 : ℝ)^i * Real.exp ((3/2 : ℝ)*x)) * B := by
      apply Finset.sum_le_sum
      intro i hi
      rw [show iteratedDeriv i (fun y => Real.exp ((3/2 : ℝ)*y)) x =
          (3/2 : ℝ)^i * Real.exp ((3/2 : ℝ)*x) from congrFun (iteratedDeriv_exp_const_mul i _) x]
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.norm_of_nonneg (by positivity : 0 ≤ (3/2 : ℝ)^i * Real.exp ((3/2 : ℝ)*x))]
      exact mul_le_mul_of_nonneg_left (h _ (by omega) x) (by positivity)
    _ = (B * (5/2 : ℝ)^j) * Real.exp ((3/2 : ℝ)*x) := by
      have he := add_pow (3/2 : ℝ) 1 j
      simp only [one_pow, mul_one] at he
      rw [show (5/2 : ℝ) = (3/2 : ℝ) + 1 by norm_num, he,
        Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := by gcongr; norm_num

end QG.Scalar.Scattering
