import QG.Scalar.Scattering.Collision.Generators.OrdinaryDilation

/-! A uniform upper bound for the dimensionless transfer parameters. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Boson

variable {r s : ℕ}

theorem ordinary_normalized_transfer_le (p : Shell r) (q : Shell s)
    (hm : 0 < invariantMass (total p)) (hc : total p = total q)
    (S : Finset (PairIndex r s)) :
    |squareMass (signedLegs p q) S| / (invariantMass (total p))^2 ≤
      2 * ((r+s : ℕ) : ℝ)^2 := by
  let m := invariantMass (total p)
  have hP := ordinary_total_future_of_mass_pos p hm
  let B := inverseBoost (pairBoost (total p) hP)
  let p₀ := momentumMap B ∘ p
  let q₀ := momentumMap B ∘ q
  have hp₀ : total p₀ = (m, 0) :=
    (ordinary_total_momentumMap B p).trans (rest_totalMomentum _ hP)
  have hq₀ : total q₀ = (m, 0) := by
    rw [show q₀ = momentumMap B ∘ q by rfl, ordinary_total_momentumMap, ← hc]
    exact (ordinary_total_momentumMap B p).symm.trans hp₀
  let Y := ∑ a ∈ S, signedLegs p₀ q₀ a
  have hleg (a : PairIndex r s) : ‖signedLegs p₀ q₀ a‖ ≤ m := by
    cases a with
    | inl a =>
      change ‖nullVec (p₀ a)‖ ≤ m
      simpa [nullVec, Prod.norm_def, abs_of_nonneg (norm_nonneg (p₀ a))] using
        ordinary_norm_le_rest_mass p₀ hp₀ a
    | inr a =>
      change ‖-nullVec (q₀ a)‖ ≤ m
      simpa [nullVec, Prod.norm_def, abs_of_nonneg (norm_nonneg (q₀ a))] using
        ordinary_norm_le_rest_mass q₀ hq₀ a
  have hY : ‖Y‖ ≤ (r+s : ℕ) * m := by
    unfold Y
    calc
      _ ≤ ∑ a ∈ S, ‖signedLegs p₀ q₀ a‖ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ S, m := Finset.sum_le_sum fun a _ => hleg a
      _ ≤ _ := by
        have hcard : S.card ≤ r+s := by
          simpa [PairIndex] using Finset.card_le_univ S
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hm.le
  have htime : |Y.1| ≤ ‖Y‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
  have hspace : ‖Y.2‖ ≤ ‖Y‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  apply (div_le_iff₀ (sq_pos_of_pos hm)).mpr
  rw [← squareMass_lorentz B, ← ordinary_signedLegs_momentumMap, squareMass]
  change |minkowski Y Y| ≤ _
  rw [minkowski, real_inner_self_eq_norm_sq]
  have ha : |Y.1|^2 ≤ (((r+s : ℕ) : ℝ)*m)^2 :=
    pow_le_pow_left₀ (abs_nonneg _) (htime.trans hY) _
  have hb : ‖Y.2‖^2 ≤ (((r+s : ℕ) : ℝ)*m)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hspace.trans hY) _
  rw [sq_abs] at ha
  exact abs_le.mpr ⟨by nlinarith only [ha, sq_nonneg ‖Y.2‖],
    by nlinarith only [hb, sq_nonneg Y.1]⟩

end QG.Scalar.Scattering
