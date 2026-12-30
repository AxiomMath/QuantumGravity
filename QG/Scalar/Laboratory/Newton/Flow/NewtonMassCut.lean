import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialPlanckExterior
import QG.Scalar.Fields.Transfers.MovingOrderedWaitTaylorMass
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The squared physical mass profile and its uniform energy derivatives. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open ScalarModel Fields
open private physicalProfile_smooth from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialPlanckExterior

set_option autoImplicit false

/-- The squared Taylor mass profile in physical energy per dyad. -/
def newtonMassCut (c : Constants) (a e : ℝ) : ℝ :=
  movingOrderedWaitTaylorMassProfile c a e ^ 2

/-- The mass cut is smooth to every fixed order on the whole energy line. -/
theorem newton_mass_cut_smooth (c : Constants) (a : ℝ) (n : ℕ) :
    ContDiff ℝ n (newtonMassCut c a) :=
  (physicalProfile_smooth c a n).pow 2

/-- The closed support lies in the inner collar at every positive scale. -/
theorem newton_mass_cut_support (c : Constants) {a : ℝ} (ha : 0 < a) :
    tsupport (newtonMassCut c a) ⊆ Icc (5/8 * (c.mass*a)) (7/4 * (c.mass*a)) := by
  apply closure_minimal _ isClosed_Icc
  intro e he
  have hprofile : movingOrderedWaitTaylorMassProfile c a e ≠ 0 := by
    intro hz
    exact he (by simp [newtonMassCut, hz])
  exact Ioo_subset_Icc_self (movingOrderedWaitTaylorMassProfile_support c ha hprofile)

/-- The physical mass cut has compact support at every positive scale. -/
theorem newton_mass_cut_compact (c : Constants) {a : ℝ} (ha : 0 < a) :
    HasCompactSupport (newtonMassCut c a) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (newton_mass_cut_support c ha)

private theorem massCut_dilation (c : Constants) {a : ℝ} (ha : 0 < a) :
    newtonMassCut c a = fun e => a⁻¹ ^ 2 * newtonMassCut c 1 (a⁻¹ * e) := by
  funext e
  have harg : (a⁻¹ * e) / c.mass = e / c.mass / a := by
    simp only [div_eq_mul_inv]
    ring
  simp only [newtonMassCut, movingOrderedWaitTaylorMassProfile, div_one, harg]
  rw [div_div_eq_mul_div _ (e / c.mass) a, ← mul_pow, ← mul_div_assoc]
  have hcancel (x : ℝ) : a⁻¹ * (x * a) = x := by
    rw [mul_left_comm, inv_mul_cancel₀ ha.ne', mul_one]
  rw [hcancel]

/-- At fixed order and fixed physical constants, one bound works for every
positive scale and every real energy. -/
theorem newton_mass_cut_jet_bound (c : Constants) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → ∀ e : ℝ,
      ‖iteratedDeriv n (newtonMassCut c a) e‖ ≤ C / a^(n + 2) := by
  have hCompact (k : ℕ) : HasCompactSupport (iteratedDeriv k (newtonMassCut c 1)) := by
    induction k with
    | zero =>
      simpa only [iteratedDeriv_zero] using newton_mass_cut_compact c (by norm_num : 0 < (1 : ℝ))
    | succ k hk =>
      rw [iteratedDeriv_succ]
      exact hk.deriv
  have hSmooth := newton_mass_cut_smooth c 1 n
  obtain ⟨C, hC, hbound⟩ :=
    ((hCompact n).isCompact_range (hSmooth.continuous_iteratedDeriv' n)).isBounded.exists_pos_norm_le
  refine ⟨C, hC, fun a ha e => ?_⟩
  rw [massCut_dilation c ha, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul hSmooth]
  change ‖a⁻¹ ^ 2 * (a⁻¹ ^ n * iteratedDeriv n (newtonMassCut c 1) (a⁻¹ * e))‖ ≤ _
  rw [← mul_assoc, ← pow_add, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ a⁻¹ ^ (2+n)),
    Nat.add_comm 2 n, inv_pow, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (hbound _ (mem_range_self _)) (by positivity)

end QG.Scalar.Laboratory
