import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFillingFamilies
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellGeometry

/-! Select one digit count and allocation floor for the physical moving rows. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct
open QG.Canonical.BindingRanges (scale)
open scoped Topology

namespace QG.Scalar.Binding.MovingDigitSupply

open MovingFillingFamilies

/-- The prescribed increasing stage is fixed before choosing the filling bins. -/
def stage (m : ℕ) : ℕ := m + 1

theorem stage_top : Tendsto stage atTop atTop := by
  refine tendsto_atTop.mpr fun i => ?_
  exact (eventually_ge_atTop i).mono fun m hm => hm.trans (Nat.le_succ m)

def digits (m : ℕ) : ℕ := ⌊Real.exp ((4 * Real.pi - (stage m : ℝ)⁻¹) * (scale m)^2)⌋₊

theorem digits_pos (m : ℕ) : 0 < digits m := by
  have h₁ : (1 : ℝ) ≤ stage m := by
    exact_mod_cast show 1 ≤ stage m from Nat.succ_le_succ (Nat.zero_le _)
  have hi : (stage m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h₁
  have hK : 0 ≤ 4 * Real.pi - (stage m : ℝ)⁻¹ := by
    linarith [Real.pi_gt_three]
  unfold digits
  apply Nat.floor_pos.mpr
  exact Real.one_le_exp_iff.mpr (mul_nonneg hK (sq_nonneg _))

theorem digits_eq (a : Cell) :
    digits a.scaleIndex =
      ⌊Real.exp ((4 * Real.pi - (stage a.scaleIndex : ℝ)⁻¹) * a.scale^2)⌋₊ := rfl

/-- Pick a single floor for the exact entropy-size digit count and the
uniform recoil margin. Bins for opposite signs use the same representative. -/
theorem exists_floor_and_families {b : Radius} (p : Body.Calibration b) {C τ : ℝ}
    (hC : 0 < C) (hτ : τ ≤ 1 / 2048) :
    ∃ first : ℕ, 10 ≤ first ∧
      (∀ m ≥ first, Nonempty (Family p C τ m (fun _ => digits m))) ∧
      ∀ a : Cell, first ≤ a.scaleIndex → C * a.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.dyad / 2000 := by
  obtain ⟨j, hj⟩ := uniform_family_exists (τ := τ) p hC
  obtain ⟨k, hk, hmargin⟩ := MovingCellGeometry.uniform_recoil_floor hC hτ
  refine ⟨max j k, hk.trans (le_max_right _ _), ?_, ?_⟩
  · exact fun m hm => hj m ((le_max_left j k).trans hm) _
  · exact fun a ha => hmargin a ((le_max_right j k).trans ha)

end QG.Scalar.Binding.MovingDigitSupply
