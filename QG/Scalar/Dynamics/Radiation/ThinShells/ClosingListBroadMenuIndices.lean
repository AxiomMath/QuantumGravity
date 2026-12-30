import QG.Scalar.Dynamics.Einstein.Opening.OpeningSymbol

/-! Finite index menus for bounded scales and scale bounds for each meeting index. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Einstein

set_option autoImplicit false

/-- An upper bound on the scale gives one finite menu for the meeting
index and both retained shell lists. -/
theorem broad_menu_indices (c : Constants) (d : ℕ) (B : ℝ) :
    ∃ I : Finset ℕ, ∀ {l : ℝ}, 1 ≤ l → l ≤ B →
      ∀ {j : ℕ}, c.mass*r j ≤ 8*l →
        ∀ {z : Bool} {M T : Finset ℕ}, OpeningRetained d j z l M T →
          j ∈ I ∧ M ⊆ I ∧ T ⊆ I := by
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hGrowth : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hGrowth.eventually_gt_atTop (max (8*B/c.mass) (B^32)))
  have hBelow {i : ℕ} (hi : r i ≤ max (8*B/c.mass) (B^32)) : i < n :=
    lt_of_not_ge fun hni => (not_lt_of_ge hi) (hn i hni)
  refine ⟨Finset.range n, ?_⟩
  intro l hl hB j hj z M T hRetained
  have hWindow : r j ≤ 8*B/c.mass := by
    apply (le_div_iff₀ hMass).mpr
    rw [mul_comm (r j)]
    exact hj.trans (mul_le_mul_of_nonneg_left hB (by norm_num))
  have hPower : l^32 ≤ B^32 := pow_le_pow_left₀ (zero_le_one.trans hl) hB 32
  have hShell {i : ℕ} (hi : r (d+i) ≤ l^32) : i ∈ Finset.range n := by
    have hi' := hBelow (hi.trans (hPower.trans (le_max_right _ _)))
    exact Finset.mem_range.mpr (by omega)
  refine ⟨Finset.mem_range.mpr (hBelow (hWindow.trans (le_max_left _ _))), ?_, ?_⟩
  · intro i hi
    exact hShell (hRetained.near hi).2
  · intro i hi
    exact hShell (hRetained.far hi).2

/-- The lower meeting bound gives a ceiling on the scale depending only
on the meeting index. -/
theorem broad_menu_limits (c : Constants) :
    ∃ N : ℕ → ℕ, ∀ {l : ℝ}, 1 ≤ l →
      ∀ {j : ℕ}, l^(99/100:ℝ)/8 ≤ c.mass*r j → ⌈l⌉₊ ≤ N j := by
  refine ⟨fun j => ⌈(8*(c.mass*r j))^(100/99:ℝ)⌉₊, ?_⟩
  intro l hl j hj
  apply Nat.ceil_mono
  have hl₀ : 0 ≤ l := zero_le_one.trans hl
  have hSmall : l^(99/100:ℝ) ≤ 8*(c.mass*r j) := by linarith only [hj]
  have hBound := Real.rpow_le_rpow (Real.rpow_nonneg hl₀ _) hSmall
    (by norm_num : (0:ℝ) ≤ 100/99)
  rwa [← Real.rpow_mul hl₀, show (99/100:ℝ)*(100/99) = 1 by norm_num, Real.rpow_one] at hBound

end QG.Scalar.Dynamics.Radiation
