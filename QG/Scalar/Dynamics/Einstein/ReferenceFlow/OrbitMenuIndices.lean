import QG.Scalar.Dynamics.Einstein.Opening.OpeningSymbol

/-! Finite menus for retained shells and the dyads that affect their speed. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Fields

set_option autoImplicit false

/-- The dyad enters the speed only when a near shell is retained. -/
theorem orbit_menu_indices (d : ℕ) (B : ℝ) :
    ∃ I : Finset ℕ, 0 ∈ I ∧ ∀ {l : ℝ}, 1 ≤ l → l ≤ B →
      ∀ {j : ℕ} {z : Bool} {M T : Finset ℕ}, OpeningRetained d j z l M T →
        (M.Nonempty → j ∈ I) ∧ M ⊆ I ∧ T ⊆ I := by
  have hGrowth : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hDyad := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2/3)).comp hGrowth
  obtain ⟨k, hk⟩ := eventually_atTop.mp
    ((hGrowth.eventually_gt_atTop (B^32)).and (hDyad.eventually_gt_atTop (B^32)))
  refine ⟨Finset.range (k+1), Finset.mem_range.mpr (Nat.zero_lt_succ k), ?_⟩
  intro l hl hB j z M T hRetained
  have hPower : l^32 ≤ B^32 := pow_le_pow_left₀ (zero_le_one.trans hl) hB 32
  have hShell {i : ℕ} (hi : r (d+i) ≤ l^32) : i ∈ Finset.range (k+1) := by
    have hSmall : d+i < k := lt_of_not_ge fun hki => (hi.trans hPower).not_gt (hk (d+i) hki).1
    exact Finset.mem_range.mpr (by omega)
  refine ⟨?_, fun i hi => hShell (hRetained.near hi).2, fun i hi => hShell (hRetained.far hi).2⟩
  rintro ⟨i, hi⟩
  have hRaw : r j ^ (2/3 : ℝ) ≤ r (d+i) := by
    obtain ⟨J, hJ, hNear, _⟩ := hRetained
    rw [hNear] at hi
    exact ((hJ i).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1).1.2
  have hj : j < k := lt_of_not_ge fun hkj =>
    (hRaw.trans ((hRetained.near hi).2.trans hPower)).not_gt ((hk j hkj).2)
  exact Finset.mem_range.mpr (Nat.lt_succ_of_lt hj)

end QG.Scalar.Dynamics.Einstein
