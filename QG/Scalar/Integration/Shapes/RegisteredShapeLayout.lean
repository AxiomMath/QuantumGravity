import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerRoundedCode

/-! The six-pair layout on all pre-fit settings in the prescribed bands. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.PartnerPorts (codeBase)

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Scalar.Microscopic (LivePartnerLayout eventually_partnerRoundingBudget partnerSettingCode)
open private settingRadix settingRadix_sq_le_codeBase_pow_six weight_one_le
  from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerSettingCode

set_option autoImplicit false

/-- The mass and delay bounds give a rounded partner layout uniformly
in the schedule and setting at sufficiently large dyads. -/
theorem eventually_layout :
    ∀ᶠ j : ℕ in atTop, ∀ (s : Schedule) (t : ScalarModel.BH.IdleLaw.Setting), t.1 = j →
      t.2.1 ∈ Set.Icc (0.45 * r j) (2.1 * r j) → t.2.2 ≤ 1/16 →
      0 < s.ζ j → (1/2 : ℝ) ≤ s.ζ j * r j → Nonempty (LivePartnerLayout s t) := by
  filter_upwards [eventually_ge_atTop (10 : ℕ), eventually_partnerRoundingBudget 6]
    with j hj hround s t ht hband hdelay hζ hstep
  have hmassLower : r j / 3 ≤ t.2.1 := by
    linarith only [hband.1, show 0 ≤ r j by unfold r; positivity]
  obtain ⟨hr, hspacing, hgrid, hresolved⟩ := hround t ht hmassLower
  subst j
  have hWeight := weight_one_le s t.1
  have hMassUpper : t.2.1 / weight s t.1 ≤ 3 * r t.1 := by
    apply (div_le_iff₀ (zero_lt_one.trans_le hWeight)).mpr
    have hScale := mul_le_mul_of_nonneg_left hWeight (show 0 ≤ 3 * r t.1 by unfold r; positivity)
    linarith only [hband.2, hr, hScale]
  have hDelayUpper : t.2.2 / s.ζ t.1 ≤ 3 * r t.1 := by
    apply (div_le_iff₀ hζ).mpr
    nlinarith only [hdelay, hstep]
  let N := settingRadix t.1
  let n := ⌊t.2.1 / weight s t.1⌋₊
  let m := ⌊t.2.2 / s.ζ t.1⌋₊
  have hn : n < N := Nat.lt_succ_of_le (Nat.floor_mono hMassUpper)
  have hm : m < N := Nat.lt_succ_of_le (Nat.floor_mono hDelayUpper)
  refine ⟨⟨hr, hspacing, hgrid, hresolved, ?_⟩⟩
  change n * N + m < codeBase (t.1, 0, 0) ^ 6
  calc
    _ < (n + 1) * N := by rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left hm _
    _ ≤ N ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right N hn
    _ ≤ _ := settingRadix_sq_le_codeBase_pow_six t.1 hj

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
