import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockLowerSupport
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWeightedOverlap

/-! Square-gap scales and the two complementary radial regions for a local colour. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering
open private closing_lower_choose_blocks from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockLowerSupport

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- Both parities admit a square gap at the specified one-leg energy scale. -/
theorem broad_local_gaps (c : Constants) :
    ∀ᶠ l : ℝ in atTop, ∀ (b : Bool) {y : ℝ}, l^(1/2:ℝ) ≤ y → y ≤ l^2 →
      ∃ K : ℕ, K % 2 = b.toNat ∧ l^(1/3:ℝ) ≤ (2:ℝ)^(K*K) ∧
        y⁻¹ ≤ c.hbar*(6/(2:ℝ)^(K*K)) ∧
        c.hbar*(6/(2:ℝ)^(K*K)) ≤ l^(1/1000:ℝ)*y⁻¹ := by
  let a := c.hbar*6
  have ha : 0 < a := mul_pos c.quantum (by norm_num)
  obtain ⟨y₀, hChoose⟩ := eventually_atTop.mp
    (closing_lower_choose_blocks (by norm_num : (0:ℝ) < 1/10000) (by norm_num))
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).eventually_ge_atTop (max 1 y₀),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/20000)).eventually_ge_atTop a⁻¹,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2500)).eventually_ge_atTop a]
    with l hl hMin hSmall hLarge
  intro b y hyLo hyHi
  have hl₀ := zero_lt_one.trans_le hl
  have hy : 0 < y := (Real.rpow_pos_of_pos hl₀ _).trans_le hyLo
  obtain ⟨K₀, K₁, h₀, h₁, hNest, hLower, hUpper⟩ :=
    hChoose y ((le_max_right 1 y₀).trans (hMin.trans hyLo))
  obtain ⟨K, hK, hLeft, hRight⟩ : ∃ K : ℕ, K % 2 = b.toNat ∧ K₁ ≤ K ∧ K ≤ K₀ := by
    cases b
    · exact ⟨K₀, h₀, hNest, le_rfl⟩
    · exact ⟨K₁, h₁, le_rfl, hNest⟩
  let R := (2:ℝ)^(K*K)
  have hR : 0 < R := by dsimp only [R]; positivity
  have hRLo : y^(9997/10000:ℝ) ≤ R := by
    rw [show (9997/10000:ℝ) = 1-3*(1/10000) by norm_num]
    exact hLower.trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hLeft hLeft))
  have hRHi : R ≤ y^(9999/10000:ℝ) := by
    rw [show (9999/10000:ℝ) = 1-1/10000 by norm_num]
    exact (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hRight hRight)).trans hUpper
  have hSmallY : 1 ≤ a*y^(1/10000:ℝ) := by
    have hGain : a⁻¹ ≤ y^(1/10000:ℝ) := calc
      _ ≤ l^(1/20000:ℝ) := hSmall
      _ = (l^(1/2:ℝ))^(1/10000:ℝ) := by rw [← Real.rpow_mul hl₀.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hl₀.le _) hyLo (by norm_num)
    rw [← one_div] at hGain
    simpa only [mul_comm a] using (div_le_iff₀ ha).mp hGain
  have hLargeY : y^(3/10000:ℝ) ≤ l^(3/5000:ℝ) := calc
    _ ≤ (l^2)^(3/10000:ℝ) := Real.rpow_le_rpow hy.le hyHi (by norm_num)
    _ = _ := by rw [← Real.rpow_natCast l 2, ← Real.rpow_mul hl₀.le]; norm_num
  refine ⟨K, hK, ?_, ?_, ?_⟩
  · calc
      _ ≤ l^(9997/20000:ℝ) := Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
      _ = (l^(1/2:ℝ))^(9997/10000:ℝ) := by rw [← Real.rpow_mul hl₀.le]; norm_num
      _ ≤ y^(9997/10000:ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hl₀.le _) hyLo (by norm_num)
      _ ≤ _ := hRLo
  · change y⁻¹ ≤ c.hbar*(6/R)
    rw [← mul_div_assoc, ← one_div, div_le_div_iff₀ hy hR, one_mul]
    change R ≤ a*y
    calc
      _ ≤ y^(9999/10000:ℝ) := hRHi
      _ ≤ (a*y^(1/10000:ℝ))*y^(9999/10000:ℝ) :=
        le_mul_of_one_le_left (Real.rpow_nonneg hy.le _) hSmallY
      _ = _ := by rw [mul_assoc a, ← Real.rpow_add hy]; norm_num
  · change c.hbar*(6/R) ≤ l^(1/1000:ℝ)*y⁻¹
    rw [← mul_div_assoc, ← div_eq_mul_inv, div_le_div_iff₀ hR hy]
    change a*y ≤ l^(1/1000:ℝ)*R
    calc
      _ = (a*y^(3/10000:ℝ))*y^(9997/10000:ℝ) := by
        rw [mul_assoc a, ← Real.rpow_add hy]; norm_num
      _ ≤ (l^(1/2500:ℝ)*l^(3/5000:ℝ))*y^(9997/10000:ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hLarge hLargeY
          (Real.rpow_nonneg hy.le _) (Real.rpow_nonneg hl₀.le _)) (Real.rpow_nonneg hy.le _)
      _ = l^(1/1000:ℝ)*y^(9997/10000:ℝ) := by rw [← Real.rpow_add hl₀]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hRLo (Real.rpow_nonneg hl₀.le _)

/-- Each annulus lies on one side of the square gap for its own colour. -/
theorem broad_local_gap_sets {c : Constants} {N : ℕ} (w : SplittingWindows N c)
    (hd : 25 ≤ w.d) (b : Bool) (K : ℕ) (hK : K % 2 = b.toNat)
    (i : ℕ) (hi : Nat.sqrt (w.d+i) % 2 = b.toNat) :
    let A := wickVertexDyadic_annulus (r (w.d+i)) (wickVertexDyadicStageLength (w.J i))
    let U := {k : Space3 | ‖k‖ ∈ Ioi (6/(2:ℝ)^(K*K))}
    let V := {k : Space3 | ‖k‖ ∈ Iic (6/(2:ℝ)^(K*K))}
    (A ⊆ U ∨ Disjoint A U) ∧ (A ⊆ V ∨ Disjoint A V) := by
  intro A U V
  let colour : Fin 2 := ⟨b.toNat, by cases b <;> decide⟩
  obtain ⟨hEarly, hLate⟩ := rareReturn_closing_colour_radial_gap w hd colour K hK
  by_cases hBefore : Nat.sqrt (w.d+i) < K
  · have hSub : A ⊆ U := hEarly i hi hBefore
    refine ⟨Or.inl hSub, Or.inr (Set.disjoint_left.mpr ?_)⟩
    intro k hk hV
    exact (show 6/(2:ℝ)^(K*K) < ‖k‖ from hSub hk).not_ge hV
  · have hDisj : Disjoint A U := hLate i hi (le_of_not_gt hBefore)
    refine ⟨Or.inr hDisj, Or.inl ?_⟩
    intro k hk
    change ‖k‖ ≤ 6/(2:ℝ)^(K*K)
    exact le_of_not_gt fun he => Set.disjoint_left.mp hDisj hk he

end QG.Scalar.Dynamics.Radiation
