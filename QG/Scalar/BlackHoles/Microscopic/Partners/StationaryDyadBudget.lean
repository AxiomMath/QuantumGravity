import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalShapeDemand

/-! Sum the two early Haar tests and the original menu over the
physical live keys of a dyad before applying the joint selection. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ENNReal Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Microscopic.PhysicalStationaryOpening

variable {K : Type*} [Fintype K]

/-- Exponents of at least five pay the per-key scalar/clock rejection
and each of the two early Haar losses on the original live-key count.
The supplementary and joint budgets are charged separately. -/
theorem dyad_haar_budget {R q : ℝ} (hR : 8 ≤ R) (hq : 5 ≤ q)
    (hcount : (Fintype.card K : ℝ) ≤ 16 * R ^ 2)
    (accuracy : K → ℕ) (haccuracy : ∀ i, 3 ≤ accuracy i)
    (extra : K → ℝ≥0∞) (hextra : (∑ i, extra i) ≤ 1 / 2)
    (joint : ℝ≥0∞) (hjoint : joint ≤ 1 / 4) :
    (∑ i : K, (((ENNReal.ofReal R) ^ (accuracy i + 2))⁻¹ + extra i +
      ∑ _ : Bool, ENNReal.ofReal (R ^ (-q)))) + joint < 1 := by
  have hR₀ : 0 < R := by linarith
  have hR₁ : 1 ≤ R := by linarith
  have hbase : (1 : ℝ≥0∞) ≤ ENNReal.ofReal R := by
    exact_mod_cast ENNReal.ofReal_le_ofReal hR₁
  have heq : ((ENNReal.ofReal R) ^ (5 : ℕ))⁻¹ = ENNReal.ofReal (R ^ (-(5 : ℝ))) := by
    rw [Real.rpow_neg hR₀.le, ← Nat.cast_ofNat (R := ℝ) (n := 5), Real.rpow_natCast,
      ENNReal.ofReal_inv_of_pos (pow_pos hR₀ _), ENNReal.ofReal_pow hR₀.le]
  have hmain (i : K) :
      ((ENNReal.ofReal R) ^ (accuracy i + 2))⁻¹ ≤ ENNReal.ofReal (R ^ (-(5 : ℝ))) := by
    rw [← heq]
    exact ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ hbase (by have := haccuracy i; omega))
  have hearly : ENNReal.ofReal (R ^ (-q)) ≤ ENNReal.ofReal (R ^ (-(5 : ℝ))) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hR₁ (neg_le_neg hq))
  let w := R ^ (-(5 : ℝ))
  have hw : 0 ≤ w := (Real.rpow_pos_of_pos hR₀ _).le
  have hsmall : (∑ _i : K, ENNReal.ofReal (3 * w)) < 1 / 4 := by
    have he : (∑ _i : K, ENNReal.ofReal (3 * w)) =
        ENNReal.ofReal ((Fintype.card K : ℝ) * (3 * w)) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      simp [nsmul_eq_mul]
    rw [he]
    have hnum : (Fintype.card K : ℝ) * (3 * w) < 1 / 4 := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hcount (by positivity)) ?_
      change 16 * R ^ 2 * (3 * R ^ (-(5 : ℝ))) < 1 / 4
      rw [Real.rpow_neg hR₀.le, ← Nat.cast_ofNat (R := ℝ) (n := 5), Real.rpow_natCast]
      have hR₃ : 8 ^ (3 : ℕ) ≤ R ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hR 3
      have hh : 48 / R ^ (3 : ℕ) < 1 / 4 := by
        apply (div_lt_iff₀ (pow_pos hR₀ _)).mpr
        norm_num at hR₃ ⊢
        linarith only [hR₃]
      convert hh using 1
      field_simp
      ring
    have hquarter : ENNReal.ofReal (1 / 4 : ℝ) = 1 / 4 := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), one_div]
      norm_num
    exact hquarter ▸ (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hnum
  have hsum :
      (∑ i : K, (((ENNReal.ofReal R) ^ (accuracy i + 2))⁻¹ + extra i +
        ∑ _ : Bool, ENNReal.ofReal (R ^ (-q)))) ≤
      (∑ _i : K, ENNReal.ofReal (3 * w)) + ∑ i, extra i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [add_right_comm]
    apply add_le_add_left
    calc
      _ ≤ ENNReal.ofReal w + ∑ _ : Bool, ENNReal.ofReal w :=
        add_le_add (hmain i) (Finset.sum_le_sum fun _ _ => hearly)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, two_nsmul,
          ← ENNReal.ofReal_add hw hw, ← ENNReal.ofReal_add hw (add_nonneg hw hw)]
        congr 1
        ring
  calc
    _ ≤ ((∑ _i : K, ENNReal.ofReal (3 * w)) + 1 / 2) + 1 / 4 :=
      add_le_add (hsum.trans (add_le_add_right hextra _)) hjoint
    _ < 1 := by
      calc
        _ < ((1 / 4 : ℝ≥0∞) + 1 / 2) + 1 / 4 :=
          ENNReal.add_lt_add_right (by norm_num) (ENNReal.add_lt_add_right (by norm_num) hsmall)
        _ = _ := by
          have h : (1 / 4 : NNReal) + 1 / 2 + 1 / 4 = 1 := by norm_num
          simpa only [ENNReal.coe_add, ENNReal.coe_div', ENNReal.coe_one, ENNReal.coe_ofNat] using
            congrArg (fun x : NNReal => (x : ℝ≥0∞)) h

open PhysicalShapeDemand (LiveKey liveKey_card_le)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}

/-- The bound needed in the joint selection applies to all original
live keys on this dyad, using their mixed-radix cardinality bound. -/
theorem liveDyad_haar_budget {j : ℕ} [Fintype (LiveKey B j)] (hR : 8 ≤ r j)
    (hζ : 0 < B.clock.s.ζ j) (hstep : 1 / 2 ≤ B.clock.s.ζ j * r j)
    {q : ℝ} (hq : 5 ≤ q)
    (accuracy : LiveKey B j → ℕ) (haccuracy : ∀ l, 3 ≤ accuracy l)
    (extra : LiveKey B j → ℝ≥0∞) (hextra : (∑ l, extra l) ≤ 1 / 2)
    (joint : ℝ≥0∞) (hjoint : joint ≤ 1 / 4) :
    (∑ l : LiveKey B j, (((ENNReal.ofReal (r l.val.val.1)) ^ (accuracy l + 2))⁻¹ +
      extra l + ∑ _ : Bool, ENNReal.ofReal (r l.val.val.1 ^ (-q)))) + joint < 1 := by
  simpa only [show ∀ l : LiveKey B j, l.val.val.1 = j from fun l => l.property] using
    dyad_haar_budget hR hq (liveKey_card_le (B := B) hζ hstep)
      accuracy haccuracy extra hextra joint hjoint

end QG.Scalar.Microscopic.PhysicalStationaryOpening
