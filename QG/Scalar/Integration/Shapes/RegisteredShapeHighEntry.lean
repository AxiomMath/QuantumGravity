import QG.Scalar.Integration.Shapes.RegisteredNativeCopies

/-! At the actual stopped price, a live setting on the physical grid
clears the crossing on the original mesh. The same bound on the
dyad supplies the logarithm needed by the dated decoder. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw
open RegisteredClockBlocks (LineFlights)

set_option autoImplicit false
set_option maxHeartbeats 400000

theorem original_entry_high {c : Constants} {x : Realized c} {s : Schedule}
    {P : LineFlights x s} (t : P.Live) (d : Mesh t.val)
    (late : 100 ≤ t.val.1) (small : d.C ≤ r t.val.1 ^ (1/10 : ℝ)) :
    1 ≤ Real.log t.val.2.1 ∧ threshold t.val < mass t.val (RawCopies.initialIndex d P.stopped) := by
  let R := r t.val.1
  let u := t.val.2.1
  have hR : (2 : ℝ)^50 ≤ R := pow_le_pow_right₀ (by norm_num)
    ((by decide : 50 ≤ 100).trans late)
  have hR₁ : 1 ≤ R := (by norm_num : (1 : ℝ) ≤ (2:ℝ)^50).trans hR
  have hR₀ : 0 < R := zero_lt_one.trans_le hR₁
  have hmass : 0.45 * R ≤ u := (P.band t).1
  have hu : 8 ≤ u := by linarith only [hmass, hR]
  have hlog : 16 ≤ Real.log u := by
    apply (Real.le_log_iff_exp_le (by linarith only [hu] : 0 < u)).mpr
    have h : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    have h₁ := pow_le_pow_left₀ (Real.exp_pos 1).le h 16
    rw [← Real.exp_nat_mul] at h₁
    norm_num at h₁
    linarith only [h₁, hmass, hR]
  have h₁ : 1 ≤ Real.log t.val.2.1 := (by norm_num : (1:ℝ) ≤ 16).trans hlog
  have hpow : (32:ℝ) ≤ R ^ (1/10 : ℝ) := by
    have e : ((2 : ℝ)^50)^(1/10 : ℝ) = 32 := by
      rw [← Real.rpow_natCast _ 50, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      rw [show (50 : ℕ) * (1/10:ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    exact e.ge.trans (Real.rpow_le_rpow (by positivity) hR (by norm_num))
  have htop : 32 * threshold t.val ≤ R := by
    have eq : R ^ (1/10:ℝ) * threshold t.val = R := by
      change R ^ (1/10:ℝ) * R ^ (9/10:ℝ) = R
      rw [← Real.rpow_add hR₀]
      norm_num
    exact (mul_le_mul_of_nonneg_right hpow (by unfold threshold r; positivity)).trans_eq eq
  have hcost : 32 * d.partner ≤ R := by
    have h := d.allowed.2.2.2.2.2.2.2.2.2
    have hprice : d.partner ≤ R ^ (1/2:ℝ) := by
      apply h.trans
      refine (mul_le_mul_of_nonneg_right small (Real.rpow_nonneg hR₀.le _)).trans_eq ?_
      rw [← Real.rpow_add hR₀]
      norm_num
    have hhalf := hpow.trans (Real.rpow_le_rpow_of_exponent_le hR₁ (by norm_num : (1/10:ℝ) ≤ 1/2))
    refine (mul_le_mul hhalf hprice d.allowed.2.2.2.2.2.2.2.2.1.le (Real.rpow_nonneg hR₀.le _)).trans_eq ?_
    rw [← Real.rpow_add hR₀]
    norm_num
  have hres : reserve t.val ≤ u / 4 := by
    have hs : 4 ≤ Real.sqrt (Real.log u) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_le_sqrt (by norm_num; exact hlog)
    exact div_le_div_of_nonneg_left (by linarith only [hu] : 0 ≤ u) (by norm_num) hs
  have hlen : 1 ≤ length₂ t.val := one_le_pow₀ h₁
  have hden : u ≤ u * length₂ t.val := le_mul_of_one_le_right (by linarith only [hu]) hlen
  have hpos : 0 < u * length₂ t.val := by linarith only [hu, hden]
  have hδ : 0 < spacing t.val := div_pos (mul_pos (by norm_num) Real.pi_pos) hpos
  have hδ' : spacing t.val ≤ 1 :=
    (div_le_one hpos).mpr (by linarith only [hu, hden, Real.pi_lt_four])
  let v := u - P.stopped t.val - d.partner - reserve t.val
  have hround : v - spacing t.val / 2 ≤ mass t.val (RawCopies.initialIndex d P.stopped) := by
    have h := mul_le_mul_of_nonneg_right (Nat.le_ceil (v / spacing t.val - 1 / 2)) hδ.le
    rw [sub_mul, div_mul_cancel₀ _ hδ.ne', show (1:ℝ)/2 * spacing t.val = spacing t.val / 2 by ring] at h
    exact h
  have hstop : P.stopped t.val < u / 4 := t.property.2.2.2.1.2
  refine ⟨h₁, lt_of_lt_of_le ?_ hround⟩
  dsimp only [v]
  linarith only [hstop, hres, hcost, htop, hmass, hR, hδ']

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
