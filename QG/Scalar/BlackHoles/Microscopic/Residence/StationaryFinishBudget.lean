import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryUpperResidence
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryTerminalSlots
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryResidenceBudget

/-! Physical age and norm budgets for the original logarithmic terminal drain. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Topology

namespace QG.Scalar.Microscopic

open private canonical_terminal_retention terminal_arrival_budget
  from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryTerminalSlots

/-- On every live rounded mesh the original logarithmic drain costs at
most (R^2) in physical age. With the original coherent residence
tolerances it gives a rapid full-ball finish budget, with a radius
floor uniform in the cutoff and its selected gates. -/
theorem eventually_stationaryFinishBudget
    {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {S : QG.Canonical.BH.System w f J F}
    (Cmax x₀ K q : ℝ) (hx : 0 < x₀) :
    ∀ᶠ j : ℕ in atTop, ∀ l : QG.Canonical.BH.IdleLaw.Live S, l.val.1 = j →
      ∀ (d : Mesh l.val), d.C ≤ Cmax → x₀ ≤ d.x₀ → 1 + d.A * d.C^2 / 2 ≤ K →
      ∀ (N : ℕ), N + 1 ≤ QG.Canonical.BH.IdleLaw.entry d S + 1 →
      let R := r j
      let k := terminalExtraSlots R
      let t := stationaryResidenceThreshold R
      let ρ := (Real.log R) ^ (-1/4 : ℝ)
      ((N + 1 + k : ℕ) : ℝ) ≤ R ^ (4 : ℝ) ∧
      (k : ℝ) * period d ≤ R^2 ∧
      ((N + 1 : ℕ) : ℝ) * (R ^ (-4 : ℝ) * t) ≤ (Real.sqrt t)^2 ∧
      0 ≤ ρ ∧
      (∀ (G : StationaryContactData d) m (hm : boundary d m) i, terminalRetention G F hm i ≤ ρ) ∧
      2 * (R ^ (-(q+2)) + (Real.sqrt t + Real.sqrt t + ρ^k)) ≤ R ^ (-q) := by
  have hR : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hlog : Tendsto (fun j => Real.log (r j)) atTop atTop := Real.tendsto_log_atTop.comp hR
  have hll : Tendsto (fun j => Real.log (Real.log (r j))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hsmall := hR.eventually ((isLittleO_log_rpow_rpow_atTop 3 (show (0 : ℝ) < 1 by norm_num)).bound
    (show (0 : ℝ) < 1/135 by norm_num))
  filter_upwards [hR.eventually_ge_atTop 9, hlog.eventually_ge_atTop
    (max 2 (((25 : ℝ) * K^3)^2)), hll.eventually_ge_atTop (max 1 (q+2)), hsmall,
    StationaryUpperResidence.eventually_entry_cutoff_growth x (B := S) Cmax x₀ hx
      (ε := 1) (by norm_num)] with j hj hLj hllj hsm hentry l hl d hCd hxd hK N hN
  let R := r j
  let M := l.val.2.1
  let k := terminalExtraSlots R
  let t := stationaryResidenceThreshold R
  let ρ := (Real.log R) ^ (-1/4 : ℝ)
  have hR₁ : 1 ≤ R := by linarith
  have hR₀ : 0 < R := by linarith
  have hL : 1 ≤ Real.log R := by linarith only [le_max_left (2 : ℝ) (((25 : ℝ) * K^3)^2) |>.trans hLj]
  have hL₀ : 0 ≤ Real.log R := zero_le_one.trans hL
  have hMlo : R / 3 ≤ M := by
    have h := l.property.2.1.1
    change 0.45 * r l.val.1 ≤ M at h
    rw [hl] at h
    linarith only [h, hR₀]
  have hMhi : M ≤ 3 * R := by
    have h := l.property.2.1.2
    change M ≤ 2.1 * r l.val.1 at h
    rw [hl] at h
    linarith only [h, hR₀]
  have hM₁ : 1 ≤ M := by linarith only [hMlo, hj]
  have hM₀ : 0 < M := zero_lt_one.trans_le hM₁
  have hsR : R ^ (1/2 : ℝ) ≤ R / 3 := by
    rw [← Real.sqrt_eq_rpow]
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, by nlinarith only [mul_nonneg hR₀.le (sub_nonneg.mpr hj : 0 ≤ R - 9)]⟩
  have hlogLo : Real.log R / 2 ≤ Real.log M := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hR₀ _) (hsR.trans hMlo)
    rw [Real.log_rpow hR₀] at h
    linarith only [h]
  have hlogHi : Real.log M ≤ 2 * Real.log R := by
    have h := Real.log_le_log hM₀ (hMhi.trans
      (by nlinarith only [mul_nonneg hR₀.le (show 0 ≤ R - 3 by linarith)] : 3 * R ≤ R^2))
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hklog : (k : ℝ) ≤ 8 * Real.log R + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (by norm_num) hL₀)).le
  have hkquad : (k : ℝ) ≤ R^2 := hklog.trans
    (by nlinarith only [Real.log_le_sub_one_of_pos hR₀,
      mul_nonneg hR₀.le (show 0 ≤ R - 8 by linarith)])
  have hN₃ : ((N+1 : ℕ) : ℝ) ≤ R ^ (3 : ℕ) := by
    have h := (Nat.cast_le.mpr hN : ((N+1 : ℕ) : ℝ) ≤ _) |>.trans (hentry l hl d hCd hxd)
    rw [show (2 + 1 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast] at h
    exact h
  have hcount : ((N+1+k : ℕ) : ℝ) ≤ R ^ (4 : ℝ) := by
    rw [Nat.cast_add, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    calc
      _ ≤ R^3 + R^2 := add_le_add hN₃ hkquad
      _ ≤ R^4 := by
        have h := mul_nonneg (sq_nonneg R) (show 0 ≤ R^2 - R - 1 by
          nlinarith only [mul_nonneg hR₀.le (show 0 ≤ R - 2 by linarith), hj])
        nlinarith only [h]
  have hε : 1 + d.ε ≤ (5/4 : ℝ) := by linarith only [d.allowed.2.2.2.2.2.1.2]
  have hε₀ : 0 ≤ 1 + d.ε := by linarith only [d.allowed.2.2.2.2.2.1.1]
  have hper : period d ≤ 15 * R * Real.log R ^ 2 := calc
    _ ≤ (5/4 : ℝ) * (3*R) * (2*Real.log R)^2 := by
      unfold period length₂
      exact mul_le_mul (mul_le_mul hε hMhi hM₀.le (by norm_num))
        (pow_le_pow_left₀ (Real.log_nonneg hM₁) hlogHi 2) (by positivity)
        (mul_nonneg (by norm_num) (by positivity))
    _ = _ := by ring
  have hsmall' : Real.log R ^ 3 ≤ (1/135 : ℝ) * R := by
    change ‖Real.log R ^ (3 : ℝ)‖ ≤ (1/135 : ℝ) * ‖R ^ (1 : ℝ)‖ at hsm
    simpa only [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_one,
      Real.norm_of_nonneg hR₀.le, Real.norm_of_nonneg (pow_nonneg hL₀ 3)] using hsm
  have hdate : (k : ℝ) * period d ≤ R^2 := calc
    _ ≤ (9*Real.log R) * (15*R*Real.log R^2) :=
      mul_le_mul (hklog.trans (by linarith)) hper (by
        unfold period length₂; exact mul_nonneg (mul_nonneg hε₀ hM₀.le) (sq_nonneg _)) (by positivity)
    _ = 135 * R * Real.log R^3 := by ring
    _ ≤ 135 * R * ((1/135 : ℝ) * R) := mul_le_mul_of_nonneg_left hsmall' (by positivity)
    _ = _ := by ring
  have ht : 0 ≤ t := sq_nonneg _
  have hρ : 0 ≤ ρ := Real.rpow_nonneg hL₀ _
  have hK₀ : 0 ≤ K := (by
    have hA := d.allowed.2.2.2.2.2.2.2.1
    have : 0 ≤ d.A := by linarith only [hA, Real.pi_pos]
    positivity : 0 ≤ 1 + d.A * d.C^2 / 2).trans hK
  have hret (G : StationaryContactData d) m (hm : boundary d m) i :
      terminalRetention G F hm i ≤ ρ :=
    canonical_terminal_retention G F hK hK₀ (by linarith only [hlogLo, (le_max_left _ _).trans hLj])
      hlogLo hL ((le_max_right _ _).trans hLj) hm i
  have hsqrt : Real.sqrt t = R ^ (-Real.log (Real.log R)) / 2 := by
    exact Real.sqrt_sq (div_nonneg (Real.rpow_nonneg hR₀.le _) (by norm_num))
  have hR₂ : 2 ≤ R := by linarith
  have htail : ρ^k ≤ Real.sqrt t := by
    rw [hsqrt]
    simpa only [Real.rpow_zero, mul_one] using
      (terminal_arrival_budget hR₂ hL (show (0 : ℝ) + 1 ≤ Real.log (Real.log R) by
        simpa only [zero_add] using (le_max_left _ _).trans hllj) hρ le_rfl (k := k) le_rfl)
  have hrapid : Real.sqrt t ≤ R ^ (-(q+2)) := by
    rw [hsqrt]
    exact (div_le_self (Real.rpow_nonneg hR₀.le _) (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le hR₁ (neg_le_neg ((le_max_right _ _).trans hllj)))
  refine ⟨hcount, hdate, ?_, hρ, hret, ?_⟩
  · rw [Real.sq_sqrt ht]
    calc
      _ ≤ R ^ (4 : ℝ) * (R ^ (-4 : ℝ) * t) :=
        mul_le_mul_of_nonneg_right
          ((Nat.cast_le.mpr (Nat.le_add_right _ _) : ((N+1 : ℕ) : ℝ) ≤ _).trans hcount)
          (mul_nonneg (Real.rpow_nonneg hR₀.le _) ht)
      _ = t := by rw [← mul_assoc, ← Real.rpow_add hR₀]; norm_num
  · have hprice : 2 * (R ^ (-(q+2)) + (Real.sqrt t + Real.sqrt t + ρ^k)) ≤
        8 * R ^ (-(q+2)) := by linarith only [hrapid, htail]
    refine hprice.trans ?_
    rw [neg_add, Real.rpow_add hR₀, Real.rpow_neg hR₀.le (2 : ℝ), Real.rpow_two]
    have hsmall : 8 * (R^2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one (sq_pos_of_pos hR₀)).mpr (by nlinarith only [hj, sq_nonneg (R-9)])
    calc
      _ = R ^ (-q) * (8 * (R^2)⁻¹) := by ring
      _ ≤ R ^ (-q) * 1 := mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hR₀.le _)
      _ = _ := mul_one _

end QG.Scalar.Microscopic
