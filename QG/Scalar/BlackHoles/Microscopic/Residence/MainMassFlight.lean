import QG.Scalar.BlackHoles.Microscopic.Residence.ReciprocalMassFlight
import QG.Scalar.BlackHoles.Microscopic.Residence.MainMassReference

/-! The finite-design main mass flight on the physical contact mesh. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical BigOperators NNReal

namespace QG.Scalar.Microscopic.MainMassFlight

open MainMassDrift MainMassReference QG.Scalar.Barriers

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

/-- The upper rate on a positive compact mass interval, uniform in the contact mesh. -/
theorem mainMassRate_uniform_upper (d : Mesh s) (F : Barrier) (hM : 0 < s.2.1)
    (hL : 1 ≤ length₂ s) {ρ a H K xlo xhi x : ℝ} (hρ : 0 < ρ) (ha : 0 < a)
    (hxlo : 0 < xlo) (hx : x ∈ Icc xlo xhi) (hrate : ρ ≤ d.rate) (hlo : a ≤ d.low)
    (hhi : d.high ≤ H) (hcard : (d.list.card : ℝ) ≤ K) :
    mainMassRate d F x ≤
      K * (H / (2 * Real.pi) + 1) * (H / (Real.exp (2 * ρ * (xlo * a)) - 1)) := by
  let b := Real.exp (2 * ρ * (xlo * a)) - 1
  let N := K * (H / (2 * Real.pi) + 1)
  have hb : 0 < b := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hH : 0 < H := (d.allowed.2.1.trans d.allowed.2.2.1).trans_le hhi
  have hL₀ : 0 < length₂ s := zero_lt_one.trans_le hL
  have hbin (i : Bin) (hi : i ∈ mainBins d) : mainBinRate d F i x ≤ H / b := by
    let k := scaledFrequency s i.2
    let z := x * k
    let den := Real.exp (2 * d.rate * z) - 1
    have hk := ((mem_mainBins_iff d hM hL₀ i).mp hi).2
    have hp : 0 < xlo * a := mul_pos hxlo ha
    have hz : xlo * a ≤ z := mul_le_mul hx.1 (hlo.trans hk.1) ha.le (hxlo.le.trans hx.1)
    have hz₀ := hp.trans_le hz
    have hden : b ≤ den := by
      apply sub_le_sub_right
      apply Real.exp_le_exp.mpr
      exact mul_le_mul (mul_le_mul_of_nonneg_left hrate (by norm_num)) hz hp.le
        (mul_nonneg (by norm_num) (hρ.le.trans hrate))
    have hΓ := transmission_bounds F i.1.high hz₀
    have hnum : k * Γ F i.1.type i.1.degree z ≤ H :=
      (mul_le_mul_of_nonneg_left hΓ.2 (ha.le.trans (hlo.trans hk.1))).trans
        (by rw [mul_one]; exact hk.2.trans hhi)
    change k * (Γ F i.1.type i.1.degree z / den) ≤ H / b
    rw [← mul_div_assoc]
    exact div_le_div₀ hH.le hnum hb hden
  change (∑ i ∈ mainBins d, mainBinRate d F i x) / length₂ s ≤ N * (H / b)
  apply (div_le_iff₀ hL₀).mpr
  calc
    _ ≤ ∑ _i ∈ mainBins d, H / b := Finset.sum_le_sum hbin
    _ = (mainBins d).card * (H / b) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N * length₂ s) * (H / b) := mul_le_mul_of_nonneg_right
      (mainBins_card_le d hM hL hhi hcard) (div_nonneg hH.le hb.le)
    _ = _ := by ring

/-- One set of lower, upper and Lipschitz constants works on every traversed
subinterval of the same compact mass interval for every admissible mesh. -/
theorem uniformRateBand (F : Barrier) (modes : Finset ModeIndex)
    (ρ a H K w xlo xhi : ℝ) (hρ : 0 < ρ) (ha : 0 < a) (hH : 0 < H) (hK : 0 ≤ K)
    (hw : 0 < w) (hxlo : 0 < xlo) (hxord : xlo ≤ xhi) :
    ∃ (lower upper : ℝ) (lip : ℝ≥0), 0 < lower ∧ 0 ≤ upper ∧
      ∀ {s : IdleLaw.Setting} (d : Mesh s), 0 < s.2.1 → 1 ≤ length₂ s →
        ρ ≤ d.rate → a ≤ d.low → d.high ≤ H → (d.list.card : ℝ) ≤ K → d.list ⊆ modes →
        w ≤ d.high - d.low → 2 * (2 * Real.pi / length₂ s) ≤ w →
        ∀ {lo start : ℝ}, xlo ≤ lo → lo ≤ start → start ≤ xhi →
        ∃ A : RateBand (mainMassRate d F) lo start,
          A.lower = lower ∧ A.upper = upper ∧ A.lip = lip := by
  obtain ⟨lip, hlip⟩ := mainMassRate_uniform_lipschitz F modes ρ a H K xlo xhi hρ ha hH.le hK hxlo
  let p := xlo * a
  let q := xhi * H
  let lower := (w / (4 * Real.pi)) *
    (a * ((16 * p ^ 2 / (1 + 16 * q ^ 2)) / (Real.exp (8 * Real.pi * q) - 1)))
  let upper := K * (H / (2 * Real.pi) + 1) * (H / (Real.exp (2 * ρ * (xlo * a)) - 1))
  have hp : 0 < p := mul_pos hxlo ha
  have hq : 0 < q := mul_pos (hxlo.trans_le hxord) hH
  have hden : 0 < Real.exp (8 * Real.pi * q) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hb : 0 < Real.exp (2 * ρ * (xlo * a)) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hlower : 0 < lower := by dsimp only [lower]; positivity
  have hupper : 0 ≤ upper := by dsimp only [upper]; positivity
  refine ⟨lower, upper, lip, hlower, hupper, ?_⟩
  intro s d hM hL hrate hlo hhi hcard hmodes hwidth hspacing lo start hlo' horder hstart
  have hsub : Icc lo start ⊆ Icc xlo xhi := fun _ hx => ⟨hlo'.trans hx.1, hx.2.trans hstart⟩
  refine ⟨⟨horder, lower, upper, lip, hlower, ?_,
    (hlip d hM hL hrate hlo hhi hcard hmodes).mono hsub⟩, rfl, rfl, rfl⟩
  intro x hx
  have hx' := hsub hx
  exact ⟨(mainMassRate_positive_lower d F hM (zero_lt_one.trans_le hL) ha hw hxlo hx'
    hlo hhi hwidth hspacing).2, mainMassRate_uniform_upper d F hM hL hρ ha hxlo hx' hrate hlo hhi hcard⟩

/-- Time per contact on the normalized physical mesh. -/
def physicalStep (s : IdleLaw.Setting) : ℝ := length₂ s / s.2.1 ^ 2

theorem physicalStep_pos (hM : 0 < s.2.1) (hL : 0 < length₂ s) : 0 < physicalStep s :=
  div_pos hL (pow_pos hM 2)

/-- At a literal main source the Euler debit equals its nominal mean divided by the mass scale squared. -/
theorem physicalStep_mul_rate_eq_nominal (g : Gates F d) (hM : 0 < s.2.1)
    (hL : 0 < length₂ s) {m : ℕ} (hm : main d m) :
    physicalStep s * mainMassRate d F (IdleLaw.mass s m / s.2.1) =
      productMean g m s.2.1 (2 * d.rate * IdleLaw.mass s m) / s.2.1 ^ 2 := by
  rw [physicalStep, div_mul_eq_mul_div, length_mul_mainMassRate_eq_nominal g hM hL hm]

variable {lo start : ℝ} (A : RateBand (mainMassRate d F) lo start)

/-- The normalized mass reference at contact index n. -/
abbrev physicalSample (n : ℕ) : ℝ := A.sample (physicalStep s) n

/-- The first contact index at which the reference reaches or passes the target mass. -/
abbrev physicalHitIndex (d : Mesh s) (F : Barrier) (start target : ℝ) : ℕ :=
  RateBand.hitIndex (mainMassRate d F) start target (physicalStep s)

theorem physicalSample_le_iff (hM : 0 < s.2.1) (hL : 0 < length₂ s) {target : ℝ}
    (hx : target ∈ Icc lo start) (n : ℕ) :
    physicalSample A n ≤ target ↔ physicalHitIndex d F start target ≤ n :=
  A.sample_le_iff (physicalStep_pos hM hL) hx n

theorem physical_first_hit (hM : 0 < s.2.1) (hL : 0 < length₂ s) {target : ℝ}
    (hx : target ∈ Icc lo start) :
    IsLeast {n : ℕ | physicalSample A n ≤ target} (physicalHitIndex d F start target) :=
  A.first_hit (physicalStep_pos hM hL) hx

include A in
theorem physical_hit_time_bounds (hM : 0 < s.2.1) (hL : 0 < length₂ s) {target : ℝ}
    (hx : target ∈ Icc lo start) :
    travelTime (mainMassRate d F) start target ≤
      (physicalHitIndex d F start target : ℝ) * physicalStep s ∧
    (physicalHitIndex d F start target : ℝ) * physicalStep s <
      travelTime (mainMassRate d F) start target + physicalStep s :=
  A.hitIndex_time_bounds (physicalStep_pos hM hL) hx

/-- All full physical steps ending at or before the lower endpoint clock. -/
theorem physical_euler_defect (hM : 0 < s.2.1) (hL : 0 < length₂ s) (n : ℕ)
    (hn : ((n + 1 : ℕ) : ℝ) * physicalStep s ≤ A.duration) :
    |physicalSample A (n + 1) - physicalSample A n +
      physicalStep s * mainMassRate d F (physicalSample A n)| ≤ A.eulerConstant * physicalStep s ^ 2 :=
  A.sample_euler_defect (physicalStep_pos hM hL) n hn

/-- Every physical sample, using active flight time for the final partial step. -/
theorem physical_euler_defect_clamped (hM : 0 < s.2.1) (hL : 0 < length₂ s) (n : ℕ) :
    |physicalSample A (n + 1) - physicalSample A n +
      A.activeStep (physicalStep s) n * mainMassRate d F (physicalSample A n)| ≤
      A.eulerConstant * physicalStep s ^ 2 :=
  A.sample_euler_defect_clamped (physicalStep_pos hM hL) n

end QG.Scalar.Microscopic.MainMassFlight
