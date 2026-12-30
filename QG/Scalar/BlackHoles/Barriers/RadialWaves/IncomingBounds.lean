import QG.Scalar.BlackHoles.Barriers.RadialWaves.StaticProfiles
import QG.Canonical.BlackHoles.TrialFamily

/-! The stationary profiles give a mass floor and an incoming speed bound
uniform in the whole radial strip. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.BH QG.Canonical.TrialFamily
open scoped ContDiff Topology

namespace QG.Scalar.Barriers

variable {d : Taper} (S : Static d)

theorem static_shift_left {x : ℝ} (hx : x ≤ 3) : S.b x = 1 := by
  have h := S.shift.2.2.2.1 x hx
  linarith

theorem static_shift_band (x : ℝ) : S.b x ∈ Icc (-1:ℝ) 1 := by
  have ha := S.shift.2.2.2.1 3 le_rfl
  have hb := S.shift.2.2.2.2 5 le_rfl
  rcases le_total x 3 with h | h
  · rw [static_shift_left S h]
    exact ⟨by norm_num, le_rfl⟩
  rcases le_total 5 x with h' | h'
  · have hh := S.shift.2.2.2.2 x h'
    exact ⟨by linarith, by linarith⟩
  · have hlo := S.shift.2.2.1 h
    have hhi := S.shift.2.2.1 h'
    rw [ha] at hlo
    rw [hb] at hhi
    exact ⟨by linarith, by linarith⟩

/-- Incoming denominator and slope estimates at a specified mass floor. -/
def IncomingFloor (B H : ℝ) : Prop :=
    ∀ (m : ℝ → ℝ) (p : Plane),
      H ≤ m p.1 → pos m p ∈ Icc 3 (d.D+1) →
      |deriv m p.1| ≤ B/(m p.1)^2 →
      1/4 ≤ fieldF S m p ∧ 1/8 ≤ incomingDenominator S m p ∧
        incomingSlope S m p ∈ Icc (-16 * Real.exp 1) 0

/-- Common profile and taper bounds suffice for a common incoming mass floor. -/
theorem incomingFloor_uniform {K L R : ℝ} (hK : 0 < K) (hL : 1 ≤ L) (hR : 0 ≤ R) :
    ∃ H > (0 : ℝ), ∀ {d : Taper} (S : Static d), d.D ≤ L →
      (∀ x ≥ 3, |Iprofile S x| ≤ K ∧ |Jprofile S x| ≤ K) → IncomingFloor S R H := by
  let A := 1+8*K+16*R*(L+1)*Real.exp 1
  have hL₀ : 0 < L+1 := by linarith
  have hA₀ : 0 < A := by dsimp [A]; positivity
  have hA₁ : 8*K ≤ A := by
    have hh : 0 ≤ 16*R*(L+1)*Real.exp 1 := by positivity
    dsimp [A]
    linarith
  have hA₂ : 16*R*(L+1)*Real.exp 1 ≤ A := by dsimp [A]; linarith
  refine ⟨Real.sqrt A, Real.sqrt_pos.mpr hA₀, fun {d} S hD hb m p hm hx hd => ?_⟩
  let x := pos m p
  let u := (m p.1)^2
  have hm₀ : 0 < m p.1 := (Real.sqrt_pos.mpr hA₀).trans_le hm
  have hu : 0 < u := sq_pos_of_pos hm₀
  have huA : A ≤ u := (Real.sqrt_le_left hm₀.le).mp hm
  have hx₀ : 0 < x := (by norm_num : (0:ℝ) < 3).trans_le hx.1
  have hI : -K ≤ Iprofile S x := (abs_le.mp (hb x hx.1).1).1
  have hJ : -K ≤ Jprofile S x := (abs_le.mp (hb x hx.1).2).1
  have hK₀ : K ≤ u := (by linarith only [hK, hA₁, huA])
  have hN : (fieldN S m p)⁻¹ ≤ Real.exp 1 := by
    rw [fieldN, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    rw [← neg_div, div_le_iff₀ hu, one_mul]
    linarith only [hJ, hK₀]
  have hN₀ : 0 ≤ (fieldN S m p)⁻¹ := inv_nonneg.mpr (Real.exp_pos _).le
  have hW₀ : 0 ≤ incomingWeight S m p :=
    mul_nonneg hN₀ (sub_nonneg.mpr (static_shift_band S x).2)
  have hW : incomingWeight S m p ≤ 2*Real.exp 1 := by
    have hShift : 1-S.b x ≤ 2 := by linarith only [(static_shift_band S x).1]
    exact (mul_le_mul hN hShift (sub_nonneg.mpr (static_shift_band S x).2)
      (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  have hF₀ : (1/3:ℝ) ≤ 1-2/x := by
    have h := (div_le_iff₀ hx₀).2 (show (2:ℝ) ≤ (2/3)*x by linarith only [hx.1])
    linarith
  have hF₁ : -(1/12:ℝ) ≤ 2*Iprofile S x/(u*x) := by
    rw [le_div_iff₀ (mul_pos hu hx₀)]
    have hh := mul_le_mul_of_nonneg_left hx.1 hu.le
    linarith only [hh, hI, hA₁, huA]
  have hF : (1/4:ℝ) ≤ fieldF S m p := by
    unfold fieldF
    linarith only [hF₀, hF₁]
  have hδ : |deriv m p.1 * x * incomingWeight S m p| ≤ 1/8 := by
    have hxW : x * incomingWeight S m p ≤ (L+1) * (2*Real.exp 1) :=
      mul_le_mul (hx.2.trans (add_le_add hD le_rfl)) hW hW₀ hL₀.le
    rw [abs_mul, abs_mul, abs_of_pos hx₀, abs_of_nonneg hW₀, mul_assoc]
    calc
      |deriv m p.1| * (x * incomingWeight S m p) ≤ R/u * ((L+1) * (2*Real.exp 1)) :=
        mul_le_mul hd hxW (mul_nonneg hx₀.le hW₀) (div_nonneg hR hu.le)
      _ ≤ _ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hu]
        linarith only [hA₂, huA,
          show R*((L+1)*(2*Real.exp 1)) = (16*R*(L+1)*Real.exp 1)/8 by ring]
  have hDen : (1/8:ℝ) ≤ incomingDenominator S m p := by
    unfold incomingDenominator
    linarith only [hF, (abs_le.mp hδ).1]
  refine ⟨hF, hDen, ?_⟩
  unfold incomingSlope
  dsimp only
  split
  · exact ⟨by have := Real.exp_pos (1:ℝ); linarith, le_rfl⟩
  · have hdp : 0 < incomingDenominator S m p := (by norm_num : (0:ℝ) < 1/8).trans_le hDen
    refine ⟨(le_div_iff₀ hdp).2 ?_, div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hW₀) hdp.le⟩
    have hmul := mul_le_mul_of_nonneg_left hDen (show 0 ≤ 16*Real.exp 1 by positivity)
    linarith only [hmul, hW]

/-- In the outer part of the strip the moving incoming denominator stays
positive at large mass. The constants are uniform in radius, the history,
and the physical time where the local inverse-square bound holds. -/
theorem incoming_denominator_floor
    (hdiag : (S.S 2).1 1 1 = (S.S 2).1 0 0)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ M₀ > (0:ℝ), ∀ (m : ℝ → ℝ) (p : Plane),
      M₀ ≤ m p.1 → pos m p ∈ Icc 3 (d.D+1) →
      |deriv m p.1| ≤ B/(m p.1)^2 →
      1/4 ≤ fieldF S m p ∧ 1/8 ≤ incomingDenominator S m p ∧
        incomingSlope S m p ∈ Icc (-16 * Real.exp 1) 0 := by
  have hc : d.collar < 3 := d.limits.2.2.trans (by norm_num)
  obtain ⟨K, hK, hb⟩ := static_profiles_bounded S hdiag hc
  obtain ⟨H, hH, hf⟩ := incomingFloor_uniform hK (show 1 ≤ d.D by linarith only [d.limits.1]) hB
  exact ⟨H, hH, hf S le_rfl hb⟩

end QG.Scalar.Barriers
