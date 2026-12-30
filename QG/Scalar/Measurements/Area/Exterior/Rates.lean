import QG.Scalar.Measurements.Area.Exterior.Mask

/-! Exponential forms of the frequency cutoff budgets. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Measurements.Area.Exterior

/-- The infrared mask correction gains `exp(−0.9 M K)` in the weighted
norm uniformly in the degree and the real slot. -/
theorem infrared_exponential_correction_bound (R : ℝ) (hR : 0 ≤ R) :
    ∃ C > 0, ∀ (K : ℝ) (odd : Bool) (M n : ℕ) (q : ℝ → ℝ),
      400 ≤ K → Measurable q → MemLp q 2 (volume.restrict (Ioi 0)) →
      let β := Real.exp (-K+2*Real.sqrt K)
      (∀ p ∈ Ioi 0, β < p → q p = 0) →
      (n = M+1 ∨ (n = 0 ∧ ∀ m ≤ M, (∫ p in Ioi (0 : ℝ), p^m*(Real.sqrt p*q p)) = 0)) →
      let G (p : ℝ) := (1+p)*(correctedPacket R odd n q p-q p)^2
      IntegrableOn G (Ioi 0) ∧ (∫ p in Ioi (0 : ℝ), G p) ≤
        C*(Real.exp (-(9/10)*(M : ℝ)*K)*Real.sqrt (∫ p in Ioi (0 : ℝ), q p^2))^2 := by
  obtain ⟨C,hC,hBound⟩ := infrared_correction_bound R hR
  refine ⟨C*Real.exp (2*R)^2, by positivity, ?_⟩
  intro K odd M n q hK hq hL β hS hN
  have hK₀ : 0 ≤ K := by linarith
  have hSqrt : 20 ≤ Real.sqrt K := calc
    (20 : ℝ) = Real.sqrt (20^2) := (Real.sqrt_sq (by norm_num)).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by norm_num; exact hK)
  have hSqrt' : 2*Real.sqrt K ≤ K/10 := by
    have h := mul_nonneg (sub_nonneg.mpr hSqrt) (Real.sqrt_nonneg K)
    nlinarith only [h, Real.sq_sqrt hK₀]
  have hβ : 0 ≤ β := Real.exp_nonneg _
  have hβ₁ : β ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hβP : β^(M+2) ≤ Real.exp (-(9/10)*(M : ℝ)*K) := by
    dsimp only [β]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    have hM : 0 ≤ (M : ℝ) := by positivity
    nlinarith only [hK₀, mul_le_mul_of_nonneg_left hSqrt' (show 0 ≤ (M : ℝ)+2 by positivity)]
  have hE : Real.exp (R*β) ≤ Real.exp R := Real.exp_le_exp.mpr (mul_le_of_le_one_right hR hβ₁)
  let L := Real.sqrt (∫ p in Ioi (0 : ℝ), q p^2)
  have hBudget : R^(M+1)/((M+1).factorial : ℝ)*(β^(M+2)*Real.exp (R*β)*L) ≤
      Real.exp (2*R)*(Real.exp (-(9/10)*(M : ℝ)*K)*L) := calc
    _ ≤ Real.exp R*(Real.exp (-(9/10)*(M : ℝ)*K)*Real.exp R*L) := by
      gcongr
      exact Real.pow_div_factorial_le_exp R hR _
    _ = _ := by rw [show 2*R = R+R by ring, Real.exp_add]; ring
  obtain ⟨hG,hG'⟩ := hBound odd M n β q hβ hq hL hS hN
  refine ⟨hG,hG'.trans ?_⟩
  calc
    _ ≤ C*(Real.exp (2*R)*(Real.exp (-(9/10)*(M : ℝ)*K)*L))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hBudget 2) hC.le
    _ = _ := by ring

/-- A bound retaining the factorial scale when the upper endpoint grows. -/
theorem factorial_cutoff_budget_le (R T : ℝ) (hR : 0 ≤ R) (hT : 0 < T) (n : ℕ) :
    R^n/(n.factorial : ℝ)*(T^(n+1)*Real.exp (R*T)) ≤
      Real.exp (R*T^3+R*T+(1-2*(n : ℝ))*Real.log T) := by
  have hB := Real.pow_div_factorial_le_exp (R*T^3) (by positivity) n
  have hN : (n.factorial : ℝ) ≠ 0 := by positivity
  have hA : Real.exp ((1-2*(n : ℝ))*Real.log T) = T/(T^n)^2 := by
    rw [sub_mul, one_mul, Real.exp_sub, Real.exp_log hT]
    rw [show 2*(n : ℝ)*Real.log T = ((2 : ℕ) : ℝ)*((n : ℝ)*Real.log T) by push_cast; ring,
      Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hT]
  calc
    _ = ((R*T^3)^n/(n.factorial : ℝ))*(Real.exp (R*T)*(T/(T^n)^2)) := by
      rw [mul_pow, pow_succ, ← pow_mul, ← pow_mul]
      field_simp [hT.ne', hN]
      rw [show 3*n = n+n*2 by omega, pow_add]
      ring
    _ ≤ Real.exp (R*T^3)*(Real.exp (R*T)*(T/(T^n)^2)) :=
      mul_le_mul_of_nonneg_right hB (by positivity)
    _ = _ := by rw [Real.exp_add, Real.exp_add, hA]; ring

/-- The moment fit can be large in norm because its support remains below
`β`. The displayed scale inequalities separate the two cutoff costs. -/
theorem difference_exponential_correction_bound (R : ℝ) (hR : 0 ≤ R) :
    ∃ C > 0, ∀ (K T : ℝ) (odd : Bool) (m : ℕ) (y z : ℝ → ℝ),
      1 ≤ T → R*T^3+R*T ≤ (m : ℝ)*Real.log T →
      8*((m : ℝ)+2) ≤ Real.sqrt K → 2*(m : ℝ)*Real.log T ≤ K →
      Measurable y → Measurable z → MemLp y 2 (volume.restrict (Ioi 0)) → MemLp z 2 (volume.restrict (Ioi 0)) →
      Real.sqrt (∫ p in Ioi (0 : ℝ), y p^2) ≤ 1 →
      Real.sqrt (∫ p in Ioi (0 : ℝ), z p^2) ≤ Real.exp (((m : ℝ)+5/4)*K) →
      let β := Real.exp (-K+2*Real.sqrt K)
      (∀ p ∈ Ioi 0, T < p → y p = 0) → (∀ p ∈ Ioi 0, β < p → z p = 0) →
      (∀ j ≤ m, (∫ p in Ioi (0 : ℝ), p^j*(Real.sqrt p*(y p-z p))) = 0) →
      let G (p : ℝ) := (1+p)*(correctedPacket R odd 0 (y-z) p-(y p-z p))^2
      IntegrableOn G (Ioi 0) ∧ (∫ p in Ioi (0 : ℝ), G p) ≤
        C*Real.exp (-(m : ℝ)*Real.log T)^2 := by
  obtain ⟨C,hC,hBound⟩ := difference_correction_bound R hR
  refine ⟨C*(1+Real.exp (2*R))^2,by positivity,?_⟩
  intro K T odd m y z hT hHigh hLow hK hy hz hyL hzL hy₁ hz₁ β hyS hzS hm
  have hT₀ : 0 < T := by linarith
  have hlog : 0 ≤ Real.log T := Real.log_nonneg hT
  have hK₀ : 0 ≤ K := (by positivity : 0 ≤ 2*(m : ℝ)*Real.log T).trans hK
  have hSqrt := Real.sq_sqrt hK₀
  have hLow' : 2*((m : ℝ)+2)*Real.sqrt K ≤ K/4 := by
    have h := mul_le_mul_of_nonneg_right hLow (Real.sqrt_nonneg K)
    nlinarith only [h,hSqrt]
  have hM : 0 ≤ (m : ℝ) := by positivity
  have hLow₀ : 2*Real.sqrt K ≤ K := by nlinarith [Real.sqrt_nonneg K]
  have hβ : 0 ≤ β := Real.exp_nonneg _
  have hβ₁ : β ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  let D := Real.exp (-(m : ℝ)*Real.log T)
  let A := R^(m+1)/((m+1).factorial : ℝ)
  let Y := Real.sqrt (∫ p in Ioi (0 : ℝ), y p^2)
  let Z := Real.sqrt (∫ p in Ioi (0 : ℝ), z p^2)
  have hA : 0 ≤ A := by unfold A; positivity
  have hY : A*(T^(m+2)*Real.exp (R*T)*Y) ≤ D := calc
    _ ≤ A*(T^(m+2)*Real.exp (R*T)) := by
      have h : (T^(m+2)*Real.exp (R*T))*Y ≤ (T^(m+2)*Real.exp (R*T))*1 := by gcongr
      exact mul_le_mul_of_nonneg_left (h.trans_eq (mul_one _)) hA
    _ ≤ Real.exp (R*T^3+R*T+(1-2*((m+1 : ℕ) : ℝ))*Real.log T) := factorial_cutoff_budget_le R T hR hT₀ _
    _ ≤ D := by
      unfold D
      apply Real.exp_le_exp.mpr
      push_cast
      linarith only [hHigh,hlog]
  have hBetaZ : β^(m+2)*Z ≤ Real.exp (-K/2) := calc
    _ ≤ β^(m+2)*Real.exp (((m : ℝ)+5/4)*K) := mul_le_mul_of_nonneg_left hz₁ (by positivity)
    _ ≤ _ := by
      dsimp only [β]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      push_cast
      linarith only [show ((m : ℝ)+2)*(-K+2*Real.sqrt K)+((m : ℝ)+5/4)*K =
        -(3/4)*K+2*((m : ℝ)+2)*Real.sqrt K by ring, hLow']
  have hZ : A*(β^(m+2)*Real.exp (R*β)*Z) ≤ Real.exp (2*R)*D := calc
    _ = A*(Real.exp (R*β)*(β^(m+2)*Z)) := by ring
    _ ≤ Real.exp R*(Real.exp R*Real.exp (-K/2)) := by
      gcongr
      · exact Real.pow_div_factorial_le_exp R hR _
      · exact mul_le_of_le_one_right hR hβ₁
    _ ≤ _ := by
      rw [show 2*R=R+R by ring, Real.exp_add, mul_assoc]
      gcongr
      exact Real.exp_le_exp.mpr (by unfold D at *; linarith)
  have hTotal : A*(T^(m+2)*Real.exp (R*T)*Y+β^(m+2)*Real.exp (R*β)*Z) ≤
      (1+Real.exp (2*R))*D := by
    rw [mul_add,add_mul,one_mul]
    exact add_le_add hY hZ
  obtain ⟨hG,hG'⟩ := hBound odd m T β y z hβ (hβ₁.trans hT) hy hz hyL hzL hyS hzS hm
  refine ⟨hG, hG'.trans ?_⟩
  calc
    _ ≤ C*((1+Real.exp (2*R))*D)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hTotal 2) hC.le
    _ = _ := by ring

end QG.Scalar.Measurements.Area.Exterior
