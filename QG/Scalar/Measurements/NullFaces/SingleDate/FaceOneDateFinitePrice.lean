import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDatePriceProfile
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite price summation with the original good and ordinary lists. -/

noncomputable section

open scoped BigOperators

namespace QG.Scalar.Laboratory

/-- The ordinary-size price divisor in the whole-space cheaper bound. -/
def oneDateSlowPrice (d : ℝ) : ℝ :=
  2 + Real.log (Real.log (Real.exp (Real.exp 1) + d))

theorem oneDateSlowPrice_pos {d : ℝ} (hd : 1 ≤ d) : 0 < oneDateSlowPrice d := by
  have h : Real.exp (Real.exp 1) ≤ Real.exp (Real.exp 1) + d := by linarith
  have hlog := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp] at hlog
  have h₁ : 1 ≤ Real.exp 1 := by simp
  have h₂ := Real.log_nonneg (h₁.trans hlog)
  unfold oneDateSlowPrice
  linarith

/-- The logarithmic ordinary-size loss can be charged against one
eighth of a power in the unrestricted finite price estimate. -/
theorem oneDateSlowPrice_le {d : ℝ} (hd : 1 ≤ d) :
    oneDateSlowPrice d ≤ (10 + Real.log (Real.exp (Real.exp 1) + 1)) * d ^ (1/8 : ℝ) := by
  let C := Real.exp (Real.exp 1) + 1
  have hd₀ : 0 < d := zero_lt_one.trans_le hd
  have hC₀ : 0 < C := by dsimp [C]; positivity
  have hC₁ : 1 ≤ C := by dsimp [C]; linarith [Real.exp_pos (Real.exp 1)]
  have h₁ : Real.exp (Real.exp 1) + d ≤ C * d := by
    dsimp [C]
    nlinarith only [mul_nonneg (Real.exp_pos (Real.exp 1)).le (sub_nonneg.mpr hd)]
  have h₂ := Real.log_le_log (by positivity : 0 < Real.exp (Real.exp 1) + d) h₁
  rw [Real.log_mul hC₀.ne' hd₀.ne'] at h₂
  have h₃ : 0 < Real.log (Real.exp (Real.exp 1) + d) := by
    have he : Real.exp (Real.exp 1) ≤ Real.exp (Real.exp 1) + d := by linarith
    have hh := Real.log_le_log (Real.exp_pos _) he
    rw [Real.log_exp] at hh
    exact (Real.exp_pos 1).trans_le hh
  have h₄ := Real.log_le_sub_one_of_pos h₃
  have h₅ := Real.log_le_rpow_div hd₀.le (by norm_num : 0 < (1/8 : ℝ))
  have h₆ := Real.one_le_rpow hd (by norm_num : 0 ≤ (1/8 : ℝ))
  have h₇ : 0 ≤ Real.log C := Real.log_nonneg hC₁
  change 2 + Real.log (Real.log (Real.exp (Real.exp 1) + d)) ≤ (10 + Real.log C) * d ^ (1/8 : ℝ)
  nlinarith only [h₂, h₄, h₅, h₆, mul_nonneg h₇ (sub_nonneg.mpr h₆)]

private theorem oneDateOverhead_le {B m ρ d : ℝ} (hB : 1 ≤ B) (hm : 1 ≤ m)
    (hρ : 1 ≤ ρ) (hBm : B ≤ ρ*m) (hd : 1 ≤ d) :
    (2+B+m+d) ^ (1/4 : ℝ) ≤ (2*(3+ρ)) ^ (1/4 : ℝ) * m ^ (1/4 : ℝ) * d ^ (1/4 : ℝ) := by
  have hs : 1 ≤ 2+B+m := by linarith
  have hs' : 2+B+m ≤ (3+ρ)*m := by nlinarith only [hm,hBm]
  have h : 2+B+m+d ≤ 2*(3+ρ)*m*d := by
    calc
      _ ≤ 2*(2+B+m)*d := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hd), hd, hs]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hd)
        linarith only [hs']
  refine (Real.rpow_le_rpow (by linarith) h (by norm_num)).trans_eq ?_
  rw [Real.mul_rpow (by linarith : 0 ≤ 2*(3+ρ)*m) (by linarith : 0 ≤ d),
    Real.mul_rpow (by linarith : 0 ≤ 2*(3+ρ)) (by linarith : 0 ≤ m)]

private theorem oneDateVolumePrice_weighted {B m ρ d W : ℝ} (hB : 1 ≤ B) (hm : 1 ≤ m)
    (hρ : 1 ≤ ρ) (hBm : B ≤ ρ*m) (hd : 1 ≤ d)
    (hW' : W ≤ 1 + (Real.log d)^2) :
    W * ((2+B+m+d) ^ (1/4 : ℝ) + (B*d) ^ (3/4 : ℝ)) ≤
      (257 * (10 + Real.log (Real.exp (Real.exp 1) + 1)) *
        ((2*(3+ρ)) ^ (1/4 : ℝ) + ρ ^ (3/4 : ℝ))) * m * (d / oneDateSlowPrice d) := by
  let L := 10 + Real.log (Real.exp (Real.exp 1) + 1)
  have hslow := oneDateSlowPrice_pos hd
  have hd₀ : 0 ≤ d := zero_le_one.trans hd
  have hm₀ : 0 ≤ m := zero_le_one.trans hm
  have hW'' := hW'.trans (oneDateFlagWeight_le hd)
  have hL : 0 ≤ L := by
    dsimp [L]
    exact add_nonneg (by norm_num) (Real.log_nonneg (by linarith [Real.exp_pos (Real.exp 1)]))
  have hc : 0 ≤ 2*(3+ρ) := by linarith
  have hle (s : ℝ) (h : (1/4 : ℝ)+s ≤ 1) :
      d ^ (1/8 : ℝ) * (d ^ s * d ^ (1/8 : ℝ)) ≤ d := by
    rw [← Real.rpow_add (zero_lt_one.trans_le hd), ← Real.rpow_add (zero_lt_one.trans_le hd)]
    apply Real.rpow_le_self_of_one_le hd
    linarith
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hslow).mpr
  · -- First charge the ordinary price divisor against the two envelopes.
    rw [mul_add, add_mul]
    have hZ := oneDateOverhead_le hB hm hρ hBm hd
    have hB' : (B*d) ^ (3/4 : ℝ) ≤ ρ ^ (3/4 : ℝ) * m * d ^ (3/4 : ℝ) := by
      rw [Real.mul_rpow (by linarith : 0 ≤ B) hd₀]
      gcongr
      refine (Real.rpow_le_rpow (by linarith : 0 ≤ B) hBm (by norm_num)).trans ?_
      rw [Real.mul_rpow (by linarith : 0 ≤ ρ) hm₀]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hm (by norm_num)) (by positivity)
    have htop (J : ℝ) (hJ : 0 ≤ J) (s : ℝ) (hs : (1/4 : ℝ)+s ≤ 1)
        (g : ℝ) (hg : 0 ≤ g) (hh : g ≤ J*m*d^s) :
        W*g*oneDateSlowPrice d ≤ 257*L*J*m*d := by
      calc
        _ ≤ (257*d^(1/8 : ℝ))*(J*m*d^s)*(L*d^(1/8 : ℝ)) := by
          gcongr
          exact oneDateSlowPrice_le hd
        _ = (257*L*J*m) * (d^(1/8 : ℝ)*(d^s*d^(1/8 : ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hle s hs) (by positivity)
    have h₁ := htop ((2*(3+ρ)) ^ (1/4 : ℝ)) (Real.rpow_nonneg hc _) (1/4) (by norm_num)
      ((2+B+m+d) ^ (1/4 : ℝ)) (by positivity)
      (hZ.trans (by gcongr; exact Real.rpow_le_self_of_one_le hm (by norm_num)))
    have h₂ := htop (ρ ^ (3/4 : ℝ)) (Real.rpow_nonneg (by linarith) _) (3/4) (by norm_num)
      ((B*d) ^ (3/4 : ℝ)) (by positivity) hB'
    dsimp [L] at h₁ h₂ ⊢
    linarith only [h₁,h₂]

private theorem oneDateGoodPrice_weighted {B m ρ A W : ℝ} (hB : 1 ≤ B) (hm : 1 ≤ m)
    (hρ : 1 ≤ ρ) (hBm : B ≤ ρ*m) (hA : 1 ≤ A)
    (hWA : W ≤ 1 + (Real.log A)^2)
    (hWC : W ≤ 1 + (Real.log (A / oneDateCrossover B))^2) :
    W * ((2+B+m+A) ^ (1/4 : ℝ) + oneDateGoodInformation B A) ≤
      (257 * (2*(3+ρ)) ^ (1/4 : ℝ) + 585 * ρ ^ (33/32 : ℝ)) * m ^ (33/32 : ℝ) * A := by
  have hZ := oneDateOverhead_le hB hm hρ hBm hA
  have hW' := hWA.trans (oneDateFlagWeight_le hA)
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hc : 0 < oneDateCrossover B := Real.rpow_pos_of_pos (zero_lt_one.trans_le hB) _
  have hG : 0 ≤ oneDateGoodInformation B A := by
    unfold oneDateGoodInformation
    apply mul_nonneg (by positivity)
    split_ifs with h
    · exact Real.rpow_nonneg (div_nonneg hA₀ hc.le) _
    · have hl : 1 ≤ A / oneDateCrossover B :=
        (one_le_div hc).mpr (le_of_lt (lt_of_not_ge h))
      exact mul_nonneg (by positivity) (by linarith [Real.log_nonneg hl])
  have hB' : B^(33/32 : ℝ) ≤ ρ^(33/32 : ℝ)*m^(33/32 : ℝ) := by
    rw [← Real.mul_rpow (by linarith : 0 ≤ ρ) (by linarith : 0 ≤ m)]
    exact Real.rpow_le_rpow (by linarith) hBm (by norm_num)
  have hZ' : W * (2+B+m+A)^(1/4 : ℝ) ≤
      (257 * (2*(3+ρ)) ^ (1/4 : ℝ)) * m ^ (33/32 : ℝ) * A := by
    calc
      _ ≤ (257*A^(1/8 : ℝ)) * ((2*(3+ρ))^(1/4 : ℝ)*m^(1/4 : ℝ)*A^(1/4 : ℝ)) :=
        mul_le_mul hW' hZ (by positivity) (by positivity)
      _ = (257*(2*(3+ρ))^(1/4 : ℝ))*m^(1/4 : ℝ)*A^(3/8 : ℝ) := by
        rw [show (257*A^(1/8 : ℝ)) * ((2*(3+ρ))^(1/4 : ℝ)*m^(1/4 : ℝ)*A^(1/4 : ℝ)) =
          (257*(2*(3+ρ))^(1/4 : ℝ))*m^(1/4 : ℝ)*(A^(1/8 : ℝ)*A^(1/4 : ℝ)) by ring,
          ← Real.rpow_add (zero_lt_one.trans_le hA)]
        norm_num
      _ ≤ _ := by
        have hm' : m^(1/4 : ℝ) ≤ m^(33/32 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hm (by norm_num)
        have hA' : A^(3/8 : ℝ) ≤ A := Real.rpow_le_self_of_one_le hA (by norm_num)
        gcongr
  have hG' := (mul_le_mul_of_nonneg_right hWC hG).trans
    (oneDateGoodInformation_weighted (zero_lt_one.trans_le hB) (zero_lt_one.trans_le hA))
  have hGB : W * oneDateGoodInformation B A ≤
      (585*ρ^(33/32 : ℝ))*m^(33/32 : ℝ)*A := by
    refine hG'.trans ?_
    rw [mul_assoc (585 : ℝ) _ (m^(33/32 : ℝ))]
    gcongr
  rw [mul_add, add_mul, add_mul]
  exact add_le_add hZ' hGB

/-- The ordinary price is used on the bad set, and the discounted edge on the good set. -/
def oneDateComponentCost (good : Bool) (s : ℝ) : ℝ :=
  if good then s else s / oneDateSlowPrice s

/-- The passive information envelope, including the low-list overhead. -/
def oneDateComponentProfile (B m : ℝ) (good : Bool) (s : ℝ) : ℝ :=
  (2+B+m+s) ^ (1/4 : ℝ) +
    if good then oneDateGoodInformation B s else (B*s) ^ (3/4 : ℝ)

private theorem oneDateComponentCost_nonneg (good : Bool) {s : ℝ} (hs : 1 ≤ s) :
    0 ≤ oneDateComponentCost good s := by
  cases good <;> simp [oneDateComponentCost, zero_le_one.trans hs,
    div_nonneg (zero_le_one.trans hs) (oneDateSlowPrice_pos hs).le]

theorem oneDateComponentProfile_overhead {B m s : ℝ} (hB : 1 ≤ B) (hm : 1 ≤ m)
    (hs : 1 ≤ s) (good : Bool) :
    s ^ (1/4 : ℝ) ≤ oneDateComponentProfile B m good s := by
  have h := Real.rpow_le_rpow (zero_le_one.trans hs)
    (show s ≤ 2+B+m+s by linarith) (show 0 ≤ (1/4 : ℝ) by norm_num)
  refine h.trans (le_add_of_nonneg_right ?_)
  cases good
  · simp only [Bool.false_eq_true, ite_false]
    positivity
  · simp only [ite_true]
    have hB₀ : 0 < B := zero_lt_one.trans_le hB
    have hs₀ : 0 ≤ s := zero_le_one.trans hs
    have hc : 0 < oneDateCrossover B := Real.rpow_pos_of_pos hB₀ _
    unfold oneDateGoodInformation
    apply mul_nonneg (Real.rpow_nonneg hB₀.le _)
    split_ifs with h
    · exact Real.rpow_nonneg (div_nonneg hs₀ hc.le) _
    · exact mul_nonneg (Real.rpow_nonneg (div_nonneg hs₀ hc.le) _)
        (by linarith [Real.log_nonneg ((one_le_div hc).mpr (lt_of_not_ge h).le)])

/-- Sum the two weighted price lists against their joint first moment.
Weights are divided by the common multiplier from the amplitude argument. -/
theorem oneDateFiniteEnvelope (ρ : ℝ) (hρ : 1 ≤ ρ) : ∃ C > 0,
    ∀ {ι : Type} (J : Finset ι) (good : ι → Bool) (s p W : ι → ℝ) {B m budget : ℝ},
    1 ≤ B → 1 ≤ m → B ≤ ρ*m →
    (∀ j ∈ J, 1 ≤ s j) → (∀ j ∈ J, 0 ≤ p j) →
    (∀ j ∈ J, W j ≤ 1 + (Real.log (s j))^2) →
    (∀ j ∈ J, good j = true → W j ≤ 1 + (Real.log (s j / oneDateCrossover B))^2) →
    (∑ j ∈ J, p j * oneDateComponentCost (good j) (s j)) ≤ budget →
    (∑ j ∈ J, p j * W j * oneDateComponentProfile B m (good j) (s j)) ≤
      C * m ^ (33/32 : ℝ) * budget := by
  let Cg := 257 * (2*(3+ρ)) ^ (1/4 : ℝ) + 585 * ρ ^ (33/32 : ℝ)
  let Co := 257 * (10 + Real.log (Real.exp (Real.exp 1) + 1)) *
    ((2*(3+ρ)) ^ (1/4 : ℝ) + ρ ^ (3/4 : ℝ))
  have hρ₀ : 0 < ρ := zero_lt_one.trans_le hρ
  have hc : 0 < 2*(3+ρ) := by linarith
  have hCg : 0 < Cg := by dsimp [Cg]; positivity
  refine ⟨max Cg Co, hCg.trans_le (le_max_left _ _), ?_⟩
  intro ι J good s p W B m budget hB hm hBm hs hp hW₀ hWc hbudget
  have hm₀ : 0 ≤ m := zero_le_one.trans hm
  have hm' : m ≤ m^(33/32 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one m]
    exact Real.rpow_le_rpow_of_exponent_le hm (by norm_num)
  calc
    _ ≤ ∑ j ∈ J, (max Cg Co * m^(33/32 : ℝ)) *
        (p j * oneDateComponentCost (good j) (s j)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hcost := oneDateComponentCost_nonneg (good j) (hs j hj)
      have hsplit : max Cg Co * m^(33/32 : ℝ) * (p j * oneDateComponentCost (good j) (s j)) =
          p j * (max Cg Co * m^(33/32 : ℝ) * oneDateComponentCost (good j) (s j)) := by ring
      rw [mul_assoc, hsplit]
      apply mul_le_mul_of_nonneg_left _ (hp j hj)
      cases hgood : good j
      · have h := oneDateVolumePrice_weighted hB hm hρ hBm (hs j hj) (hW₀ j hj)
        simp only [oneDateComponentProfile, oneDateComponentCost, hgood,
          Bool.false_eq_true, ite_false] at hcost ⊢
        apply h.trans
        apply mul_le_mul_of_nonneg_right _ hcost
        exact mul_le_mul (le_max_right _ _) hm' hm₀ (hCg.le.trans (le_max_left _ _))
      · have h := oneDateGoodPrice_weighted hB hm hρ hBm
          (hs j hj) (hW₀ j hj) (hWc j hj hgood)
        simp only [oneDateComponentProfile, oneDateComponentCost, ite_true]
        apply h.trans
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hm₀ _))
          (zero_le_one.trans (hs j hj))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hbudget (by
        exact mul_nonneg (hCg.le.trans (le_max_left _ _)) (Real.rpow_nonneg hm₀ _))

end QG.Scalar.Laboratory
