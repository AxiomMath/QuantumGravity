import QG.Scalar.Dynamics.Einstein.MarkedWords.CutWeights

/-! Pointwise weighted bounds on the cut-supported dilated shear kernel. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private cutoff_scale from QG.Scalar.Fields.Returns.Closing.RareReturnAnnularScale

set_option autoImplicit false
set_option maxHeartbeats 2000000

private theorem shellStretch_one (r L : ℝ) : 1 ≤ shellStretch r L := by
  have h : 1 ≤ rareReturn_annularLog r L := le_max_left _ _
  unfold shellStretch
  linarith

private theorem shell_norm_dilate {L : ℝ} (hL : 0 < L) (v : Space3) :
    ‖L⁻¹ • v‖ = ‖v‖ / L := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), div_eq_mul_inv, mul_comm]

private theorem stretched_shell_support (cut : ShearCut) {L : ℝ} (hL : 0 < L) (k : Shell 3)
    (hw : cut.weight (fun j => L⁻¹ • k j) ≠ 0) :
    let r := ‖k 0‖
    let H := shellStretch r L
    0 < r ∧ ∀ j, r / H ≤ ‖k j‖ ∧ ‖k j‖ ≤ r * H := by
  obtain ⟨ρ, hρ₀, hu, hd⟩ := cutoff_scale cut _ hw
  have hρ : 0 < ρ := (by positivity : 0 < (2 : ℝ)^cut.first).trans_le hρ₀
  let r := ‖k 0‖
  let A := rareReturn_annularLog r L
  let t := ρ/L
  have ht : 0 < t := div_pos hρ hL
  have hu' (j : Fin 3) : t * ‖k j‖ ≤ 2 := by
    have h := hu j
    rw [shell_norm_dilate hL] at h
    convert h using 1
    dsimp only [t]
    ring
  have hd' (j : Fin 3) : 1 < t * Real.sqrt (Real.log (2+ρ)) * ‖k j‖ := by
    have h := hd j
    rw [shell_norm_dilate hL] at h
    convert h using 1
    dsimp only [t]
    ring
  have hr : 0 < r := by
    by_contra! hr
    have hzero : r = 0 := le_antisymm hr (norm_nonneg _)
    have h := hd' 0
    change 1 < t * Real.sqrt (Real.log (2+ρ)) * r at h
    rw [hzero, mul_zero] at h
    exact (by norm_num : ¬ (1 : ℝ) < 0) h
  have htBound : t ≤ 2/r := (le_div_iff₀ hr).mpr (hu' 0)
  have hρBound : ρ ≤ 2*L/r := by
    calc
      ρ = t*L := (div_mul_cancel₀ ρ hL.ne').symm
      _ ≤ (2/r)*L := mul_le_mul_of_nonneg_right htBound hL.le
      _ = _ := by ring
  have hA : 1 ≤ A := le_max_left _ _
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hlog : Real.sqrt (Real.log (2+ρ)) ≤ A := by
    refine (Real.sqrt_le_sqrt (Real.log_le_log (by positivity) ?_)).trans (le_max_right _ _)
    apply add_le_add_right
    rw [add_mul, one_mul, div_mul_eq_mul_div]
    linarith only [hρBound, hL.le]
  have hlower (j : Fin 3) : 1 ≤ t * A * ‖k j‖ :=
    (hd' j).le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog ht.le)
      (norm_nonneg _))
  refine ⟨hr, fun j => ⟨?_, ?_⟩⟩
  · apply (div_le_iff₀ (by dsimp only [shellStretch]; positivity)).mpr
    have h := (hlower j).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right htBound hA₀) (norm_nonneg (k j)))
    calc
      r = r*1 := (mul_one r).symm
      _ ≤ r * ((2/r) * A * ‖k j‖) := mul_le_mul_of_nonneg_left h hr.le
      _ = ‖k j‖ * shellStretch r L := by
        change _ = ‖k j‖ * (2*A)
        field_simp [hr.ne']
  · calc
      ‖k j‖ = 1 * ‖k j‖ := (one_mul _).symm
      _ ≤ (t * A * r) * ‖k j‖ := mul_le_mul_of_nonneg_right (hlower 0) (norm_nonneg _)
      _ = (t * ‖k j‖) * (r*A) := by ring
      _ ≤ 2 * (r*A) := mul_le_mul_of_nonneg_right (hu' j) (mul_nonneg hr.le hA₀)
      _ = r * shellStretch r L := by change _ = r * (2*A); ring

private theorem first_leg_kernel_ratio {J a H : ℝ} (hJ : 0 ≤ J) (ha : 0 < a) (hH : 0 < H)
    (q : Shell 3) (hFirst : ‖q 0‖ = a)
    (hs : ∀ i, a/H ≤ ‖q i‖ ∧ ‖q i‖ ≤ a*H) :
    J * (∑ j, ‖q j‖) / Real.sqrt (∏ j, ‖q j‖) ≤ 3*J*H^2 / Real.sqrt a := by
  have hsum : (∑ j, ‖q j‖) ≤ 3 * (a*H) := by
    calc
      _ ≤ ∑ _ : Fin 3, a*H := Finset.sum_le_sum fun _ _ => (hs _).2
      _ = _ := by simp
  have hprod : a * (a/H)^2 ≤ ∏ j, ‖q j‖ := by
    rw [Fin.prod_univ_three, hFirst, pow_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hs 1).1 (hs 2).1 (by positivity) (norm_nonneg _)) ha.le
  have hRoot : Real.sqrt (a * (a/H)^2) = Real.sqrt a * (a/H) := by
    rw [Real.sqrt_mul ha.le, Real.sqrt_sq (by positivity)]
  calc
    _ ≤ J * (3*(a*H)) / Real.sqrt (a * (a/H)^2) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsum hJ)
        (Real.sqrt_pos_of_pos (by positivity)) (Real.sqrt_le_sqrt hprod)
    _ = _ := by
      rw [hRoot]
      field_simp [ha.ne', hH.ne', (Real.sqrt_pos.2 ha).ne']

private theorem stretched_kernel_bound {K : Shell 3 → ℂ} {J L r H : ℝ} (hJ : 0 ≤ J)
    (hL : 0 < L) (hr : 0 < r) (hH : 0 < H)
    (hratio : ∀ q, ‖K q‖ ≤ J * (∑ j, ‖q j‖) / Real.sqrt (∏ j, ‖q j‖))
    (k : Shell 3) (hFirst : ‖k 0‖ = r)
    (hs : ∀ i, r/H ≤ ‖k i‖ ∧ ‖k i‖ ≤ r*H) :
    ‖rareReturn_dilatedShell L K k‖ ≤ (3*J/L) * H^2 * r^(-1/2 : ℝ) := by
  let q : Shell 3 := fun j => L⁻¹ • k j
  let a := r/L
  have ha : 0 < a := div_pos hr hL
  have hFirst' : ‖q 0‖ = a := by dsimp only [q, a]; rw [shell_norm_dilate hL, hFirst]
  have hs' (i : Fin 3) : a/H ≤ ‖q i‖ ∧ ‖q i‖ ≤ a*H := by
    change a/H ≤ ‖L⁻¹ • k i‖ ∧ ‖L⁻¹ • k i‖ ≤ a*H
    rw [shell_norm_dilate hL]
    constructor
    · rw [show a/H = (r/H)/L by dsimp only [a]; ring]
      exact div_le_div_of_nonneg_right (hs i).1 hL.le
    · rw [show a*H = (r*H)/L by dsimp only [a]; ring]
      exact div_le_div_of_nonneg_right (hs i).2 hL.le
  have h := (hratio q).trans (first_leg_kernel_ratio hJ ha hH q hFirst' hs')
  change ‖(L^(-3/2 : ℝ) : ℝ) * K q‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hL.le _)]
  refine (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hL.le _)).trans_eq ?_
  have hPower : L^(-3/2 : ℝ) * Real.sqrt L = L⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL, show (-3/2 : ℝ) + 1/2 = -1 by norm_num,
      Real.rpow_neg_one]
  dsimp only [a]
  rw [Real.sqrt_div hr.le, div_div_eq_mul_div, show (-1/2 : ℝ) = -(1/2) by ring,
    Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow]
  calc
    _ = (L^(-3/2 : ℝ) * Real.sqrt L) * (3*J*H^2 / Real.sqrt r) := by ring
    _ = _ := by rw [hPower]; ring

private theorem stretched_removal_weight (m : ℕ) (v : Space3) {r H : ℝ}
    (hr : 0 < r) (hH : 1 ≤ H) (hl : r/H ≤ ‖v‖) (hu : ‖v‖ ≤ r*H) :
    probeRemovalWeight m v ≤ H^(m+1) * (1+r)^m * (1+r^(-1/2 : ℝ)) := by
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hPoly : 1 + ‖v‖ ≤ H*(1+r) := by
    rw [mul_add, mul_one, mul_comm H r]
    exact add_le_add hH hu
  have hHalf : ‖v‖^(-1/2 : ℝ) ≤ H*r^(-1/2 : ℝ) := by
    have hPow : H^(1/2 : ℝ) ≤ H := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hH (by norm_num : (1/2 : ℝ) ≤ 1)
    calc
      _ ≤ (r/H)^(-1/2 : ℝ) := Real.rpow_le_rpow_of_nonpos (div_pos hr hH₀) hl (by norm_num)
      _ = H^(1/2 : ℝ) * r^(-1/2 : ℝ) := by
        rw [Real.div_rpow hr.le hH₀.le, show (-1/2 : ℝ) = -(1/2) by ring, Real.rpow_neg hH₀.le,
          div_inv_eq_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right hPow (Real.rpow_nonneg hr.le _)
  have hSing : 1 + ‖v‖^(-1/2 : ℝ) ≤ H*(1+r^(-1/2 : ℝ)) := by
    rw [mul_add, mul_one]
    exact add_le_add hH hHalf
  unfold probeRemovalWeight removalWeight
  calc
    _ ≤ (H*(1+r))^m * (H*(1+r^(-1/2 : ℝ))) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hPoly m) hSing (by positivity) (by positivity)
    _ = _ := by rw [mul_pow, pow_succ]; ring

private theorem stretched_envelope (v : Space3) {r H : ℝ} (hr : 0 < r) (hH : 1 ≤ H)
    (hv : 0 < ‖v‖) (hu : ‖v‖ ≤ r*H) :
    1 ≤ (H^3 * r^(5/4 : ℝ) * (1+r)) * probePlaneEnvelope v := by
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have hPow : H^(5/4 : ℝ) ≤ H^2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hH (by norm_num)
  have hRad : ‖v‖^(5/4 : ℝ) ≤ r^(5/4 : ℝ)*H^2 := by
    calc
      _ ≤ (r*H)^(5/4 : ℝ) := Real.rpow_le_rpow hv.le hu (by norm_num)
      _ = _ * H^(5/4 : ℝ) := Real.mul_rpow hr.le hH₀
      _ ≤ _ := mul_le_mul_of_nonneg_left hPow (Real.rpow_nonneg hr.le _)
  have hPoly : 1 + ‖v‖ ≤ H*(1+r) := by
    rw [mul_add, mul_one, mul_comm H r]
    exact add_le_add hH hu
  have h := mul_le_mul hRad hPoly (by positivity) (by positivity)
  have hp : 0 < ‖v‖^(5/4 : ℝ) * (1+‖v‖) := by positivity
  unfold probePlaneEnvelope
  rw [show (-5/4 : ℝ) = -(5/4) by ring, Real.rpow_neg hv.le]
  calc
    1 ≤ (r^(5/4 : ℝ)*H^2 * (H*(1+r))) / (‖v‖^(5/4 : ℝ) * (1+‖v‖)) :=
      (le_div_iff₀ hp).mpr (by simpa only [one_mul] using h)
    _ = _ := by rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring

private theorem radial_leg_loss {r : ℝ} (hr : 0 < r) :
    r^(3/4 : ℝ) * (1+r^(-1/2 : ℝ))^2 ≤ 4*(1+r)*legLoss r := by
  by_cases hs : r ≤ 1
  · have h : 1 ≤ r^(-1/2 : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hs (by norm_num)
    have hSq : (1+r^(-1/2 : ℝ))^2 ≤ (2*r^(-1/2 : ℝ))^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [h]) _
    have hPow : (r^(-1/2 : ℝ))^2 = r^(-1 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
      norm_num
    calc
      _ ≤ r^(3/4 : ℝ) * (2*r^(-1/2 : ℝ))^2 :=
        mul_le_mul_of_nonneg_left hSq (Real.rpow_nonneg hr.le _)
      _ = 4*(r^(3/4 : ℝ) * r^(-1 : ℝ)) := by rw [mul_pow, hPow]; ring
      _ = 4*r^(-1/4 : ℝ) := by rw [← Real.rpow_add hr]; norm_num
      _ ≤ _ := by
        have hLoss : r^(-1/4 : ℝ) ≤ legLoss r := le_max_right _ _
        exact (mul_le_mul_of_nonneg_left hLoss (by norm_num)).trans
          (mul_le_mul_of_nonneg_right (by linarith only [hr]) (zero_le_one.trans (le_max_left _ _)))
  · have hr₁ : 1 ≤ r := le_of_lt (not_le.mp hs)
    have h : r^(-1/2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr₁ (by norm_num)
    have hSq : (1+r^(-1/2 : ℝ))^2 ≤ 4 := by
      simpa only [show (2 : ℝ)^2 = 4 by norm_num] using
        (pow_le_pow_left₀ (by positivity : 0 ≤ 1+r^(-1/2 : ℝ)) (by linarith only [h] : 1+r^(-1/2 : ℝ) ≤ 2) 2)
    have hRad : r^(3/4 : ℝ) ≤ r := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr₁ (by norm_num : (3/4 : ℝ) ≤ 1)
    calc
      _ ≤ r*4 := mul_le_mul hRad hSq (sq_nonneg _) hr.le
      _ ≤ 4*(1+r)*legLoss r := by
        have hLoss : 1 ≤ legLoss r := le_max_left _ _
        exact (show r*4 ≤ 4*(1+r) by linarith).trans (le_mul_of_one_le_right (by positivity) hLoss)

/-- The two retained weights admit a pointwise envelope on the first free leg,
uniformly in the dilation and without restricting the contracted frequency. -/
theorem weighted_dilated_shell (cut : ShearCut) {K : Shell 3 → ℂ} {J : ℝ} (hJ : 0 < J)
    (hratio : ∀ k, ‖K k‖ ≤ J * (∑ j, ‖k j‖) / Real.sqrt (∏ j, ‖k j‖))
    (hz : ∀ k, cut.weight k = 0 → K k = 0) :
    ∀ m : ℕ, ∀ {L : ℝ}, 1 ≤ L → ∀ k : Shell 3,
      let r := ‖k 0‖
      ‖rareReturn_dilatedShell L K k‖ * probeRemovalWeight m (k 1) * probeRemovalWeight m (k 2) ≤
        12*J/L * shellStretch r L ^ (2*m+10) * ((1+r)^(2*m+2) * legLoss r) * probePlaneEnvelope (k 1) := by
  intro m L hL k
  let r := ‖k 0‖
  let H := shellStretch r L
  let envelope := probePlaneEnvelope (k 1)
  change _ ≤ 12*J/L * H^(2*m+10) * ((1+r)^(2*m+2)*legLoss r) * envelope
  have hH : 1 ≤ H := shellStretch_one r L
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hEnvelope : 0 ≤ envelope := by dsimp only [envelope, probePlaneEnvelope]; positivity
  have hLoss : 0 ≤ legLoss r := zero_le_one.trans (le_max_left _ _)
  let q : Shell 3 := fun j => L⁻¹ • k j
  by_cases hq : K q = 0
  · have hZero : rareReturn_dilatedShell L K k = 0 := by
      simp only [rareReturn_dilatedShell, ← show q = (fun j => L⁻¹ • k j) from rfl, hq, mul_zero]
    rw [hZero, norm_zero, zero_mul, zero_mul]
    positivity
  have hCut : cut.weight q ≠ 0 := fun h => hq (hz q h)
  obtain ⟨hr, hs⟩ := stretched_shell_support cut hL₀ k hCut
  have hv : 0 < ‖k 1‖ := (div_pos hr hH₀).trans_le (hs 1).1
  have hKernel := stretched_kernel_bound hJ.le hL₀ hr hH₀ hratio k rfl hs
  let W := H^(m+1) * (1+r)^m * (1+r^(-1/2 : ℝ))
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hW₁ : probeRemovalWeight m (k 1) ≤ W :=
    stretched_removal_weight m _ hr hH (hs 1).1 (hs 1).2
  have hW₂ : probeRemovalWeight m (k 2) ≤ W :=
    stretched_removal_weight m _ hr hH (hs 2).1 (hs 2).2
  let E := H^3 * r^(5/4 : ℝ) * (1+r)
  have hE : 1 ≤ E*envelope := stretched_envelope (k 1) hr hH hv (hs 1).2
  have hCombine : H^2 * (H^(m+1))^2 * H^3 = H^(2*m+7) := by
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1
    omega
  have hPolynomial : ((1+r)^m)^2 * (1+r) = (1+r)^(2*m+1) := by
    rw [← pow_mul, ← pow_succ]
    congr 1
    omega
  have hRadial : r^(-1/2 : ℝ) * r^(5/4 : ℝ) * (1+r^(-1/2 : ℝ))^2 ≤ 4*(1+r)*legLoss r := by
    rw [← Real.rpow_add hr, show (-1/2 : ℝ)+5/4 = 3/4 by norm_num]
    exact radial_leg_loss hr
  have hCoeff : 0 ≤ (3*J/L * H^(2*m+7) * (1+r)^(2*m+1)) := by positivity
  have hKPrice : 0 ≤ (3*J/L) * H^2 * r^(-1/2 : ℝ) := by positivity
  have hWeight (v : Space3) : 0 ≤ probeRemovalWeight m v :=
    mul_nonneg (by positivity) (removalWeight_nonneg v)
  calc
    _ ≤ ((3*J/L) * H^2 * r^(-1/2 : ℝ)) * W * W :=
      mul_le_mul (mul_le_mul hKernel hW₁ (hWeight _) hKPrice)
        hW₂ (hWeight _) (mul_nonneg hKPrice hW)
    _ ≤ ((3*J/L) * H^2 * r^(-1/2 : ℝ)) * W * W * (E*envelope) :=
      le_mul_of_one_le_right (mul_nonneg (mul_nonneg hKPrice hW) hW) hE
    _ = (3*J/L * H^(2*m+7) * (1+r)^(2*m+1)) *
        (r^(-1/2 : ℝ) * r^(5/4 : ℝ) * (1+r^(-1/2 : ℝ))^2) * envelope := by
      rw [← hCombine, ← hPolynomial]
      dsimp only [W, E]
      ring
    _ ≤ (3*J/L * H^(2*m+7) * (1+r)^(2*m+1)) * (4*(1+r)*legLoss r) * envelope :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRadial hCoeff) hEnvelope
    _ = (12*J/L) * H^(2*m+7) * ((1+r)^(2*m+2)*legLoss r) * envelope := by
      rw [show 2*m+2 = (2*m+1)+1 by omega, pow_succ (1+r)]
      ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH (by omega)) (by positivity))
        (mul_nonneg (by positivity) hLoss)) hEnvelope

end QG.Scalar.Dynamics.Einstein
