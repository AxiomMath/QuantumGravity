import QG.Scalar.Dynamics.Einstein.Fluctuations.JointPair
import QG.Scalar.Dynamics.Einstein.MarkedWords.ProbePlane
import QG.Scalar.Dynamics.Einstein.MarkedWords.ShellBound
import QG.Scalar.Dynamics.Einstein.MarkedWords.ShellStretch

/-! Polynomial plane costs for a dilated cut-supported shear. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Removal
open QG.Scalar.Measurements.Laboratory (jointLabelWeight)
open private shellStretch_one stretched_shell_support stretched_kernel_bound stretched_envelope
  from QG.Scalar.Dynamics.Einstein.MarkedWords.ShellBound
open private probe_plane_envelope_mem from QG.Scalar.Dynamics.Einstein.MarkedWords.ProbePlane
open private firstLeg_mem_bound from QG.Boson.PlaneSquare
open private firstLeg_apply from QG.Boson.Removal.Spin

set_option autoImplicit false

private theorem jointLabelWeight_one_le (m : ℕ) (k : Space3) : 1 ≤ jointLabelWeight m k :=
  one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg k))

private theorem joint_dilated_shell (cut : ShearCut) {J ε : ℝ} (hJ : 0 < J)
    (hε : 0 < ε) (m : ℕ) :
    ∃ D > (0 : ℝ), ∀ {K : Shell 3 → ℂ},
      (∀ q, ‖K q‖ ≤ J * (∑ j, ‖q j‖) / Real.sqrt (∏ j, ‖q j‖)) →
      (∀ q, cut.weight q = 0 → K q = 0) → ∀ {L : ℝ}, 1 ≤ L → ∀ k : Shell 3,
      ‖rareReturn_dilatedShell L K k‖ * jointLabelWeight m (k 1) * jointLabelWeight m (k 2) ≤
        D * (L ^ ε / L) * jointLabelWeight (2 * m + 2) (k 0) * probePlaneEnvelope (k 1) := by
  obtain ⟨B, hB, hPower⟩ := shellStretch_power (2 * m + 5) hε
  refine ⟨3 * J * B, by positivity, ?_⟩
  intro K hRatio hZero L hL k
  have hL₀ := zero_lt_one.trans_le hL
  let r := ‖k 0‖
  let H := shellStretch r L
  let E := probePlaneEnvelope (k 1)
  have hE : 0 ≤ E := by unfold E probePlaneEnvelope; positivity
  by_cases hz : K (fun j => L⁻¹ • k j) = 0
  · simp only [rareReturn_dilatedShell, hz, mul_zero, norm_zero, zero_mul]
    exact mul_nonneg (by unfold jointLabelWeight; positivity) hE
  have hCut : cut.weight (fun j => L⁻¹ • k j) ≠ 0 := fun h => hz (hZero _ h)
  obtain ⟨hr, hs⟩ := stretched_shell_support cut hL₀ k hCut
  change 0 < r at hr
  have hH : 1 ≤ H := shellStretch_one r L
  have hH₀ := zero_lt_one.trans_le hH
  have hKernel := stretched_kernel_bound hJ.le hL₀ hr hH₀ hRatio k rfl hs
  let W := H ^ m * (1 + r) ^ m
  have hW : 0 ≤ W := by unfold W; positivity
  have hWeight (j : Fin 3) : jointLabelWeight m (k j) ≤ W := by
    unfold jointLabelWeight W
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_add, mul_one, mul_comm H r]
    exact add_le_add hH (hs j).2
  have hv : 0 < ‖k 1‖ := (div_pos hr hH₀).trans_le (hs 1).1
  have hEnvelope : 1 ≤ (H ^ 3 * r ^ (5 / 4 : ℝ) * (1 + r)) * E :=
    stretched_envelope (k 1) hr hH hv (hs 1).2
  have hStretch : H ^ (2 * m + 5) ≤ B * L ^ ε * legLoss r := hPower hr hL
  have hRPow {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) : r ^ p ≤ 1 + r := by
    have hBase : 1 ≤ 1 + r := le_add_of_nonneg_right hr.le
    calc
      _ ≤ (1 + r) ^ p := Real.rpow_le_rpow hr.le (le_add_of_nonneg_left zero_le_one) hp
      _ ≤ (1 + r) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hBase hp'
      _ = 1 + r := Real.rpow_one _
  have hRadial : r ^ (3 / 4 : ℝ) * legLoss r ≤ 1 + r := by
    rw [legLoss, mul_max_of_nonneg _ _ (Real.rpow_nonneg hr.le _), mul_one, ← Real.rpow_add hr,
      show (3 / 4 : ℝ) + (-1 / 4) = 1 / 2 by norm_num]
    exact max_le (hRPow (by norm_num) (by norm_num)) (hRPow (by norm_num) (by norm_num))
  have hHPow : H ^ 2 * (H ^ m)^2 * H ^ 3 = H ^ (2 * m + 5) := by
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1
    omega
  have hOnePow : ((1 + r) ^ m)^2 * (1 + r) = (1 + r) ^ (2 * m + 1) := by
    rw [← pow_mul, ← pow_succ]
    congr 1
    omega
  have hRPowCombine : r ^ (-1 / 2 : ℝ) * r ^ (5 / 4 : ℝ) = r ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hr]
    norm_num
  have hKPrice : 0 ≤ (3 * J / L) * H ^ 2 * r ^ (-1 / 2 : ℝ) := by positivity
  calc
    _ ≤ ((3 * J / L) * H ^ 2 * r ^ (-1 / 2 : ℝ)) * W * W :=
      mul_le_mul (mul_le_mul hKernel (hWeight 1) (zero_le_one.trans (jointLabelWeight_one_le m _)) hKPrice)
        (hWeight 2) (zero_le_one.trans (jointLabelWeight_one_le m _)) (mul_nonneg hKPrice hW)
    _ ≤ ((3 * J / L) * H ^ 2 * r ^ (-1 / 2 : ℝ)) * W * W *
        ((H ^ 3 * r ^ (5 / 4 : ℝ) * (1 + r)) * E) :=
      le_mul_of_one_le_right (mul_nonneg (mul_nonneg hKPrice hW) hW) hEnvelope
    _ = (3 * J / L) * H ^ (2 * m + 5) * (1 + r) ^ (2 * m + 1) * r ^ (3 / 4 : ℝ) * E := by
      rw [← hHPow, ← hOnePow, ← hRPowCombine]
      unfold W
      ring
    _ ≤ (3 * J / L) * (B * L ^ ε * legLoss r) * (1 + r) ^ (2 * m + 1) * r ^ (3 / 4 : ℝ) * E := by
      gcongr
    _ = (3 * J * B) * (L ^ ε / L) * (1 + r) ^ (2 * m + 1) * (r ^ (3 / 4 : ℝ) * legLoss r) * E := by
      ring
    _ ≤ (3 * J * B) * (L ^ ε / L) * (1 + r) ^ (2 * m + 1) * (1 + r) * E := by
      gcongr
    _ = _ := by
      change _ = (3 * J * B) * (L ^ ε / L) * (1 + r) ^ (2 * m + 2) * E
      rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ]
      ring

/-- A contracted leg with polynomial moments controls both retained legs of the dilated shear
plane, with the square of the `L^ε/L` price. -/
theorem joint_dilated_plane (cut : ShearCut) {J ε : ℝ} (hJ : 0 < J)
    (hε : 0 < ε) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {K : Shell 3 → ℂ}, Measurable K →
      (∀ q, ‖K q‖ ≤ J * (∑ j, ‖q j‖) / Real.sqrt (∏ j, ‖q j‖)) →
      (∀ q, cut.weight q = 0 → K q = 0) → ∀ {L : ℝ}, 1 ≤ L → ∀ a : Component,
      ∀ {g : Amp}, Amplitude g → Amplitude (weightAmp (jointLabelWeight (2 * m + 2)) g) →
      let F := firstLeg a (rareReturn_dilatedShell L K) g
      MemLp F 2 volume ∧ MemLp (jointPlaneCost m F) 2 volume ∧
        (∫ p, ‖jointPlaneCost m F p‖ ^ 2) ≤
          (C * (L ^ ε / L) * normAmp (weightAmp (jointLabelWeight (2 * m + 2)) g)) ^ 2 := by
  obtain ⟨D, hD, hBound⟩ := joint_dilated_shell cut hJ hε m
  let I := ∫ k, probePlaneEnvelope k ^ 2
  let A := Real.sqrt I + 1
  have hI : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  have hA : 0 < A := by unfold A; positivity
  have hPrice : I ≤ A ^ 2 := by
    unfold A
    nlinarith only [Real.sq_sqrt hI, Real.sqrt_nonneg I]
  refine ⟨A * D, mul_pos hA hD, ?_⟩
  intro K hKm hRatio hZero L hL a g hg hgw F
  let W := jointLabelWeight m
  let V := jointLabelWeight (2 * m + 2)
  let T := rareReturn_dilatedShell L K
  let P (q : Shell 3) := T q * (W (q 1) : ℂ) * (W (q 2) : ℂ) / (V (q 0) : ℂ)
  let d := D * (L ^ ε / L)
  have hL₀ := zero_lt_one.trans_le hL
  have hd : 0 ≤ d := by unfold d; positivity
  have hW (k : Space3) : 0 ≤ W k := zero_le_one.trans (jointLabelWeight_one_le m k)
  have hV (k : Space3) : 0 < V k := zero_lt_one.trans_le (jointLabelWeight_one_le (2 * m + 2) k)
  have hTm : Measurable T := rareReturn_dilatedShell_measurable L hKm
  have hWeightMeas (n : ℕ) : Measurable (jointLabelWeight n) := by unfold jointLabelWeight; fun_prop
  have hPm : Measurable P :=
    ((hTm.mul (((hWeightMeas m).comp (measurable_pi_apply 1)).complex_ofReal)).mul
      (((hWeightMeas m).comp (measurable_pi_apply 2)).complex_ofReal)).div
      (((hWeightMeas (2 * m + 2)).comp (measurable_pi_apply 0)).complex_ofReal)
  have hP (q : Shell 3) : ‖P q‖ ≤ d * probePlaneEnvelope (q 1) := by
    simp only [P, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hW _), Real.norm_of_nonneg (hV _).le]
    apply (div_le_iff₀ (hV _)).mpr
    exact (hBound hRatio hZero hL q).trans_eq (by unfold d V; ring)
  have hEq : jointPlaneCost m F = firstLeg a P (weightAmp V g) := by
    funext p
    change jointPlaneCost m (firstLeg a T g) p = _
    rw [jointPlaneCost, firstLeg_apply, firstLeg_apply]
    let q : Shell 3 := ![-p.1 - p.2, p.1, p.2]
    change T q * g (-p.1 - p.2) a * (W p.1 : ℂ) * (W p.2 : ℂ) =
      (T q * (W p.1 : ℂ) * (W p.2 : ℂ) / (V (-p.1 - p.2) : ℂ)) *
        ((V (-p.1 - p.2) : ℂ) * g (-p.1 - p.2) a)
    have h0 : (V (-p.1 - p.2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hV _).ne'
    rw [← mul_assoc (_ / _) _ _, div_mul_cancel₀ _ h0]
    ring
  obtain ⟨hG, hNorm⟩ := firstLeg_mem_bound a hPm (probe_plane_envelope_mem.const_mul d) hP hgw
  rw [← hEq] at hG hNorm
  have hF : MemLp F 2 volume := by
    apply hG.norm.mono' (firstLeg_meas a hTm hg)
    apply ae_of_all
    intro p
    change ‖F p‖ ≤ ‖F p * (W p.1 : ℂ) * (W p.2 : ℂ)‖
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW _), mul_assoc]
    exact le_mul_of_one_le_right (norm_nonneg _)
      (one_le_mul_of_one_le_of_one_le (jointLabelWeight_one_le m _) (jointLabelWeight_one_le m _))
  refine ⟨hF, hG, hNorm.trans ?_⟩
  simp_rw [mul_pow, integral_const_mul]
  calc
    _ ≤ (d ^ 2 * I) * normAmp (weightAmp V g) ^ 2 :=
      mul_le_mul_of_nonneg_left (component_sq_le a hgw) (by positivity)
    _ ≤ (d ^ 2 * A ^ 2) * normAmp (weightAmp V g) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPrice (sq_nonneg d)) (sq_nonneg _)
    _ = _ := by unfold d V; ring

end QG.Scalar.Dynamics.Einstein
