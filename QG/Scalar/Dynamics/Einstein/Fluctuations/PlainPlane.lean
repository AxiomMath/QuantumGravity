import QG.Scalar.Dynamics.Einstein.MarkedWords.ProbePlane
import QG.Scalar.Dynamics.Einstein.MarkedWords.ShellBound
import QG.Scalar.Dynamics.Einstein.MarkedWords.ShellStretch
import QG.Scalar.Laboratory.Communication.Controllers.JointRatio

/-! Polynomial control of the two retained momenta on the supported shear plane. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Removal
open QG.Scalar.Measurements.Laboratory (jointLabelWeight)
open private cutoff_scale from QG.Scalar.Fields.Returns.Closing.RareReturnAnnularScale
open private shellStretch_one stretched_shell_support first_leg_kernel_ratio stretched_envelope
  from QG.Scalar.Dynamics.Einstein.MarkedWords.ShellBound
open private probe_plane_envelope_mem from QG.Scalar.Dynamics.Einstein.MarkedWords.ProbePlane
open private firstLeg_mem_bound from QG.Boson.PlaneSquare
open private firstLeg_apply from QG.Boson.Removal.Spin

set_option autoImplicit false

private theorem plain_shell_envelope (cut : ShearCut) {J : ℝ} (hJ : 0 < J) (m : ℕ) :
    ∃ D > (0 : ℝ), ∀ {K : Shell 3 → ℂ},
      (∀ q, ‖K q‖ ≤ J * (∑ j, ‖q j‖) / Real.sqrt (∏ j, ‖q j‖)) →
      (∀ q, cut.weight q = 0 → K q = 0) → ∀ q,
        ‖K q‖ * jointLabelWeight m (q 1) * jointLabelWeight m (q 2) ≤
          D * probePlaneEnvelope (q 1) := by
  obtain ⟨B, hB, hPower⟩ := shellStretch_power 5 (by norm_num : (0 : ℝ) < 1)
  let R := 2 / (2 : ℝ) ^ cut.first
  let U := max 1 R
  let W := (1 + R) ^ m
  let D := 3 * J * B * U * (1 + R) * W ^ 2
  have hR : 0 < R := by unfold R; positivity
  have hU : 1 ≤ U := le_max_left _ _
  have hW : 0 ≤ W := by unfold W; positivity
  have hD : 0 < D := by unfold D W; positivity [zero_lt_one.trans_le hU]
  refine ⟨D, hD, ?_⟩
  intro K hRatio hSupport q
  by_cases hZero : K q = 0
  · simp only [hZero, norm_zero, zero_mul]
    exact mul_nonneg hD.le (by unfold probePlaneEnvelope; positivity)
  have hCut : cut.weight q ≠ 0 := fun h => hZero (hSupport q h)
  let r := ‖q 0‖
  let H := shellStretch r 1
  have hH : 1 ≤ H := shellStretch_one r 1
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hCut' : cut.weight (fun j => (1 : ℝ)⁻¹ • q j) ≠ 0 := by simpa using hCut
  obtain ⟨hr, hs⟩ := stretched_shell_support cut (by norm_num : (0 : ℝ) < 1) q hCut'
  change 0 < r at hr
  obtain ⟨s, hsFirst, hsBound, _⟩ := cutoff_scale cut q hCut
  have hRadius (j : Fin 3) : ‖q j‖ ≤ R := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ)^cut.first)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hsFirst (norm_nonneg _)).trans (hsBound j)
  have hw (j : Fin 3) : jointLabelWeight m (q j) ≤ W :=
    pow_le_pow_left₀ (by positivity) (add_le_add (le_refl (1 : ℝ)) (hRadius j)) m
  have hn (j : Fin 3) : 0 ≤ jointLabelWeight m (q j) := by
    unfold jointLabelWeight
    positivity
  have hKernel : ‖K q‖ ≤ 3 * J * H ^ 2 * r ^ (-1/2 : ℝ) := by
    rw [show (-1/2 : ℝ) = -(1/2) by ring, Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow,
      ← div_eq_mul_inv]
    exact (hRatio q).trans (first_leg_kernel_ratio hJ.le hr hH₀ q rfl hs)
  have hv : 0 < ‖q 1‖ := (div_pos hr hH₀).trans_le (hs 1).1
  let E := probePlaneEnvelope (q 1)
  have hE : 0 ≤ E := by unfold E probePlaneEnvelope; positivity
  have hEnvelope : 1 ≤ (H ^ 3 * r ^ (5/4 : ℝ) * (1 + r)) * E :=
    stretched_envelope (q 1) hr hH hv (hs 1).2
  have hStretch : H ^ 5 ≤ B * legLoss r := by
    simpa only [H, Real.one_rpow, mul_one] using hPower hr (le_refl (1 : ℝ))
  have hRPow {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) : r ^ p ≤ U := calc
    _ ≤ U ^ p := Real.rpow_le_rpow hr.le ((hRadius 0).trans (le_max_right _ _)) hp
    _ ≤ U ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hU hp'
    _ = U := Real.rpow_one U
  have hRadial : r ^ (3/4 : ℝ) * legLoss r ≤ U := by
    rw [legLoss, mul_max_of_nonneg _ _ (Real.rpow_nonneg hr.le _), mul_one, ← Real.rpow_add hr,
      show (3/4 : ℝ) + (-1/4) = 1/2 by norm_num]
    exact max_le (hRPow (by norm_num) (by norm_num)) (hRPow (by norm_num) (by norm_num))
  have hKPrice : 0 ≤ 3 * J * H ^ 2 * r ^ (-1/2 : ℝ) := by positivity
  have hCombine : H ^ 2 * H ^ 3 = H ^ 5 := by rw [← pow_add]
  have hRCombine : r ^ (-1/2 : ℝ) * r ^ (5/4 : ℝ) = r ^ (3/4 : ℝ) := by
    rw [← Real.rpow_add hr]
    norm_num
  have hRBound : 1 + r ≤ 1 + R := add_le_add (le_refl (1 : ℝ)) (hRadius 0)
  calc
    _ ≤ (3 * J * H ^ 2 * r ^ (-1/2 : ℝ)) * W * W :=
      mul_le_mul (mul_le_mul hKernel (hw 1) (hn 1) hKPrice) (hw 2) (hn 2)
        (mul_nonneg hKPrice hW)
    _ ≤ (3 * J * H ^ 2 * r ^ (-1/2 : ℝ)) * W * W *
        ((H ^ 3 * r ^ (5/4 : ℝ) * (1 + r)) * E) :=
      le_mul_of_one_le_right (by positivity) hEnvelope
    _ = (3 * J * W ^ 2) * H ^ 5 * r ^ (3/4 : ℝ) * (1 + r) * E := by
      rw [← hCombine, ← hRCombine]
      ring
    _ ≤ (3 * J * W ^ 2) * (B * legLoss r) * r ^ (3/4 : ℝ) * (1 + r) * E := by
      gcongr
    _ = (3 * J * B * W ^ 2) * (r ^ (3/4 : ℝ) * legLoss r) * (1 + r) * E := by ring
    _ ≤ (3 * J * B * W ^ 2) * U * (1 + R) * E := by gcongr
    _ = D * E := by unfold D; ring

/-- Two polynomial weights on the retained plane have a uniform squared
Lebesgue bound in the ordinary incident amplitude norm. -/
theorem plain_plane_price (cut : ShearCut) {J : ℝ} (hJ : 0 < J) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {K : Shell 3 → ℂ}, Measurable K →
      (∀ q, ‖K q‖ ≤ J * (∑ j, ‖q j‖) / Real.sqrt (∏ j, ‖q j‖)) →
      (∀ q, cut.weight q = 0 → K q = 0) → ∀ a : Component, ∀ {f : Amp}, Amplitude f →
      let F := firstLeg a K f
      let G := fun p : MomentumPair => F p * (jointLabelWeight m p.1 : ℂ) *
        (jointLabelWeight m p.2 : ℂ)
      MemLp F 2 volume ∧ MemLp G 2 volume ∧ (∫ p, ‖G p‖ ^ 2) ≤ (C * normAmp f) ^ 2 := by
  obtain ⟨D, hD, hBound⟩ := plain_shell_envelope cut hJ m
  let I := ∫ k, probePlaneEnvelope k ^ 2
  let C := D * (Real.sqrt I + 1)
  have hI : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  have hC : 0 < C := by unfold C; positivity
  have hPrice : D ^ 2 * I ≤ C ^ 2 := by
    rw [show C ^ 2 = D ^ 2 * (Real.sqrt I + 1) ^ 2 by unfold C; ring]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg D)
    nlinarith only [Real.sq_sqrt hI, Real.sqrt_nonneg I]
  refine ⟨C, hC, ?_⟩
  intro K hKm hRatio hSupport a f hf F G
  let W := jointLabelWeight m
  have hW (k : Space3) : 1 ≤ W k :=
    one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg k))
  let P (q : Shell 3) := K q * (W (q 1) : ℂ) * (W (q 2) : ℂ)
  have hWm : Measurable W := by unfold W jointLabelWeight; fun_prop
  have hPm : Measurable P :=
    (hKm.mul ((hWm.comp (measurable_pi_apply 1)).complex_ofReal)).mul
      ((hWm.comp (measurable_pi_apply 2)).complex_ofReal)
  have hP (q : Shell 3) : ‖P q‖ ≤ D * probePlaneEnvelope (q 1) := by
    simpa only [P, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans (hW _))] using hBound hRatio hSupport q
  have hEq : G = firstLeg a P f := by
    funext p
    change firstLeg a K f p * (W p.1 : ℂ) * (W p.2 : ℂ) = _
    rw [firstLeg_apply, firstLeg_apply]
    let q : Shell 3 := ![-p.1 - p.2, p.1, p.2]
    change K q * f (-p.1 - p.2) a * (W p.1 : ℂ) * (W p.2 : ℂ) =
      (K q * (W p.1 : ℂ) * (W p.2 : ℂ)) * f (-p.1 - p.2) a
    ring
  obtain ⟨hG, hNorm⟩ := firstLeg_mem_bound a hPm (probe_plane_envelope_mem.const_mul D) hP hf
  rw [← hEq] at hG hNorm
  have hF : MemLp F 2 volume := by
    apply hG.norm.mono' (firstLeg_meas a hKm hf)
    apply ae_of_all
    intro p
    change ‖F p‖ ≤ ‖F p * (W p.1 : ℂ) * (W p.2 : ℂ)‖
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (hW _)), mul_assoc]
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_mul_of_one_le_of_one_le (hW _) (hW _))
  refine ⟨hF, hG, hNorm.trans ?_⟩
  simp_rw [mul_pow, integral_const_mul]
  calc
    _ ≤ (D ^ 2 * I) * normAmp f ^ 2 :=
      mul_le_mul_of_nonneg_left (component_sq_le a hf) (by positivity)
    _ ≤ C ^ 2 * normAmp f ^ 2 := mul_le_mul_of_nonneg_right hPrice (sq_nonneg _)

end QG.Scalar.Dynamics.Einstein
