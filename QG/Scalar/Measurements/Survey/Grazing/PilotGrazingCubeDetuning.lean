import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingCubeTruncate
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! Integration by parts away from the carrier of a compact endpoint aperture. -/

noncomputable section

open MeasureTheory Metric Set WithLp QG.ScalarModel
open scoped ContDiff FourierTransform InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory.NativePilotAdmission
open private cubeCarrier_smooth from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingCubeTruncate
open private pilotGrazingCubeSupport_norm from
  QG.Scalar.Measurements.Survey.Launches.PilotGrazingReciprocalCube
open private latticeEnvelope latticeEnvelope_summable from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFarSymbolSeries

set_option autoImplicit false
set_option maxHeartbeats 2200000

private def detuningVolume : ℝ := (volume : Measure Space3).real (closedBall 0 2)

private theorem detuningVolume_nonneg : 0 ≤ detuningVolume := ENNReal.toReal_nonneg

private theorem detuning_fourier_bound {g : Space3 → ℂ} (hg : ContDiff ℝ ∞ g)
    (hSupp : tsupport g ⊆ closedBall 0 2) (p : ℕ) {M : ℝ}
    (hM : ∀ x, ‖iteratedFDeriv ℝ p g x‖ ≤ M) {v : Space3} (hv : v ≠ 0) :
    (2 * Real.pi * ‖v‖)^p * ‖𝓕 g v‖ ≤ detuningVolume * M := by
  let u : Space3 := ‖v‖⁻¹ • v
  have hvPos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hu : ‖u‖ = 1 := by
    rw [show u = ‖v‖⁻¹ • v from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvPos.le),
      inv_mul_cancel₀ hvPos.ne']
  have hInner : innerSL ℝ v u = ‖v‖ := by
    change ⟪v, u⟫_ℝ = ‖v‖
    rw [show u = ‖v‖⁻¹ • v from rfl, real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two,
      ← mul_assoc, inv_mul_cancel₀ hvPos.ne', one_mul]
  have hCompact : HasCompactSupport g :=
    (isCompact_closedBall (0 : Space3) 2).of_isClosed_subset (isClosed_tsupport g) hSupp
  have hI (j : ℕ) : Integrable (iteratedFDeriv ℝ j g) :=
    (hg.continuous_iteratedFDeriv (by simp)).integrable_of_hasCompactSupport (hCompact.iteratedFDeriv j)
  have hIntegral : (∫ x, ‖iteratedFDeriv ℝ p g x‖) ≤ detuningVolume * M := by
    have hRestrict : (∫ x in closedBall (0 : Space3) 2, ‖iteratedFDeriv ℝ p g x‖) =
        ∫ x, ‖iteratedFDeriv ℝ p g x‖ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hOff : x ∉ tsupport (iteratedFDeriv ℝ p g) :=
        fun hm => hx (hSupp (tsupport_iteratedFDeriv_subset p hm))
      rw [image_eq_zero_of_notMem_tsupport hOff, norm_zero]
    rw [← hRestrict]
    refine (Real.le_norm_self _).trans ?_
    rw [mul_comm detuningVolume M]
    apply norm_setIntegral_le_of_norm_le_const (isCompact_closedBall (0 : Space3) 2).measure_lt_top
    intro x _
    rw [norm_norm]
    exact hM x
  have hFourier := congrFun
    (Real.fourier_iteratedFDeriv (N := (p : ℕ∞)) (hg.of_le (by simp))
      (fun j _ => hI j) (show (p : ℕ∞) ≤ p from le_rfl)) v
  have hEval :
      ‖(𝓕 (iteratedFDeriv ℝ p g) v) (fun _ => u)‖ ≤ detuningVolume * M := by
    calc
      _ ≤ ‖𝓕 (iteratedFDeriv ℝ p g) v‖ := by
        simpa only [hu, Finset.prod_const_one, mul_one] using
          (𝓕 (iteratedFDeriv ℝ p g) v).le_opNorm (fun _ => u)
      _ ≤ ∫ x, ‖iteratedFDeriv ℝ p g x‖ :=
        VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
      _ ≤ _ := hIntegral
  rw [hFourier, VectorFourier.fourierPowSMulRight_apply] at hEval
  simpa [norm_smul, norm_mul, hInner, Finset.prod_const,
    abs_of_pos Real.pi_pos, mul_pow, mul_assoc] using hEval

private theorem detuning_coefficient {f : Space3 → ℂ} (ξ : Space3) (n : Fin 3 → ℤ) :
    let q := grazingReciprocalSite (2 * Real.pi) n - ξ
    pilotGrazingCubeCoefficient f n =
      𝓕 (fun y => grazingCarrierPhase (-ξ) y * f y) ((2 * Real.pi)⁻¹ • q) := by
  intro q
  rw [pilotGrazingCubeCoefficient, Real.fourier_eq']
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [grazingCarrierPhase, smul_eq_mul, ← mul_assoc, ← Complex.exp_add,
    inner_neg_left, real_inner_smul_right]
  unfold q
  rw [inner_sub_right]
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  congr 2
  rw [real_inner_comm x (grazingReciprocalSite (2 * Real.pi) n), real_inner_comm x ξ]
  have hArg (a : ℝ) : -2 * Real.pi * (2 * Real.pi)⁻¹ * a = -a := by
    field_simp
  rw [hArg]
  push_cast
  ring

private def detuningWeight (n : Fin 3 → ℤ) : ℝ :=
  (1 + ‖grazingReciprocalSite (2 * Real.pi) n‖)⁻¹ ^ 4

private theorem detuningWeight_nonneg (n : Fin 3 → ℤ) : 0 ≤ detuningWeight n := by
  unfold detuningWeight
  positivity

private theorem detuning_site_norm (n : Fin 3 → ℤ) :
    ‖n‖ ≤ ‖grazingReciprocalSite (2 * Real.pi) n‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have h := PiLp.norm_apply_le (grazingReciprocalSite (2 * Real.pi) n) i
  change ‖(2 * Real.pi) * (n i : ℝ)‖ ≤ _ at h
  rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), Int.norm_cast_real] at h
  refine (le_mul_of_one_le_left (norm_nonneg _) ?_).trans h
  linarith [Real.pi_gt_three]

private theorem detuningWeight_summable : Summable detuningWeight := by
  refine Summable.of_nonneg_of_le detuningWeight_nonneg (fun n => ?_)
    (latticeEnvelope_summable (ι := Fin 3) (r := 4) (by decide))
  by_cases hn : n = 0
  · subst n
    rw [latticeEnvelope, ite_eq_left rfl]
    unfold detuningWeight
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (norm_nonneg _)))
  · have hnPos : 0 < ‖n‖ := norm_pos_iff.mpr hn
    rw [latticeEnvelope, ite_eq_right hn]
    unfold detuningWeight
    exact pow_le_pow_left₀ (by positivity)
      (inv_anti₀ hnPos ((detuning_site_norm n).trans (le_add_of_nonneg_left zero_le_one))) _

private theorem detuning_point_bound (m : ℕ) (k ξ : Space3) {a M W : ℝ}
    (ha : 0 ≤ a) (hW : 1 ≤ W) (hSep : W ≤ ‖k - ξ‖)
    (hBound : ‖k - ξ‖^(m+8) * a ≤ detuningVolume * M) :
    (1 + ‖k‖)^4 * a ≤
      ((2:ℝ)^8 * detuningVolume * (1 + ‖ξ‖)^8 * M / W^m) * (1 + ‖k‖)⁻¹ ^ 4 := by
  let b := 1 + ‖k‖
  let r := ‖k - ξ‖
  have hb : 0 < b := by dsimp [b]; positivity
  have hWpos : 0 < W := zero_lt_one.trans_le hW
  have hr : 1 ≤ r := hW.trans hSep
  have hbR : b ≤ 2 * (1 + ‖ξ‖) * r := by
    have hk := norm_add_le (k - ξ) ξ
    rw [sub_add_cancel] at hk
    calc
      b ≤ (1 + ‖ξ‖) + r := by dsimp [b, r]; linarith
      _ ≤ (1 + ‖ξ‖) * r + (1 + ‖ξ‖) * r := by
        exact add_le_add
          (le_mul_of_one_le_right (by positivity) hr)
          (le_mul_of_one_le_left (zero_le_one.trans hr) (le_add_of_nonneg_right (norm_nonneg ξ)))
      _ = _ := by ring
  change b^4 * a ≤ _ * b⁻¹ ^ 4
  rw [inv_pow, ← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos hb 4)).mpr
  apply (le_div_iff₀ (pow_pos hWpos m)).mpr
  calc
    b^4 * a * b^4 * W^m = b^8 * a * W^m := by ring
    _ ≤ (2 * (1 + ‖ξ‖) * r)^8 * a * r^m := by
      gcongr
    _ = (2:ℝ)^8 * (1 + ‖ξ‖)^8 * (r^(m+8) * a) := by
      rw [pow_add, mul_pow, mul_pow]
      ring
    _ ≤ (2:ℝ)^8 * (1 + ‖ξ‖)^8 * (detuningVolume * M) :=
      mul_le_mul_of_nonneg_left hBound (by positivity)
    _ = _ := by ring

/-- Off-carrier reciprocal coefficients are controlled by the highest
derivative of the demodulated aperture and a summable lattice weight. -/
theorem pilotGrazingCubeDetuning (m : ℕ) :
    ∃ A ≥ (1:ℝ), ∀ {f : Space3 → ℂ}, ContDiff ℝ ∞ f →
    (∀ x ∈ tsupport f, ∀ i : Fin 3, |x i| ≤ 1/3) →
    ∀ (ξ : Space3) {M : ℝ}, 0 ≤ M →
    (∀ x, ‖iteratedFDeriv ℝ (m+8) (fun y => grazingCarrierPhase (-ξ) y * f y) x‖ ≤ M) →
    let k := fun n => grazingReciprocalSite (2*Real.pi) n
    let w := fun n => (1+‖k n‖)^4 * ‖pilotGrazingCubeCoefficient f n‖
    Summable w ∧ ∀ (S : Finset (Fin 3 → ℤ)) {W : ℝ}, 1 ≤ W →
      (∀ n, n ∉ S → W ≤ ‖k n - ξ‖) →
      (∑' n : {n // n ∉ S}, w n.val) ≤ A * (1+‖ξ‖)^8 * M / W^m := by
  classical
  let C := (2:ℝ)^8 * detuningVolume
  let B := ∑' n, detuningWeight n
  have hC : 0 ≤ C := mul_nonneg (by norm_num) detuningVolume_nonneg
  have hB : 0 ≤ B := tsum_nonneg detuningWeight_nonneg
  refine ⟨1 + C * B, le_add_of_nonneg_right (mul_nonneg hC hB), ?_⟩
  intro f hf hs ξ M hM hDeriv k w
  let g : Space3 → ℂ := fun y => grazingCarrierPhase (-ξ) y * f y
  have hg : ContDiff ℝ ∞ g := (cubeCarrier_smooth (-ξ)).mul hf
  have hgSupp : tsupport g ⊆ closedBall 0 2 := by
    intro x hx
    have hfSupp : x ∈ tsupport f := tsupport_mul_subset_right hx
    apply mem_closedBall_zero_iff.mpr (pilotGrazingCubeSupport_norm _)
    exact fun i => (hs x hfSupp i).trans (by norm_num)
  have hCoeff (n : Fin 3 → ℤ) (hSep : 0 < ‖k n - ξ‖) :
      ‖k n - ξ‖^(m+8) * ‖pilotGrazingCubeCoefficient f n‖ ≤ detuningVolume * M := by
    let q := k n - ξ
    let v : Space3 := (2 * Real.pi)⁻¹ • q
    have hπ : 0 < 2 * Real.pi := by positivity
    have hv : 2 * Real.pi * ‖v‖ = ‖q‖ := by
      rw [show v = (2 * Real.pi)⁻¹ • q from rfl, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hπ.le), ← mul_assoc, mul_inv_cancel₀ hπ.ne', one_mul]
    have hvNe : v ≠ 0 := by
      intro hz
      rw [hz, norm_zero, mul_zero] at hv
      exact hSep.ne' hv.symm
    rw [detuning_coefficient (f := f) ξ n]
    change ‖q‖^(m+8) * ‖𝓕 g v‖ ≤ _
    rw [← hv]
    exact detuning_fourier_bound hg hgSupp (m + 8) hDeriv hvNe
  have hWeight (n : Fin 3 → ℤ) {W : ℝ} (hW : 1 ≤ W) (hSep : W ≤ ‖k n - ξ‖) :
      w n ≤ (C * (1 + ‖ξ‖)^8 * M / W^m) * detuningWeight n :=
    detuning_point_bound m (k n) ξ (norm_nonneg _) hW hSep
      (hCoeff n ((zero_lt_one.trans_le hW).trans_le hSep))
  have hwNonneg (n : Fin 3 → ℤ) : 0 ≤ w n := by dsimp [w]; positivity
  have hwSum : Summable w := by
    have hFinite : (closedBall (0 : Fin 3 → ℤ) (1 + ‖ξ‖)).Finite :=
      (isCompact_closedBall _ _).finite_of_discrete
    let T := hFinite.toFinset
    let p (n : Fin 3 → ℤ) := if n ∈ T then w n else 0
    let K := C * (1 + ‖ξ‖)^8 * M
    have hKS : Summable (fun n => K * detuningWeight n) := detuningWeight_summable.mul_left K
    have hpS : Summable p := summable_of_ne_finset_zero (s := T) (fun n hn => ite_eq_right hn)
    refine Summable.of_nonneg_of_le hwNonneg (fun n => ?_) (hpS.add hKS)
    change w n ≤ p n + K * detuningWeight n
    by_cases hn : n ∈ T
    · rw [show p n = w n from ite_eq_left hn]
      exact le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg (mul_nonneg hC (by positivity)) hM) (detuningWeight_nonneg n))
    · rw [show p n = 0 from ite_eq_right hn, zero_add]
      have hn' : ¬‖n‖ ≤ 1 + ‖ξ‖ := by
        intro h
        exact hn (hFinite.mem_toFinset.mpr (mem_closedBall_zero_iff.mpr h))
      have hTri := norm_add_le (k n - ξ) ξ
      rw [sub_add_cancel] at hTri
      have hSep : 1 ≤ ‖k n - ξ‖ := by
        linarith [lt_of_not_ge hn', detuning_site_norm n]
      simpa only [one_pow, div_one, K] using hWeight n le_rfl hSep
  refine ⟨hwSum, fun S W hW hSep => ?_⟩
  let K := C * (1 + ‖ξ‖)^8 * M / W^m
  have hK : 0 ≤ K := div_nonneg (mul_nonneg (mul_nonneg hC (by positivity)) hM)
    (pow_nonneg (zero_le_one.trans hW) _)
  have hS : Summable (fun n : {n // n ∉ S} => detuningWeight n.val) :=
    detuningWeight_summable.subtype _
  calc
    _ ≤ ∑' n : {n // n ∉ S}, K * detuningWeight n.val :=
      (hwSum.subtype _).tsum_le_tsum (fun n => hWeight n.val hW (hSep n.val n.property))
        (hS.mul_left K)
    _ = K * ∑' n : {n // n ∉ S}, detuningWeight n.val := tsum_mul_left
    _ ≤ K * B := mul_le_mul_of_nonneg_left
      (detuningWeight_summable.tsum_subtype_le _ _ detuningWeight_nonneg) hK
    _ = (C * B) * (1 + ‖ξ‖)^8 * M / W^m := by dsimp [K]; ring
    _ ≤ _ := by
      gcongr
      exact le_add_of_nonneg_left zero_le_one

end QG.Scalar.Measurements.Stations
