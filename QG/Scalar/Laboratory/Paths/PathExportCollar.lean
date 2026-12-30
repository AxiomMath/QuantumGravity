import QG.Scalar.Laboratory.Paths.PathChannels
import QG.Scalar.Laboratory.NewtonTensorTaylor
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalTaperDerivatives

/-! Uniform Fourier moments of the actual local extraction multipliers. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff FourierTransform

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Recognition
open private tensor_iteratedDeriv_affine timeAxis from QG.Scalar.Laboratory.NewtonTensorTaylor
open private integral_norm_le_interval from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalTaperDerivatives
open private iteratedDeriv_integrable from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialPacketTail

variable {c : Constants} {l : Layout} {r : ℝ}

/-- The refusal has a constant part, which acts on the entire field. -/
def pathExportCollar (R : Reset l r c) (j : Option (Fin 2)) (a y : ℝ) : ℂ :=
  match j with
  | none => ↑(Real.cos (a * R.α y) * Real.cos (a * R.α (y - 1)) - 1)
  | some k => ↑(Real.sin (a * R.α (y - k.val)))

private theorem pathExportCollar_smooth (R : Reset l r c) (j : Option (Fin 2)) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => pathExportCollar R j p.1 p.2) := by
  have hα : ContDiff ℝ ∞ R.α := contDiff_infty.mpr R.collar.1
  have harg (q : ℝ) : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1 * R.α (p.2 - q)) :=
    contDiff_fst.mul (hα.comp (contDiff_snd.sub contDiff_const))
  cases j with
  | none =>
    have hzero : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1 * R.α p.2) := by
      simpa only [sub_zero] using harg 0
    exact Complex.ofRealCLM.contDiff.comp
      ((hzero.cos.mul (harg 1).cos).sub (contDiff_const (c := (1 : ℝ))))
  | some j => exact Complex.ofRealCLM.contDiff.comp (harg j.val).sin

private theorem pathExportCollar_support (R : Reset l r c) (j : Option (Fin 2)) (a : ℝ) :
    tsupport (pathExportCollar R j a) ⊆ Icc (-1 : ℝ) 2 := by
  apply closure_minimal _ isClosed_Icc
  apply Function.support_subset_iff'.2
  intro y hy
  have h (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) : R.α (y - q) = 0 := by
    apply (R.collar.2 _).2.2
    rcases lt_or_ge y (-1) with hy' | hy'
    · rw [abs_of_neg (by linarith [hq.1])]
      linarith [hq.1]
    · have hy'' : 2 < y := lt_of_not_ge fun h => hy ⟨hy', h⟩
      rw [abs_of_pos (by linarith [hq.2])]
      linarith [hq.2]
  cases j with
  | none =>
    have h0 : R.α y = 0 := by simpa only [sub_zero] using h 0 (by simp)
    simp [pathExportCollar, h0, h 1 (by simp)]
  | some j =>
    have hj : (j.val : ℝ) ∈ Icc (0 : ℝ) 1 := by
      fin_cases j <;> norm_num
    simp [pathExportCollar, h j.val hj]

private theorem pathExportCollar_section (R : Reset l r c) (j : Option (Fin 2)) (a : ℝ) :
    ContDiff ℝ ∞ (pathExportCollar R j a) ∧ HasCompactSupport (pathExportCollar R j a) := by
  have h : ContDiff ℝ ∞ (fun y : ℝ => (a, y)) := contDiff_const.prodMk contDiff_id
  refine ⟨?_, isCompact_Icc.of_isClosed_subset isClosed_closure (pathExportCollar_support R j a)⟩
  simpa only [Function.comp_def] using (pathExportCollar_smooth R j).comp h

set_option maxHeartbeats 700000 in
private theorem pathExportCollar_derivative_budget (R : Reset l r c) (j : Option (Fin 2))
    (m : ℕ) : ∃ K ≥ (0 : ℝ), ∀ a ∈ Icc (0 : ℝ) 1,
      (∫ y, ‖iteratedDeriv m (pathExportCollar R j a) y‖) ≤ K := by
  let G := fun p : ℝ × ℝ => pathExportCollar R j p.1 p.2
  have hG : ContDiff ℝ ∞ G := pathExportCollar_smooth R j
  let D (p : ℝ × ℝ) := iteratedFDeriv ℝ m G p (fun _ => (0, 1))
  have hD : Continuous D := by
    let E := ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => ℝ × ℝ) ℂ (fun _ => (0,1))
    exact E.continuous.comp (hG.continuous_iteratedFDeriv (m := m) (by simp))
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 2)).bddAbove_image hD.norm.continuousOn
  refine ⟨3 * max 0 K, by positivity, fun a ha => ?_⟩
  let f := pathExportCollar R j a
  have hf : ContDiff ℝ ∞ f := (pathExportCollar_section R j a).1
  have hsub (n : ℕ) : tsupport (iteratedDeriv n f) ⊆ tsupport f := by
    induction n with
    | zero => simp
    | succ n ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih
  have hs : tsupport (iteratedDeriv m f) ⊆ Icc (-1 : ℝ) 2 :=
    (hsub m).trans (pathExportCollar_support R j a)
  have hpoint (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 2) : ‖iteratedDeriv m f y‖ ≤ max 0 K := by
    have hd : iteratedDeriv m f y = D (a,y) := by
      simpa [f, D, G, timeAxis] using tensor_iteratedDeriv_affine (f := G)
        (a,0) timeAxis y m (hG.of_le (by simp)).contDiffAt
    rw [hd]
    exact (hK ⟨(a,y), ⟨ha,hy⟩, rfl⟩).trans (le_max_right _ _)
  have h := (integral_norm_le_interval (l := -1) (r := 2) (by norm_num)
    ((hf.continuous_iteratedDeriv m (by simp)).norm)
    (fun y hy => by rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hs h)), norm_zero])
    (fun y hy => by simpa only [norm_norm] using hpoint y hy)).2
  simpa only [norm_norm, show (2 : ℝ) - (-1) = 3 by norm_num] using h

private theorem collarFourier_power_le {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (m : ℕ) (t : ℝ) :
    |t| ^ m * ‖𝓕 f t‖ ≤ ∫ y, ‖iteratedDeriv m f y‖ := by
  have hd := congrFun (Real.fourier_iteratedDeriv (N := ⊤) (n := m) hf
    (fun j _ => iteratedDeriv_integrable hf hs j) le_top) t
  have hn := congrArg norm hd
  have ht : ‖(2 : ℂ) * (Real.pi : ℂ) * Complex.I * (t : ℂ)‖ = 2 * Real.pi * |t| := by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [norm_smul, norm_pow, ht] at hn
  have hpi : 1 ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
  calc
    _ ≤ (2 * Real.pi * |t|) ^ m * ‖𝓕 f t‖ :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (le_mul_of_one_le_left (abs_nonneg _) hpi) _)
        (norm_nonneg _)
    _ = ‖𝓕 (iteratedDeriv m f) t‖ := hn.symm
    _ ≤ _ := VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
      (innerₗ ℝ) (iteratedDeriv m f) t

set_option maxHeartbeats 800000 in
/-- Each fixed absolute Fourier moment of the smooth part has one bound
on the entire interval of export angles. The frequency measure is Lebesgue. -/
theorem pathExportCollar_fourier_moment (R : Reset l r c) (j : Option (Fin 2)) (m : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ a ∈ Icc (0 : ℝ) 1,
      let g := fun t : ℝ => |t| ^ m * ‖𝓕 (pathExportCollar R j a) t‖
      Integrable g ∧ (∫ t, g t) ≤ K := by
  obtain ⟨C, hC, hC'⟩ := pathExportCollar_derivative_budget R j m
  obtain ⟨D, hD, hD'⟩ := pathExportCollar_derivative_budget R j (m + 2)
  refine ⟨(C + D) * (∫ t : ℝ, (1 + t ^ 2)⁻¹), ?_, fun a ha => ?_⟩
  · exact mul_nonneg (add_nonneg hC hD) (integral_nonneg fun _ => by positivity)
  let f := pathExportCollar R j a
  obtain ⟨hf, hs⟩ : ContDiff ℝ ∞ f ∧ HasCompactSupport f := pathExportCollar_section R j a
  let g := fun t : ℝ => |t| ^ m * ‖𝓕 f t‖
  have hpoint (t : ℝ) : g t ≤ (C + D) * (1 + t ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + t ^ 2)]
    calc
      _ = |t| ^ m * ‖𝓕 f t‖ + |t| ^ (m + 2) * ‖𝓕 f t‖ := by
        dsimp only [g]
        rw [pow_add, sq_abs]
        ring
      _ ≤ C + D := add_le_add ((collarFourier_power_le hf hs m t).trans (hC' a ha))
        ((collarFourier_power_le hf hs (m + 2) t).trans (hD' a ha))
  have hF : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂
    (hf.continuous.integrable_of_hasCompactSupport hs)
  have hg : Continuous g := (continuous_abs.pow m).mul hF.norm
  have hmajor := integrable_inv_one_add_sq.const_mul (C + D)
  have hInt : Integrable g := hmajor.mono' hg.aestronglyMeasurable
    (.of_forall fun t => by
      have hnonneg : 0 ≤ g t := by dsimp only [g]; positivity
      rw [Real.norm_of_nonneg hnonneg]
      exact hpoint t)
  refine ⟨hInt, (integral_mono hInt hmajor hpoint).trans_eq ?_⟩
  rw [integral_const_mul]

end QG.Scalar.Laboratory
