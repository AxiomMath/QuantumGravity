import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickPositionDerivative
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickExteriorKernel

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped ContDiff InnerProductSpace
open QG.Scalar.Evaporation.TerminalContractedShell QG.Scalar.Evaporation.TerminalOuterSymbolBudget

namespace QG.Scalar.Laboratory

set_option maxHeartbeats 900000

open private wickPairing_apply from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickPlaneFourier

private theorem wickPositionPolynomial_joint_contDiff (j : ℕ) :
    ContDiff ℝ ∞ (fun x : (Fin j → Plane) × Plane => whiteWickPositionPolynomial x.1 x.2) := by
  unfold whiteWickPositionPolynomial
  apply contDiff_prod
  intro i _
  simp only [wickPairing_apply]
  refine Complex.ofRealCLM.contDiff.comp ?_
  have hi : ContDiff ℝ ∞ (fun x : (Fin j → Plane) × Plane => x.1 i) :=
    (contDiff_apply ℝ Plane i).comp contDiff_fst
  exact (contDiff_fst.comp contDiff_snd).inner ℝ (contDiff_fst.comp hi) |>.add
    ((contDiff_snd.comp contDiff_snd).inner ℝ (contDiff_snd.comp hi))

private theorem wickPositionPolynomial_contDiff {j : ℕ} (v : Fin j → Plane) :
    ContDiff ℝ ∞ (whiteWickPositionPolynomial v) := by
  simpa only [Function.comp_def] using
    (wickPositionPolynomial_joint_contDiff j).comp (contDiff_prodMk_right (𝕜 := ℝ) (F := Plane) v)

private theorem wickPositionPolynomial_uniform (j : ℕ) :
    ∃ A : ℕ → ℝ, (∀ l, 0 ≤ A l) ∧
      ∀ l (v : Fin j → Plane), (∀ i, ‖v i‖ ≤ 1) → ∀ q : Plane, ‖q‖ ≤ 2 →
        ‖iteratedFDeriv ℝ l (whiteWickPositionPolynomial v) q‖ ≤ A l := by
  let E := (Fin j → Plane) × Plane
  let F := fun x : E => whiteWickPositionPolynomial x.1 x.2
  have hF : ContDiff ℝ ∞ F := wickPositionPolynomial_joint_contDiff j
  have hBd (l : ℕ) : ∃ A ≥ 0, ∀ x ∈ Metric.closedBall (0 : E) 2,
      ‖iteratedFDeriv ℝ l F x‖ ≤ A := by
    obtain ⟨a, ha⟩ := (isCompact_closedBall (0 : E) 2).exists_bound_of_continuousOn
      (hF.continuous_iteratedFDeriv (by simp : (l : ℕ∞ω) ≤ ∞)).continuousOn
    exact ⟨max 0 a, le_max_left _ _, fun x hx => (ha x hx).trans (le_max_right _ _)⟩
  choose A hA hAB using hBd
  refine ⟨A, hA, fun l v hv q hq => ?_⟩
  let L : Plane →L[ℝ] E := (0 : Plane →L[ℝ] (Fin j → Plane)).prod (ContinuousLinearMap.id ℝ Plane)
  let b : E := (v,0)
  have hL : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro p
    change ‖((0 : Fin j → Plane),p)‖ ≤ 1 * ‖p‖
    simp [Prod.norm_def]
  have he (p : Plane) : b + L p = (v,p) := by
    change (v + 0, 0 + p) = _
    simp
  have hV : ‖v‖ ≤ 1 := pi_norm_le_iff_of_nonneg zero_le_one |>.mpr hv
  have hx : b + L q ∈ Metric.closedBall (0 : E) 2 := by
    rw [he, mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (hV.trans (by norm_num)) hq
  have hAff := wick_fderiv_affine_le L b q l (f := F) hF.contDiffAt
  simp_rw [he] at hAff
  rw [he] at hx
  exact hAff.trans ((mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) hL)).trans (hAB l (v,q) hx))

/-- Cartesian position derivatives multiply the original shear by momentum
polynomials. Their mixed momentum jets retain the same per-derivative price
on the fixed physical support ball. -/
theorem whiteWickPositionPolynomial_integral_le (j : ℕ) {A : ℕ → ℝ} (hA : ∀ n, 0 ≤ A n) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ (M : Plane → ℂ), ContDiff ℝ ∞ M → tsupport M ⊆ Metric.closedBall 0 2 →
        ∀ {P V : ℝ}, 1 ≤ P → 0 ≤ V →
          (∀ n q, ‖iteratedFDeriv ℝ n M q‖ ≤ A n * V * P^n) →
          ∀ v : Fin j → Plane, (∀ i, ‖v i‖ ≤ 1) →
            let Mv := fun q => whiteWickPositionPolynomial v q * M q
            ContDiff ℝ ∞ Mv ∧ Integrable Mv whiteWickPlaneVolume ∧
              ∀ n, Integrable (iteratedFDeriv ℝ n Mv) whiteWickPlaneVolume ∧
                (∫ q : Plane, ‖iteratedFDeriv ℝ n Mv q‖ ∂whiteWickPlaneVolume) ≤ C n * V * P^n := by
  obtain ⟨B, hB, hPoly⟩ := wickPositionPolynomial_uniform j
  let S := Metric.closedBall (0 : Plane) 2
  let W := whiteWickPlaneVolume.real S
  let C := fun n => W * leibnizConstant B A n
  have hS : IsCompact S := isCompact_closedBall _ _
  have hSm : MeasurableSet S := hS.isClosed.measurableSet
  have hW : 0 ≤ W := ENNReal.toReal_nonneg
  have hC (l : ℕ) : 0 ≤ C l := mul_nonneg hW (leibnizConstant_nonneg hB hA l)
  refine ⟨C, hC, fun M hM hSupp P V hP hV hJets v hv => ?_⟩
  let Mv := fun q => whiteWickPositionPolynomial v q * M q
  have hMv : ContDiff ℝ ∞ Mv := (wickPositionPolynomial_contDiff v).mul hM
  have hS' : tsupport Mv ⊆ S := fun _ hq => hSupp (tsupport_mul_subset_right hq)
  have hMc : HasCompactSupport Mv := hS.of_isClosed_subset (isClosed_tsupport _) hS'
  refine ⟨hMv, hMv.continuous.integrable_of_hasCompactSupport hMc, ?_⟩
  intro n
  have hNd : Continuous (iteratedFDeriv ℝ n Mv) :=
    hMv.continuous_iteratedFDeriv (by simp : (n : ℕ∞ω) ≤ ∞)
  have hI : Integrable (iteratedFDeriv ℝ n Mv) whiteWickPlaneVolume :=
    hNd.integrable_of_hasCompactSupport (hMc.iteratedFDeriv n)
  refine ⟨hI, ?_⟩
  let D := leibnizConstant B A n * V * P^n
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg (leibnizConstant_nonneg hB hA _) hV)
    (pow_nonneg (zero_le_one.trans hP) _)
  have hAt (q : Plane) (hq : q ∈ S) : ‖iteratedFDeriv ℝ n Mv q‖ ≤ D := by
    have hp₀ : 0 ≤ P := zero_le_one.trans hP
    have hPoly' (l : ℕ) : ‖iteratedFDeriv ℝ l (whiteWickPositionPolynomial v) q‖ ≤ B l * P^l :=
      (hPoly l v hv q (mem_closedBall_zero_iff.mp hq)).trans
        (le_mul_of_one_le_right (hB l) (one_le_pow₀ hP))
    refine (wick_fderiv_mul_le q n (wickPositionPolynomial_contDiff v).contDiffAt hM.contDiffAt
      hp₀ hB hPoly' (fun l => hJets l q)).trans_eq ?_
    unfold D
    congr 1
    simp only [leibnizConstant, Finset.sum_mul, mul_assoc]
  have hOn (q : Plane) : ‖iteratedFDeriv ℝ n Mv q‖ ≤ S.indicator (fun _ => D) q := by
    by_cases hq : q ∈ S
    · simpa only [indicator_of_mem hq] using hAt q hq
    · have hz : iteratedFDeriv ℝ n Mv q = 0 := image_eq_zero_of_notMem_tsupport
        (fun hh => hq (hS' (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) n hh)))
      rw [hz, norm_zero, indicator_of_notMem hq]
  have hDom := (integrableOn_const (C := D) hS.measure_ne_top (μ := whiteWickPlaneVolume)).integrable_indicator hSm
  refine (integral_mono hI.norm hDom hOn).trans_eq ?_
  rw [integral_indicator_const _ hSm, smul_eq_mul]
  dsimp [W, C, D]
  ring

end QG.Scalar.Laboratory
