import QG.Scalar.Geometry.CalibrationNative.NativeFractionParametricIntegral
import QG.Scalar.Geometry.CalibrationNative.NativePhysicalHeatMiddle

/-! Smoothness of the translated fitted and uncapped physical fraction on their finite germ. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology ContDiff NNReal InnerProductSpace

namespace QG.Scalar.Geometry.NativeFractionFitRegularity

open ScalarModel ScalarModel.BH Boson NativeAntiWickCoherent NativeHeatCorrection
open NativeMeshInputSymbol NativeProbeRegularity NativeTranslatedHeatBias
open QG.Canonical.BH QG.Canonical.BH.FractionSymbol NativePlaneLocality
open NativeStageDifferentiation NativeFractionSurvivorJets NativePhysicalHeatMiddle

universe u
set_option maxHeartbeats 1200000

/-- Domination on a common open set gives smoothness of the integral there.
The spatial sections require only measurability. -/
theorem contDiffOn_integral_of_sections {Y E V : Type u} [MeasurableSpace Y] {μ : Measure Y}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
    [MeasurableSpace V] [BorelSpace V]
    (k : ℕ) {f : Y → E → V} {U : Set E} (hU : IsOpen U)
    (hF : ∀ y, ContDiff ℝ k (f y)) (hMeas : ∀ p ∈ U, Measurable (fun y => f y p))
    {W : ℕ → Y → ℝ} (hW : ∀ i ≤ k, Integrable (W i) μ)
    (hPrice : ∀ i ≤ k, ∀ p ∈ U, ∀ y, ‖iteratedFDeriv ℝ i (f y) p‖ ≤ W i y) :
    ContDiffOn ℝ k (fun p => ∫ y, f y p ∂μ) U := by
  induction k generalizing V W with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact continuousOn_of_dominated
      (fun p hp => (hMeas p hp).aestronglyMeasurable)
      (fun p hp => .of_forall fun y => by simpa using hPrice 0 le_rfl p hp y)
      (hW 0 le_rfl) (.of_forall fun y => (hF y).continuous.continuousOn)
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    let f' (y : Y) := fderiv ℝ (f y)
    have hDiff (y : Y) (p : E) (_ : p ∈ U) : DifferentiableAt ℝ (f y) p :=
      (hF y).differentiable (by exact_mod_cast (Nat.succ_ne_zero k)) p
    have hPart (y : Y) : ContDiff ℝ k (f' y) :=
      (hF y).fderiv_right (by exact_mod_cast (le_rfl : k + 1 ≤ k + 1))
    have hMeas' (p : E) (hp : p ∈ U) : Measurable (fun y => f' y p) :=
      QG.Scalar.Barriers.trialWave_measurable_fderiv_of_sections hU hMeas hDiff hp
    have hPartPrice (i : ℕ) (hi : i ≤ k) (p : E) (hp : p ∈ U) (y : Y) :
        ‖iteratedFDeriv ℝ i (f' y) p‖ ≤ W (i + 1) y := by
      rw [show f' y = fderiv ℝ (f y) by rfl, norm_iteratedFDeriv_fderiv]
      exact hPrice (i + 1) (Nat.succ_le_succ hi) p hp y
    have hDeriv (p : E) (hp : p ∈ U) :
        HasFDerivAt (fun b => ∫ y, f y b ∂μ) (∫ y, f' y p ∂μ) p := by
      have hInt : Integrable (fun y => f y p) μ :=
        (hW 0 (Nat.zero_le _)).mono' (hMeas p hp).aestronglyMeasurable
          (.of_forall fun y => by simpa using hPrice 0 (Nat.zero_le _) p hp y)
      exact hasFDerivAt_integral_of_dominated_of_fderiv_le (s := U) (bound := W 1)
        (hU.mem_nhds hp) (Eventually.mono (hU.mem_nhds hp) fun b hb => (hMeas b hb).aestronglyMeasurable)
        hInt (hMeas' p hp).aestronglyMeasurable
        (.of_forall fun y b hb => by simpa using hPartPrice 0 (Nat.zero_le _) b hb y)
        (hW 1 (Nat.succ_le_succ (Nat.zero_le _)))
        (.of_forall fun y b hb => (hDiff y b hb).hasFDerivAt)
    refine ⟨fun p hp => (hDeriv p hp).differentiableAt.differentiableWithinAt,
      fun h => (by simp at h), ?_⟩
    exact (ih hPart hMeas' (fun i hi => hW (i + 1) (Nat.succ_le_succ hi)) hPartPrice).congr
      (fun p hp => (hDeriv p hp).fderiv)

variable {s : Schedule} {j : ℕ}

/-- A globally priced coefficient symbol has a smooth weighted fit on the
whole affine unit ball, even though its translation domain is unbounded. -/
theorem weighted_label_contDiffOn (D : Stage s j) {w : Amp} (hw : Amplitude w)
    {n : ℕ} {v : Fin n → Amp} (hv : ∀ i, Amplitude (v i)) (k : ℕ)
    {G : MeshSpace D.modes → ℝ} (hG : ContDiff ℝ k G) {M : ℕ → ℝ}
    (hM : ∀ i ≤ k, ∀ z, ‖iteratedFDeriv ℝ i G z‖ ≤ M i) :
    ContDiffOn ℝ k (fun p : Fin n → ℝ => ∫ a : Space3,
      let z := DS.translate a (w + ∑ i, p i • v i)
      probePower D.probe z ^ 2 * G (label D.modes z)) (ball 0 1) := by
  obtain ⟨W, hWi, hW, hC⟩ := affine_probePower_sq_jet_price D hw hv
  choose C hC₀ hPrice using hC
  obtain ⟨L, hL, hAffine⟩ := affine_label_uniform_linear D hw hv
  let A (b : (Fin n → ℝ) × Space3) := outerPower D (fun p => w + ∑ l, p l • v l) b ^ 2
  let B (b : (Fin n → ℝ) × Space3) := G (label D.modes (DS.translate b.2 (w + ∑ l, b.1 l • v l)))
  let J (i : ℕ) := L ^ i * M i
  let N (i : ℕ) := ∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) * (C l * J (i - l))
  have hA : ContDiff ℝ k A := (affine_outerPower_contDiff D hw hv k).pow 2
  have hB : ContDiff ℝ k B := hG.comp (affine_label_contDiff D hw hv k)
  have hBPrice (i : ℕ) (hi : i ≤ k) (p : Fin n → ℝ) (a : Space3) :
      ‖iteratedFDeriv ℝ i (fun b => B (b, a)) p‖ ≤ J i := by
    obtain ⟨T, hT, hEq⟩ := hAffine a
    let u := label D.modes (DS.translate a w)
    have he : (fun b => B (b,a)) = (fun z => G (u + z)) ∘ T := by
      funext b
      change G (label D.modes (DS.translate a (w + ∑ l, b l • v l))) = G (u + T b)
      rw [hEq]
    have hTrans : ContDiff ℝ i (fun z => G (u + z)) :=
      (hG.of_le (by exact_mod_cast hi)).comp (contDiff_const.add contDiff_id)
    rw [he, T.iteratedFDeriv_comp_right hTrans p le_rfl, iteratedFDeriv_comp_add_left]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hT _) (hM _ hi _)
      (norm_nonneg _) (pow_nonneg hL _)
  change ContDiffOn ℝ k (fun p : Fin n → ℝ => ∫ a : Space3, A (p,a) * B (p,a)) _
  refine contDiffOn_integral_of_sections k (U := ball (0 : Fin n → ℝ) 1)
    (f := fun a p => A (p,a) * B (p,a)) isOpen_ball
    (fun a => (hA.mul hB).comp (contDiff_id.prodMk (contDiff_const (c := a))))
    (fun p _ => ((hA.mul hB).continuous.comp (continuous_const.prodMk continuous_id)).measurable)
    (W := fun i a => N i * W a) (fun i _ => hWi.const_mul (N i)) ?_
  intro i hi p hp a
  have hAs : ContDiff ℝ k (fun q : Fin n → ℝ => A (q,a)) :=
    hA.comp (contDiff_id.prodMk (contDiff_const (c := a)))
  have hBs : ContDiff ℝ k (fun q : Fin n → ℝ => B (q,a)) :=
    hB.comp (contDiff_id.prodMk (contDiff_const (c := a)))
  refine (norm_iteratedFDeriv_mul_le hAs hBs p (by exact_mod_cast hi)).trans ?_
  dsimp only [N]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  have hGPrice := hBPrice (i - l) ((Nat.sub_le _ _).trans hi) p a
  calc
    _ ≤ (i.choose l : ℝ) * (C l * W a) * J (i - l) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left (hPrice l p (ball_subset_closedBall hp) a) (by positivity))
        hGPrice (norm_nonneg _) (mul_nonneg (by positivity) (mul_nonneg (hC₀ l) (hW a)))
    _ = _ := by ring

end QG.Scalar.Geometry.NativeFractionFitRegularity
