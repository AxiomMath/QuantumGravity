import QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Fixed-stage differentiation of the exact spatially translated fraction.
The regularized ratio is used only to differentiate the prescribed symbol. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology
namespace QG.Scalar.Geometry.NativeStageDifferentiation
open ScalarModel ScalarModel.BH QG.Canonical.BH.FractionSymbol

section CompactIntegral

universe u
variable {E V : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

def partialFirst (F : E × Space3 → V) (p : E × Space3) : E →L[ℝ] V :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ E Space3)

omit [ProperSpace E] [CompleteSpace V] in
private theorem partialFirst_contDiff {F : E × Space3 → V} {k : ℕ}
    (hF : ContDiff ℝ ((k : ℕ∞) + 1) F) :
    ContDiff ℝ k (partialFirst F) := by
  let L := (ContinuousLinearMap.compL ℝ E (E × Space3) V).flip
    (ContinuousLinearMap.inl ℝ E Space3)
  exact L.contDiff.comp (hF.fderiv_right le_rfl)

def compactIntegral (K : Set Space3) (F : E × Space3 → V) (p : E) : V :=
  ∫ y in K, F (p, y)

omit [CompleteSpace V] in
theorem compactIntegral_hasFDerivAt {F : E × Space3 → V} (hF : ContDiff ℝ 1 F)
    {K : Set Space3} (hK : IsCompact K) (p : E) :
    HasFDerivAt (compactIntegral K F) (compactIntegral K (partialFirst F) p) p := by
  let μ := (volume : Measure Space3).restrict K
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using hK.measure_lt_top (μ := volume)⟩
  have hf (x : E) : Continuous (fun y : Space3 => F (x, y)) :=
    hF.continuous.comp (continuous_const.prodMk continuous_id)
  have hd : Continuous (partialFirst F) :=
    (partialFirst_contDiff (k := 0) (by simpa using hF)).continuous
  have hdx (x : E) : Continuous (fun y : Space3 => partialFirst F (x, y)) :=
    hd.comp (continuous_const.prodMk continuous_id)
  obtain ⟨B, hB⟩ := (((isCompact_closedBall p 1).prod hK).image hd.norm).bddAbove
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ)
    (s := ball p 1) (bound := fun _ => B)
    (ball_mem_nhds p zero_lt_one) (Eventually.of_forall fun x => (hf x).aestronglyMeasurable)
    ((hf p).continuousOn.integrableOn_compact hK) (hdx p).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hK.measurableSet] with y hy x hx
    exact hB ⟨(x, y), ⟨ball_subset_closedBall hx, hy⟩, rfl⟩
  · exact integrable_const B
  · exact Eventually.of_forall fun y x _ =>
      (hF.differentiable one_ne_zero (x, y)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x y)

omit [NormedSpace ℝ E] [CompleteSpace V] in
private theorem compactIntegral_continuous {F : E × Space3 → V} (hF : Continuous F)
    {K : Set Space3} (hK : IsCompact K) : Continuous (compactIntegral K F) := by
  let μ := (volume : Measure Space3).restrict K
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using hK.measure_lt_top (μ := volume)⟩
  refine continuous_iff_continuousAt.mpr fun p => ?_
  obtain ⟨B, hB⟩ := (((isCompact_closedBall p 1).prod hK).image hF.norm).bddAbove
  apply continuousAt_of_dominated (μ := μ) (bound := fun _ => B)
    (Eventually.of_forall fun x => (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · filter_upwards [closedBall_mem_nhds p zero_lt_one] with x hx
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    exact hB ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  · exact integrable_const B
  · exact Eventually.of_forall fun y =>
      (hF.comp (continuous_id.prodMk continuous_const)).continuousAt

/-- Every finite regularity order passes through the same compact integral. -/
theorem compactIntegral_contDiff {K : Set Space3} (hK : IsCompact K) (k : ℕ)
    {F : E × Space3 → V} (hF : ContDiff ℝ k F) :
    ContDiff ℝ k (compactIntegral K F) := by
  induction k generalizing V with
  | zero => exact contDiff_zero.mpr (compactIntegral_continuous hF.continuous hK)
  | succ k ih =>
    have hS : ContDiff ℝ ((k : ℕ∞) + 1) F := by exact_mod_cast hF
    have h₁ : ContDiff ℝ 1 F := hS.of_le (by
      exact_mod_cast (show 1 ≤ k + 1 by omega))
    have hd := fun p => compactIntegral_hasFDerivAt h₁ hK p
    have hdEq : fderiv ℝ (compactIntegral K F) = compactIntegral K (partialFirst F) :=
      funext fun p => (hd p).fderiv
    have hCont : ContDiff ℝ k (fderiv ℝ (compactIntegral K F)) := by
      rw [hdEq]
      exact ih (partialFirst_contDiff hS)
    have hOut : ContDiff ℝ ((k : ℕ∞) + 1) (compactIntegral K F) :=
      contDiff_succ_iff_fderiv.mpr
        ⟨fun p => (hd p).differentiableAt, by simp, hCont⟩
    exact_mod_cast hOut

omit [ProperSpace E] [CompleteSpace V] in
theorem norm_compactIntegral_partialFirst_le {F : E × Space3 → V}
    {K : Set Space3} (hK : IsCompact K) (p : E) {D : ℝ}
    (hD : ∀ y ∈ K, ‖fderiv ℝ F (p, y)‖ ≤ D) :
    ‖compactIntegral K (partialFirst F) p‖ ≤ D * volume.real K := by
  let μ := (volume : Measure Space3).restrict K
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using hK.measure_lt_top (μ := volume)⟩
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun y => partialFirst F (p, y)) (C := D) (by
      filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
      calc
        _ ≤ ‖fderiv ℝ F (p, y)‖ * ‖ContinuousLinearMap.inl ℝ E Space3‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ F (p, y)‖ * 1 := mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.norm_inl_le_one ℝ E Space3) (norm_nonneg _)
        _ ≤ D := by simpa using hD y hy)
  simpa [μ, compactIntegral, measureReal_def] using h

end CompactIntegral

variable {s : Schedule} {j : ℕ}

/-- The exact cutoff factor is smooth even at zero. Near zero it vanishes
identically, and elsewhere the prescribed denominator is nonzero. -/
theorem cutoff_div_sq_contDiff (S : Stage s j) (k : ℕ) :
    ContDiff ℝ k (fun a : ℝ => S.cutoff a / a^2) := by
  rw [contDiff_iff_contDiffAt]
  intro a
  by_cases h : a = 0
  · subst a
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds S.edgePositive] with b hb
    rw [S.cutoffStep.2.2.2.1 b (le_of_lt hb), zero_div]
  · exact (S.cutoffStep.2.1 k).contDiffAt.div
      (contDiffAt_id.pow 2) (pow_ne_zero _ h)

section NativeStage

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

def outerPower (S : Stage s j) (z : E → Amp) (p : E × Space3) : ℝ :=
  probePower S.probe (DS.translate p.2 (z p.1))

def projectedPower (S : Stage s j) (z : E → Amp) (p : E × Space3) : ℝ :=
  probePower S.probe (S.project (DS.translate p.2 (z p.1)))

/-- The ratio can be extended outside the active projected orbit since the
factor multiplying it vanishes there. -/
def regularizedIntegrand (S : Stage s j) (z : E → Amp)
    (ρ : E × Space3 → ℝ) (p : E × Space3) : ℝ :=
  outerPower S z p ^ 2 * (S.cutoff (projectedPower S z p) /
    projectedPower S z p ^ 2 * ρ p)

omit [ProperSpace E] in
theorem regularizedIntegrand_contDiff (S : Stage s j) {z : E → Amp}
    {ρ : E × Space3 → ℝ} (k : ℕ)
    (hOut : ContDiff ℝ k (outerPower S z)) (hPow : ContDiff ℝ k (projectedPower S z))
    (hRatio : ContDiff ℝ k ρ) : ContDiff ℝ k (regularizedIntegrand S z ρ) :=
  (hOut.pow 2).mul (((cutoff_div_sq_contDiff S k).comp hPow).mul hRatio)

omit [NormedSpace ℝ E] [ProperSpace E] in
/-- One spatial ball suffices on the germ, and inside it the extended
integrand equals the prescribed fraction integrand, including edge points. -/
theorem fitted_eventuallyEq_compactIntegral (S : Stage s j) {z : E → Amp} {p₀ : E}
    (hz : Amplitude (z p₀)) (hValid : S.valid)
    (hNear : ∀ δ > (0 : ℝ), ∀ᶠ p in 𝓝 p₀, Amplitude (z p) ∧
      lpNorm (fun k => z p k sc - z p₀ k sc) 2 volume < δ)
    {ρ : E × Space3 → ℝ}
    (hRatio : ∀ᶠ p in 𝓝 p₀, ∀ y, S.edge < projectedPower S z (p, y) →
      let q := S.project (DS.translate y (z p))
      q ∈ S.tube ∧ ρ (p, y) = S.six q / normalization S.probe S.cutoff q) :
    ∃ R : ℝ, (fun p => S.fitted (z p)) =ᶠ[𝓝 p₀]
      compactIntegral (closedBall 0 R) (regularizedIntegrand S z ρ) := by
  obtain ⟨δ, hδ, R, hBall⟩ := stage_active_projected_bounded_near S hz
  refine ⟨R, ?_⟩
  filter_upwards [hNear δ hδ, hRatio] with p hp hρ
  let q (y : Space3) := S.project (DS.translate y (z p))
  have hLocal (y : Space3) : S.localSymbol (q y) =
      S.cutoff (projectedPower S z (p, y)) / projectedPower S z (p, y)^2 * ρ (p, y) := by
    by_cases hy : S.edge < projectedPower S z (p, y)
    · obtain ⟨hTube, hFormula⟩ := hρ y hy
      obtain ⟨_, _, _, _, _, hLaw⟩ := hValid
      change q y ∈ S.tube at hTube
      change ρ (p, y) = S.six (q y) / normalization S.probe S.cutoff (q y) at hFormula
      rw [hFormula]
      exact (hLaw (q y) hTube).2.2.2.2.2.2.2.2
    · have hle : probePower S.probe (q y) ≤ S.edge := le_of_not_gt hy
      rw [hValid.1 _ hle]
      change 0 = S.cutoff (probePower S.probe (q y)) / _ * _
      rw [S.cutoffStep.2.2.2.1 _ hle, zero_div, zero_mul]
  have hOff (y : Space3) (hy : y ∉ closedBall 0 R) :
      regularizedIntegrand S z ρ (p, y) = 0 := by
    have hle : projectedPower S z (p, y) ≤ S.edge :=
      le_of_not_gt fun ha => hy (hBall (z p) hp.1 hp.2 y ha)
    unfold regularizedIntegrand
    rw [S.cutoffStep.2.2.2.1 _ hle, zero_div, zero_mul, mul_zero]
  change (∫ y, probePower S.probe (DS.translate y (z p))^2 * S.localSymbol (q y)) =
    ∫ y in closedBall 0 R, regularizedIntegrand S z ρ (p, y)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hOff]
  exact integral_congr_ae (Eventually.of_forall fun y => by
    change _ * S.localSymbol (q y) = _
    rw [hLocal y]
    rfl)

/-- The classical side of the native coherent comparison has every supplied
finite derivative order on its exact prescribed germ. -/
theorem fitted_contDiffAt (S : Stage s j) {z : E → Amp} {p₀ : E}
    (hz : Amplitude (z p₀)) (hValid : S.valid)
    (hNear : ∀ δ > (0 : ℝ), ∀ᶠ p in 𝓝 p₀, Amplitude (z p) ∧
      lpNorm (fun k => z p k sc - z p₀ k sc) 2 volume < δ)
    {ρ : E × Space3 → ℝ}
    (hRatio : ∀ᶠ p in 𝓝 p₀, ∀ y, S.edge < projectedPower S z (p, y) →
      let q := S.project (DS.translate y (z p))
      q ∈ S.tube ∧ ρ (p, y) = S.six q / normalization S.probe S.cutoff q)
    (k : ℕ) (hOut : ContDiff ℝ k (outerPower S z)) (hPow : ContDiff ℝ k (projectedPower S z))
    (hSmooth : ContDiff ℝ k ρ) : ContDiffAt ℝ k (fun p => S.fitted (z p)) p₀ := by
  obtain ⟨R, hEq⟩ := fitted_eventuallyEq_compactIntegral S hz hValid hNear hRatio
  have hDiff := compactIntegral_contDiff (isCompact_closedBall (0 : Space3) R) k
    (regularizedIntegrand_contDiff S k hOut hPow hSmooth)
  exact hDiff.contDiffAt.congr_of_eventuallyEq hEq

end NativeStage

end QG.Scalar.Geometry.NativeStageDifferentiation
