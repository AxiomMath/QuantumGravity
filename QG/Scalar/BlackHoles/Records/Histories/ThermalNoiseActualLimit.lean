import QG.Scalar.BlackHoles.Records.Histories.ThermalNoiseLinearization
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba

/-! Weak limits of the actual mass and surprisal on the complete round calendar. -/

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical Topology RealInnerProductSpace Matrix

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- The distribution of an observable under the actual finite path probabilities. -/
def pathObservableLaw {E : Type*} [MeasurableSpace E] (hR : 0 < R)
    (X : Path t → E) : ProbabilityMeasure E :=
  ⟨∑ π : Path t, ENNReal.ofReal (probability t π) • Measure.dirac (X π), ⟨by
    simp only [Measure.finsetSum_apply, Measure.smul_apply, Measure.dirac_apply_of_mem
      (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun π _ => path_probability_nonneg t hR π),
      path_probability_sum t hR, ENNReal.ofReal_one]⟩⟩

theorem pathObservableLaw_apply {E : Type*} [MeasurableSpace E] (hR : 0 < R)
    (X : Path t → E) {S : Set E} (hS : MeasurableSet S) :
    (pathObservableLaw t hR X : Measure E) S =
      ENNReal.ofReal (pathEventWeight t (fun π => X π ∈ S)) := by
  change (∑ π : Path t, ENNReal.ofReal (probability t π) • Measure.dirac (X π)) S = _
  rw [Measure.finsetSum_apply, pathEventWeight, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun π _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply' _ hS]
    by_cases hm : X π ∈ S <;> simp [hm]
  · intro π _
    split_ifs
    · exact path_probability_nonneg t hR π
    · exact le_rfl

theorem pathObservableLaw_map {E G : Type*} [MeasurableSpace E] [MeasurableSpace G]
    (hR : 0 < R) (X : Path t → E) {g : E → G} (hg : Measurable g) :
    (pathObservableLaw t hR X).map g = pathObservableLaw t hR (fun π => g (X π)) := by
  apply ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq
  intro S hS
  rw [ProbabilityMeasure.map_apply' _ hg.aemeasurable hS,
    pathObservableLaw_apply _ _ _ (hg hS), pathObservableLaw_apply _ _ _ hS]
  rfl

private theorem pathObservableLaw_integral {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] (hR : 0 < R) (X : Path t → E) (g : E → ℝ) :
    ∫ x, g x ∂(pathObservableLaw t hR X) = ∑ π : Path t, probability t π * g (X π) := by
  change (∫ x, g x ∂(∑ π : Path t, ENNReal.ofReal (probability t π) • Measure.dirac (X π))) = _
  rw [integral_finsetSum_measure (fun π _ => (integrable_dirac (by simp)).smul_measure (by simp))]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (path_probability_nonneg t hR π),
    smul_eq_mul]

/-- The actual joint law of the scaled complete-round mass and prefix surprisal. -/
def thermalNoiseActualLaw (hR : 0 < R) (n : ℕ) : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
  pathObservableLaw t hR (fun π => WithLp.toLp 2 (thermalNoiseActualFluctuation t n π))

private theorem pathObservableLaw_integral_dist_le {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (hR : 0 < R)
    (X Y : Path t → E) (f : E → ℝ) {u C δ : ℝ} (hu : 0 ≤ u)
    (hclose : ∀ π, dist (X π) (Y π) ≤ δ → dist (f (X π)) (f (Y π)) ≤ u)
    (hbounded : ∀ x y, dist (f x) (f y) ≤ C) :
    dist (∫ x, f x ∂(pathObservableLaw t hR X)) (∫ x, f x ∂(pathObservableLaw t hR Y)) ≤
      u + C * pathEventWeight t (fun π => δ < dist (X π) (Y π)) := by
  rw [pathObservableLaw_integral, pathObservableLaw_integral, Real.dist_eq, ← Finset.sum_sub_distrib]
  calc
    |∑ π : Path t, (probability t π * f (X π) - probability t π * f (Y π))|
        ≤ ∑ π : Path t, |probability t π * (f (X π) - f (Y π))| := by
      simpa only [mul_sub] using
        (Finset.abs_sum_le_sum_abs (fun π : Path t => probability t π * f (X π) -
          probability t π * f (Y π)) Finset.univ)
    _ ≤ ∑ π : Path t, (u * probability t π +
        C * (if δ < dist (X π) (Y π) then probability t π else 0)) := by
      refine Finset.sum_le_sum fun π _ => ?_
      rw [abs_mul, abs_of_nonneg (path_probability_nonneg t hR π), ← Real.dist_eq, mul_comm (probability t π)]
      split_ifs with h
      · exact (mul_le_mul_of_nonneg_right (hbounded _ _) (path_probability_nonneg t hR π)).trans
          (le_add_of_nonneg_left (mul_nonneg hu (path_probability_nonneg t hR π)))
      · rw [mul_zero, add_zero]
        exact mul_le_mul_of_nonneg_right (hclose π (le_of_not_gt h)) (path_probability_nonneg t hR π)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, path_probability_sum t hR,
        mul_one, pathEventWeight]

/-- Weak convergence transfers between observables that approach each other
in probability under the same finite path law at every index. -/
theorem pathObservableLaw_tendsto_of_compare {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] (scale : ℕ → ℝ) (hpos : ∀ k, 0 < scale k) (s : ℕ → ℕ)
    (t : ∀ k, Schedule F d (scale k) (s k)) (X Y : ∀ k, Path (t k) → E)
    {ν : ProbabilityMeasure E}
    (hweak : Tendsto (fun k => pathObservableLaw (t k) (hpos k) (Y k)) atTop (𝓝 ν))
    (hclose : ∀ δ > 0, ∀ η > 0, ∀ᶠ k in atTop,
      pathEventWeight (t k) (fun π => δ < dist (X k π) (Y k π)) ≤ η) :
    Tendsto (fun k => pathObservableLaw (t k) (hpos k) (X k)) atTop (𝓝 ν) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f ⟨C, hC⟩ ⟨L, hL⟩
  obtain ⟨x⟩ := ν.nonempty
  have hC₀ : 0 ≤ C := by simpa using hC x x
  have hTest := tendsto_iff_forall_lipschitz_integral_tendsto.mp hweak f ⟨C, hC⟩ ⟨L, hL⟩
  rw [Metric.tendsto_nhds] at hTest ⊢
  intro ε hε
  let δ : ℝ := ε / (4 * (1 + (L : ℝ)))
  let η : ℝ := ε / (4 * (1 + C))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hη : 0 < η := div_pos hε (by positivity)
  have hbudget {B : ℝ} (hB : 0 ≤ B) : B * (ε / (4 * (1 + B))) ≤ ε / 4 := by
    calc
      B * (ε / (4 * (1 + B))) ≤ (1 + B) * (ε / (4 * (1 + B))) := by gcongr; linarith
      _ = ε / 4 := by field_simp
  filter_upwards [hTest (ε / 2) (half_pos hε), hclose δ hδ η hη] with k hk hbad
  have hbound := pathObservableLaw_integral_dist_le (t k) (hpos k) (X k) (Y k) f
    (u := (L : ℝ) * δ) (C := C) (δ := δ) (mul_nonneg L.coe_nonneg hδ.le)
    (fun π hp => (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hp L.coe_nonneg)) hC
  have hle := hbound.trans (show (L : ℝ) * δ +
      C * pathEventWeight (t k) (fun π => δ < dist (X k π) (Y k π)) ≤ ε / 2 by
    linarith only [hbudget L.coe_nonneg, (mul_le_mul_of_nonneg_left hbad hC₀).trans (hbudget hC₀)])
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add_of_le_of_lt hle hk).trans_eq (add_halves ε))

/-- For any sequence of complete live prefixes with convergent mass endpoints,
the actual mass and prefix-surprisal fluctuations converge jointly under
their full path law to the centered Gaussian of integrated thermal covariance. -/
theorem thermalNoiseActualLaw_tendsto (d : Mesh) (F : Barrier)
    {a b M H : ℝ} (ha : 0 < a) (haθ : a ≤ d.θ) (hab : a < b) (hbM : b ≤ M)
    (hM : d.θ ≤ M) (hH : 0 < H)
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop atTop) (hpos : ∀ k, 0 < scale k)
    (s : ℕ → ℕ) (t : ∀ k, Schedule F d (scale k) (s k)) (n : ℕ → ℕ)
    (hn : ∀ k, n k ≤ (t k).rounds)
    (hcap : ∀ k, massLevel d (scale k) (s k) / scale k ≤ M)
    (hround : ∀ k, ((t k).rounds : ℝ) ≤ H * scale k ^ 2)
    (hdate : ∀ k, thermalPrefixDate (t k) ((t k).slots * n k) ≤ (t k).endDate)
    (hterminal : ∀ k, b ≤ (t k).flow (thermalPrefixDate (t k) ((t k).slots * n k)))
    {terminal initial : ℝ}
    (hterm : Tendsto (fun k => (t k).flow (thermalPrefixDate (t k) ((t k).slots * n k)))
      atTop (𝓝 terminal))
    (hinit : Tendsto (fun k => massLevel d (scale k) (s k) / scale k) atTop (𝓝 initial)) :
    Tendsto (fun k => thermalNoiseActualLaw (t k) (hpos k) (n k)) atTop
      (𝓝 (⟨multivariateGaussian 0 (thermalNoiseCovarianceMatrix d F terminal initial),
        inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))) := by
  let X (k : ℕ) (π : Path (t k)) : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (thermalNoiseActualFluctuation (t k) (n k) π)
  let Y (k : ℕ) := thermalNoisePropagatedPair (t k) (hn k) a
  have hprop := thermalNoisePropagatedLaw_tendsto d F ha hab hM hH scale hscale hpos s t n hn
    hcap hround hdate hterminal hterm hinit
  refine pathObservableLaw_tendsto_of_compare scale hpos s t X Y hprop ?_
  intro ε hε η hη
  let K : NNReal := (Fintype.card (Fin 2) : NNReal) ^ (1 / (2 : ENNReal)).toReal
  let δ : ℝ := ε / (1 + K)
  have hK : 0 ≤ (K : ℝ) := K.coe_nonneg
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδε : (K : ℝ) * δ ≤ ε := by
    rw [show (K : ℝ) * δ = K * ε / (1 + K) by simp only [δ, mul_div_assoc]]
    apply (div_le_iff₀ (by positivity : 0 < (1 + (K : ℝ)))).2
    nlinarith
  filter_upwards [hscale.eventually
    (thermalNoiseActualFluctuation_propagated_uniform d F ha haθ hab hbM hM hH hδ hη)]
    with k ⟨_, he⟩
  refine (pathEventWeight_mono (t k) (hpos k) (fun π _ hp => ?_)).trans
    (he (t k) (hcap k) (hround k) (hn k) (hdate k) (hterminal k))
  by_contra! hl
  have hdist : dist (X k π) (Y k π) ≤ (K : ℝ) *
      ‖thermalNoiseActualFluctuation (t k) (n k) π - (fun i => Y k π i)‖ :=
    (PiLp.lipschitzWith_toLp 2 (fun _ : Fin 2 => ℝ)).dist_le_mul _ _
  exact hp.not_ge ((hdist.trans (mul_le_mul_of_nonneg_left hl hK)).trans hδε)

private theorem thermalNoiseGaussian_map_inner (d : Mesh) (F : Barrier)
    {terminal initial : ℝ} (hle : terminal ≤ initial) (v : EuclideanSpace ℝ (Fin 2)) :
    (multivariateGaussian 0 (thermalNoiseCovarianceMatrix d F terminal initial)).map
      (fun x => ⟪v, x⟫) =
    gaussianReal 0 (thermalNoiseCovarianceMass d F (fun i => v i) terminal initial).toNNReal := by
  let covariance : Matrix (Fin 2) (Fin 2) ℝ := thermalNoiseCovarianceMatrix d F terminal initial
  let L := innerSL ℝ v
  have hcov := covarianceBilin_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 2)))
    (thermalNoiseCovarianceMatrix_posSemidef d F hle) v v
  have hvariance : (fun i => v i) ⬝ᵥ (covariance *ᵥ fun i => v i) = thermalNoiseCovarianceMass d F (fun i => v i) terminal initial :=
    thermalNoiseCovarianceMatrix_project d F terminal initial (fun i => v i)
  change (multivariateGaussian 0 covariance).map L = _
  rw [IsGaussian.map_eq_gaussianReal, L.integral_comp_id_comm IsGaussian.integrable_id,
    integral_id_multivariateGaussian, map_zero]
  change gaussianReal 0 (variance (fun x => ⟪v, x⟫) (multivariateGaussian 0 covariance)).toNNReal = _
  rw [← covarianceBilin_self IsGaussian.memLp_two_id v, hcov, hvariance]

/-- A converging sequence of rows applied to the actual fluctuations has
the centered one-dimensional Gaussian limit with the projected covariance. -/
theorem thermalNoiseActualLaw_project_tendsto (d : Mesh) (F : Barrier)
    (scale : ℕ → ℝ) (hpos : ∀ k, 0 < scale k) (s : ℕ → ℕ)
    (t : ∀ k, Schedule F d (scale k) (s k)) (n : ℕ → ℕ)
    {terminal initial : ℝ} (hle : terminal ≤ initial)
    (hweak : Tendsto (fun k => thermalNoiseActualLaw (t k) (hpos k) (n k)) atTop
      (𝓝 (⟨multivariateGaussian 0 (thermalNoiseCovarianceMatrix d F terminal initial),
        inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))))
    (row : ℕ → EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2))
    (hrow : Tendsto row atTop (𝓝 v)) :
    Tendsto (fun k => pathObservableLaw (t k) (hpos k)
      (fun π => ⟪row k, WithLp.toLp 2 (thermalNoiseActualFluctuation (t k) (n k) π)⟫))
      atTop (𝓝 (⟨gaussianReal 0
        (thermalNoiseCovarianceMass d F (fun i => v i) terminal initial).toNNReal,
        inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let ν : ProbabilityMeasure E := ⟨multivariateGaussian 0
    (thermalNoiseCovarianceMatrix d F terminal initial), inferInstance⟩
  let μ (k : ℕ) := thermalNoiseActualLaw (t k) (hpos k) (n k)
  let g (z : E × E) : ℝ := ⟪z.1, z.2⟫
  have hg : Continuous g := by
    dsimp only [g]
    fun_prop
  have hd : Tendsto (fun k => diracProba (row k)) atTop (𝓝 (diracProba v)) :=
    (continuous_diracProba.tendsto _).comp hrow
  have hp : Tendsto (fun k => (diracProba (row k)).prod (μ k)) atTop
      (𝓝 ((diracProba v).prod ν)) :=
    (ProbabilityMeasure.continuous_prod.tendsto (diracProba v, ν)).comp (hd.prodMk_nhds hweak)
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun k => (diracProba (row k)).prod (μ k)) ((diracProba v).prod ν) hp hg
  have hdirac (w : E) (P : ProbabilityMeasure E) :
      ((diracProba w).prod P).map g = P.map (fun x => ⟪w, x⟫) := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((Measure.dirac w).prod (P : Measure E)).map g =
      (P : Measure E).map (fun x => ⟪w, x⟫)
    rw [Measure.dirac_prod, Measure.map_map hg.measurable measurable_prodMk_left]
    rfl
  simp only [hdirac] at hmap
  have hmapActual (k : ℕ) :
      (μ k).map (fun x => ⟪row k, x⟫) = pathObservableLaw (t k) (hpos k)
        (fun π => ⟪row k, WithLp.toLp 2 (thermalNoiseActualFluctuation (t k) (n k) π)⟫) := by
    exact pathObservableLaw_map (t k) (hpos k) _ (show Measurable (fun x => ⟪row k, x⟫) by fun_prop)
  have hmapLimit : ν.map (fun x => ⟪v, x⟫) =
      (⟨gaussianReal 0 (thermalNoiseCovarianceMass d F (fun i => v i) terminal initial).toNNReal,
        inferInstance⟩ : ProbabilityMeasure ℝ) :=
    ProbabilityMeasure.toMeasure_injective (thermalNoiseGaussian_map_inner d F hle v)
  rw [hmapLimit] at hmap
  exact hmap.congr' (Eventually.of_forall hmapActual)

end QG.Scalar.Records
