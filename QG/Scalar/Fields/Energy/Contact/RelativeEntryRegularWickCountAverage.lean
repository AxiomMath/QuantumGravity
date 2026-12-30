import QG.Spectral.Translations

/-! Ordered strong spectral averages for bounded occupation blocks. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral

variable {H : Hilbert}

private theorem countUnitary_continuous_apply {X : Type*} [TopologicalSpace X]
    {U : X → Unitary H H} (hU : ∀ v, Continuous fun x => U x v)
    {v : X → H.E} (hv : Continuous v) : Continuous fun x => U x (v x) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hvx : Tendsto v (𝓝 x) (𝓝 (v x)) := hv.continuousAt
  have hUx : Tendsto (fun y => U y (v x)) (𝓝 x) (𝓝 (U x (v x))) := (hU (v x)).continuousAt
  have h₁ := Metric.tendsto_nhds.mp hvx (ε/2) (by positivity)
  have h₂ := Metric.tendsto_nhds.mp hUx (ε/2) (by positivity)
  filter_upwards [h₁, h₂] with y hy hz
  calc
    dist (U y (v y)) (U x (v x)) ≤
        dist (U y (v y)) (U y (v x)) + dist (U y (v x)) (U x (v x)) :=
      dist_triangle _ _ _
    _ = dist (v y) (v x) + dist (U y (v x)) (U x (v x)) := by
      rw [(U y).isometry.dist_eq]
    _ < ε := by linarith

private def countSpectralPhase (A : Spectrum H) (s : ℝ) : Unitary H H :=
  unitaryPhase A (waveBB s) (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])

private theorem countSpectralPhase_continuous (A : Spectrum H) (v : H.E) :
    Continuous fun s => countSpectralPhase A s v := by
  rw [continuous_iff_continuousAt]
  intro s
  exact boundedTendsto A waveBB (waveBB s) v
    (Eventually.of_forall fun t => ae_of_all _ fun e => (waveNorm t e).le)
    (ae_of_all _ fun e => (show Continuous fun t => wave t e by unfold wave; fun_prop).tendsto s)

private def countConjugation (A : Spectrum H) (w : ℝ) (T : Op H) (v : H.E) (t : ℝ) :=
  countSpectralPhase A (t/w) (T (countSpectralPhase A (-t/w) v))

private theorem countConjugation_continuous (A : Spectrum H) (w : ℝ) (T : Op H) (v : H.E) :
    Continuous (countConjugation A w T v) :=
  countUnitary_continuous_apply (fun u => (countSpectralPhase_continuous A u).comp (by fun_prop))
    (T.continuous.comp ((countSpectralPhase_continuous A v).comp (by fun_prop)))

private theorem countAverage_integrable (A : Spectrum H) (w : ℝ) (T : Op H)
    {ψ : ℝ → ℂ} (hψ : Integrable ψ) (v : H.E) :
    Integrable (fun t => ψ t • countConjugation A w T v t) := by
  apply (hψ.norm.mul_const (‖T‖ * ‖v‖)).mono'
    (hψ.aestronglyMeasurable.smul (countConjugation_continuous A w T v).aestronglyMeasurable)
  apply ae_of_all
  intro t
  change ‖ψ t • countConjugation A w T v t‖ ≤ _
  rw [norm_smul, countConjugation, LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [LinearIsometryEquiv.norm_map] using T.le_opNorm (countSpectralPhase A (-t/w) v))
    (norm_nonneg _)

private theorem countAverage_bound (A : Spectrum H) (w : ℝ) (T : Op H)
    {ψ : ℝ → ℂ} (hψ : Integrable ψ) (v : H.E) :
    ‖∫ t, ψ t • countConjugation A w T v t‖ ≤ ((∫ t, ‖ψ t‖) * ‖T‖) * ‖v‖ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [mul_assoc, ← integral_mul_const]
  refine integral_mono (countAverage_integrable A w T hψ v).norm
    (hψ.norm.mul_const _) fun t => ?_
  rw [norm_smul, countConjugation, LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [LinearIsometryEquiv.norm_map] using T.le_opNorm (countSpectralPhase A (-t/w) v))
    (norm_nonneg _)

/-- The strong Bochner average at spectral width `w`. Each orbit has a
uniform integrable domination in terms of the input vector's norm. -/
def relativeEntry_countAverage (A : Spectrum H) (w : ℝ) (T : Op H)
    {ψ : ℝ → ℂ} (hψ : Integrable ψ) : Op H := by
  let B : H.E →ₗ[ℂ] H.E :=
    { toFun := fun v => ∫ t, ψ t • countConjugation A w T v t
      map_add' := fun u v => by
        simp only [countConjugation, map_add, smul_add]
        exact integral_add (countAverage_integrable A w T hψ u) (countAverage_integrable A w T hψ v)
      map_smul' := fun z v => by
        change (∫ t, ψ t • countConjugation A w T (z • v) t) =
          z • ∫ t, ψ t • countConjugation A w T v t
        simp only [countConjugation, map_smul, smul_comm (ψ _) z, integral_smul] }
  exact B.mkContinuous _ (countAverage_bound A w T hψ)

theorem relativeEntry_countAverage_apply (A : Spectrum H) (w : ℝ) (T : Op H)
    {ψ : ℝ → ℂ} (hψ : Integrable ψ) (v : H.E) :
    relativeEntry_countAverage A w T hψ v = ∫ t, ψ t •
      A.bounded (wave (t/w)) (T (A.bounded (wave (-t/w)) v)) := rfl

theorem relativeEntry_countAverage_norm (A : Spectrum H) (w : ℝ) (T : Op H)
    {ψ : ℝ → ℂ} (hψ : Integrable ψ) :
    ‖relativeEntry_countAverage A w T hψ‖ ≤ (∫ t, ‖ψ t‖) * ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) (countAverage_bound A w T hψ)

/-- A diagonal compression commutes with the strong average. This applies
on either side, so sector restrictions and a hard input floor survive each
average when their projections commute with the two phases. -/
theorem relativeEntry_countAverage_compression (A : Spectrum H) (w : ℝ) (P Q T : Op H)
    {ψ : ℝ → ℂ} (hψ : Integrable ψ)
    (hP : ∀ t v, P (A.bounded (wave t) v) = A.bounded (wave t) (P v))
    (hQ : ∀ t v, Q (A.bounded (wave t) v) = A.bounded (wave t) (Q v)) :
    P.comp ((relativeEntry_countAverage A w T hψ).comp Q) =
      relativeEntry_countAverage A w (P.comp (T.comp Q)) hψ := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, relativeEntry_countAverage_apply]
  have hi := countAverage_integrable A w T hψ (Q v)
  change P (∫ t, ψ t • countConjugation A w T (Q v) t) = _
  have hIntegral :
      P (∫ t, ψ t • countConjugation A w T (Q v) t) =
        ∫ t, P (ψ t • countConjugation A w T (Q v) t) :=
    ((P.restrictScalars ℝ).integral_comp_comm hi).symm
  rw [hIntegral]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    change P (ψ t • A.bounded (wave (t/w)) (T (A.bounded (wave (-t/w)) (Q v)))) =
      ψ t • A.bounded (wave (t/w)) ((P.comp (T.comp Q)) (A.bounded (wave (-t/w)) v))
    rw [map_smul, hP, ← hQ]
    rfl

theorem relativeEntry_countAverage_zero (A : Spectrum H) (w : ℝ) {ψ : ℝ → ℂ}
    (hψ : Integrable ψ) : relativeEntry_countAverage A w 0 hψ = 0 := by
  ext v
  simp [relativeEntry_countAverage_apply]

theorem relativeEntry_countAverage_sub (A : Spectrum H) (w : ℝ) (T B : Op H)
    {ψ : ℝ → ℂ} (hψ : Integrable ψ) :
    relativeEntry_countAverage A w (T - B) hψ =
      relativeEntry_countAverage A w T hψ - relativeEntry_countAverage A w B hψ := by
  ext v
  simp only [relativeEntry_countAverage_apply, sub_apply, map_sub, smul_sub]
  exact integral_sub (countAverage_integrable A w T hψ v) (countAverage_integrable A w B hψ v)

/-- The ordering applies the energy average first and the squared one-particle energy
average second. -/
def relativeEntry_countOrderedAverages (E SumSq : Spectrum H) (eWidth sWidth : ℝ) (T : Op H)
    {ψ : ℝ → ℂ} (hψ : Integrable ψ) : Op H :=
  relativeEntry_countAverage SumSq sWidth (relativeEntry_countAverage E eWidth T hψ) hψ

theorem relativeEntry_countOrderedAverages_norm (E SumSq : Spectrum H) (eWidth sWidth : ℝ) (T : Op H)
    {ψ : ℝ → ℂ} (hψ : Integrable ψ) :
    ‖relativeEntry_countOrderedAverages E SumSq eWidth sWidth T hψ‖ ≤ (∫ t, ‖ψ t‖)^2 * ‖T‖ := by
  refine (relativeEntry_countAverage_norm _ _ _ hψ).trans ?_
  rw [pow_two, mul_assoc]
  exact mul_le_mul_of_nonneg_left (relativeEntry_countAverage_norm _ _ _ hψ) (by positivity)

/-- Any vanishing two-sided block persists under both averaged generators
when the compressions commute with both physical spectral actions. -/
theorem relativeEntry_countOrderedAverages_zero_block (E SumSq : Spectrum H)
    (eWidth sWidth : ℝ) (P Q T : Op H) {ψ : ℝ → ℂ} (hψ : Integrable ψ)
    (hP : ∀ (A : Spectrum H), A = E ∨ A = SumSq →
      ∀ t v, P (A.bounded (wave t) v) = A.bounded (wave t) (P v))
    (hQ : ∀ (A : Spectrum H), A = E ∨ A = SumSq →
      ∀ t v, Q (A.bounded (wave t) v) = A.bounded (wave t) (Q v))
    (hzero : P.comp (T.comp Q) = 0) :
    P.comp ((relativeEntry_countOrderedAverages E SumSq eWidth sWidth T hψ).comp Q) = 0 := by
  rw [relativeEntry_countOrderedAverages,
    relativeEntry_countAverage_compression _ _ _ _ _ hψ (hP _ (Or.inr rfl)) (hQ _ (Or.inr rfl)),
    relativeEntry_countAverage_compression _ _ _ _ _ hψ (hP _ (Or.inl rfl)) (hQ _ (Or.inl rfl)),
    hzero, relativeEntry_countAverage_zero, relativeEntry_countAverage_zero]

end QG.Scalar.Fields
