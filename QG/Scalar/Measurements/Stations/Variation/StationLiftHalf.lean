import QG.Scalar.Measurements.Stations.Cells.StationCellHalf
import QG.Scalar.Measurements.Stations.Waves.StationWaveFinite
import QG.Scalar.Measurements.Stations.Waves.StationWaveReadClosure

/-! The width-dependent half-order estimate for zero-extended Dirichlet traces. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Classical ENNReal InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

attribute [local instance] faceMasterSpeciesCountable faceMasterModeCountable
  faceMasterModeMeasurable faceMasterModeSingleton

open private single single_approx from QG.Scalar.Measurements.Stations.Waves.StationWaveReadClosure
open private faceAffineInner faceAffineIntegral facePosition_tendsto
  from QG.Scalar.Measurements.NullFaces.Flux.FaceEnergySigma

private theorem singleHalf_sq {B : ℝ} {m : ModeIndex} {u : ℝ → ℝ}
    (hu : completed B (single m u)) :
    ENNReal.ofReal (‖faceHalf hu‖ ^ 2) =
      ENNReal.ofReal (1/(2*Real.pi)) *
        ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (((u z.1-u z.2)/(z.1-z.2))^2) := by
  rw [faceHalf_norm, halfNorm, Real.sq_sqrt ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hu.2.1.ne, halfSq, tsum_eq_single m]
  · simp [single]
  · intro j hj
    simp [single, hj]

private theorem singleAffine_sq {B : ℝ} (hb : 0 < B) {m : ModeIndex} {u : ℝ → ℝ}
    {F : Profile} (hF : MemLp (faceMasterProfile F) 2 (faceAffineMeasure B))
    (hSingle : F = single m u) :
    ‖hF.toLp _‖ ^ 2 = ∫ t in (0:ℝ)..B, (u t)^2 := by
  have hInner := faceAffineInner hF hF
  have hInt := (L2.integrable_inner (𝕜 := ℝ) (hF.toLp _) (hF.toLp _)).congr hInner
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_congr_ae hInner,
    faceAffineIntegral hInt, hSingle, tsum_eq_single m]
  · rw [intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo]
    simp [single, pow_two]
  · intro j hj
    simp [single, hj]

private theorem singlePosition_sq {B : ℝ} (hb : 0 < B) {m : ModeIndex} {u : ℝ → ℝ}
    (hu : energyDomain true B (single m u)) :
    ‖facePosition hb hu‖ ^ 2 = ∫ t in (0:ℝ)..B, (u t)^2 :=
  singleAffine_sq hb (facePosition_memLp hb hu) rfl

private theorem singleDerivative_sq {B : ℝ} (hb : 0 < B) {m : ModeIndex} {u : ℝ → ℝ}
    (hu : energyDomain true B (single m u)) :
    ‖(faceEnergy hu).fst‖ ^ 2 = ∫ t in (0:ℝ)..B, (deriv u t)^2 := by
  apply singleAffine_sq (m := m) hb (faceDerivative_memLp hu)
  funext j
  by_cases hj : j = m <;> simp [faceMasterRadialDerivative, single, hj]

/-- The normalized half-order difference form of a Dirichlet trace obeys
the same estimate at each positive width as its smooth approximants. -/
theorem StationWaveEdge.half {B w : ℝ} (hb : 0 < B) (hw : 0 < w)
    {f : ℝ → ℝ} (hf : StationWaveEdge B f) :
    let g := (Ioo 0 B).indicator f
    ENNReal.ofReal (1/(2*Real.pi)) *
      (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (((g z.1-g z.2)/(z.1-z.2))^2)) ≤
    ENNReal.ofReal (w⁻¹ * (∫ t in (0:ℝ)..B, (f t)^2) +
      w * ∫ t in (0:ℝ)..B, (deriv f t)^2) := by
  intro g
  let m : ModeIndex := ⟨.scalar, 0, 0, by simp⟩
  have hG := hf.single hb m
  obtain ⟨u, hu, hSmooth, hEnergy⟩ := single_approx hb m (f := g) hG
  have hFst : Continuous (@WithLp.fst 2 (FaceAffineL2 B) (FaceAffineL2 B)) :=
    WithLp.continuous_fst _ _ _
  have hLimitHalf := (faceHalf_of_energy_tendsto hb hG hu hEnergy).norm.pow 2
  have hLimitPosition := (facePosition_tendsto hb hG hu hEnergy).norm.pow 2
  have hLimitDerivative := (hFst.continuousAt.tendsto.comp hEnergy).norm.pow 2
  have hBound := le_of_tendsto_of_tendsto
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hLimitHalf)
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((hLimitPosition.const_mul w⁻¹).add (hLimitDerivative.const_mul w)))
    (Eventually.of_forall fun n => by
      simpa only [Function.comp_apply, singleHalf_sq (hu n).1, singlePosition_sq hb (hu n),
        singleDerivative_sq hb (hu n)] using stationCellHalf hb hw (hSmooth n).1 (hSmooth n).2)
  erw [singleHalf_sq (m := m) (u := g) hG.1, singlePosition_sq (m := m) (u := g) hb hG,
    singleDerivative_sq (m := m) (u := g) hb hG] at hBound
  have hInterior {t : ℝ} (ht : t ∈ Ioo 0 B) : g =ᶠ[𝓝 t] f := by
    filter_upwards [isOpen_Ioo.eventually_mem ht] with s hs
    exact indicator_of_mem hs f
  have hValueIntegral : (∫ t in (0:ℝ)..B, (g t)^2) = ∫ t in (0:ℝ)..B, (f t)^2 := by
    rw [intervalIntegral.integral_of_le hb.le, intervalIntegral.integral_of_le hb.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ ht => by rw [(hInterior ht).eq_of_nhds]
  have hDerivIntegral : (∫ t in (0:ℝ)..B, (deriv g t)^2) =
      ∫ t in (0:ℝ)..B, (deriv f t)^2 := by
    rw [intervalIntegral.integral_of_le hb.le, intervalIntegral.integral_of_le hb.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ ht => by rw [(hInterior ht).deriv_eq]
  simpa only [hValueIntegral, hDerivIntegral] using hBound

end QG.Scalar.Measurements.Stations
