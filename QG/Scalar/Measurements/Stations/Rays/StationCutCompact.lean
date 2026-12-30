import QG.Scalar.Measurements.Stations.Rays.StationCutWeak
import QG.Scalar.Measurements.Stations.Rays.StationCutSpace
import QG.Scalar.Measurements.NullFaces.Flux.FaceRadialPrimitive
import QG.Scalar.Measurements.NullFaces.Flux.FaceRadialCore

/-! Smooth compact pairs are dense among completed cuts with zero rim. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval

namespace QG.Scalar.Measurements.Stations

open private interior_square_approx from QG.Scalar.Measurements.NullFaces.Flux.FaceRadialCore
open private regularCut_sub from QG.Scalar.Measurements.Stations.Rays.StationCutSpace

set_option autoImplicit false

private theorem smoothCutRegular {b : ℝ} {f p : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ ∞ p) (h₀ : f 0 = 0) :
    StationCutRegular b f p :=
  ⟨fun _ _ => hf.contDiffAt.of_le (by simp), h₀, hp.continuous.continuousOn⟩

private theorem smoothCutCompact {b : ℝ} (hb : 0 < b) (n : ℕ) {f p : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ ∞ p) (h₀ : f 0 = 0) (hB : f b = 0) :
    stationCutMode b n f p ∈ closure {u : StationCutMode b | StationCutTest b n u} := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let η := ε^2/10
  have hη : 0 < η := by dsimp [η]; positivity
  have hfAC : AbsolutelyContinuousOnInterval f 0 b :=
    ((hf.of_le (by simp) : ContDiff ℝ 1 f).contDiffOn.absolutelyContinuousOnInterval)
  have hfInt : IntegrableOn (fun x => (deriv f x)^2) (Ioo 0 b) :=
    ((hf.continuous_deriv (by simp)).pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hfFinite : (∫⁻ x in Ioo 0 b, ENNReal.ofReal ((deriv f x)^2)) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).mp
      hfInt.hasFiniteIntegral
  obtain ⟨g, hg, hgSupp, hEnergy⟩ :=
    faceRadial_core hb hf.continuous.measurable hfAC h₀ hB hfFinite n hη
  have hpInt : IntegrableOn (fun x => (p x)^2) (Ioo 0 b) :=
    (hp.continuous.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  obtain ⟨q, hq, hqSupp, hMom⟩ := interior_square_approx hp.continuous.measurable hpInt hη
  have hg₀ : g 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hgSupp h).1.false)
  have hF := smoothCutRegular (b := b) hf hp h₀
  have hG := smoothCutRegular (b := b) hg hq hg₀
  refine ⟨stationCutMode b n g q, ⟨g, q, hg, hq, ?_, ?_, hgSupp, hqSupp, rfl⟩, ?_⟩
  · exact isCompact_Icc.of_isClosed_subset isClosed_closure (hgSupp.trans Ioo_subset_Icc_self)
  · exact isCompact_Icc.of_isClosed_subset isClosed_closure (hqSupp.trans Ioo_subset_Icc_self)
  rw [dist_eq_norm, ← stationCutMode_sub hb n hF hG (regularCut_sub hF hG)
    (fun _ _ => ⟨rfl, rfl⟩)]
  apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
  apply (stationCutMode_bound hb n (regularCut_sub hF hG)).2.trans_lt
  let D := Area.Cone.degreeDensity n (f-g)
  have hDNonneg (x : ℝ) : 0 ≤ D x := by dsimp [D, Area.Cone.degreeDensity]; positivity
  have hDMeas : Measurable D :=
    ((measurable_deriv (f-g)).pow_const 2).add (measurable_const.mul
      (((hf.sub hg).continuous.measurable.div measurable_id).pow_const 2))
  have hApprox : (∫⁻ x in Ioo 0 b, ENNReal.ofReal (D x)) < ENNReal.ofReal η := hEnergy
  have hDInt : IntegrableOn D (Ioo 0 b) :=
    ⟨hDMeas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hDNonneg)).mpr
        (hApprox.trans ENNReal.ofReal_lt_top)⟩
  have hDSmall : (∫ x in Ioo 0 b, D x) < η := by
    apply (ENNReal.ofReal_lt_ofReal_iff hη).mp
    rw [ofReal_integral_eq_lintegral_ofReal hDInt (Eventually.of_forall hDNonneg)]
    exact hApprox
  have hMomInt : IntegrableOn (fun x => ((p-q) x)^2) (Ioo 0 b) :=
    ((hp.sub hq).continuous.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [stationCapData, intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo,
    integral_add hMomInt hDInt]
  change 5 * ((∫ x in Ioo (0:ℝ) b, (p x - q x)^2) + (∫ x in Ioo 0 b, D x)) < ε^2
  dsimp only [η] at hMom hDSmall
  linarith only [hMom, hDSmall]

theorem stationCutCompact {b : ℝ} (hb : 0 < b) (n : ℕ) {X : StationCutMode b}
    (hX : X ∈ stationCutSpace b hb n) (hRim : stationCutRim b X = 0) :
    X ∈ closure {u : StationCutMode b | StationCutTest b n u} := by
  let smooth : Set (StationCutMode b) :=
    {u | ∃ f p : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ p ∧ f 0 = 0 ∧
      stationCutMode b n f p = u}
  have hSmooth : X ∈ closure smooth := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨f, p, hf, hp, ⟨δ, hδ, hOff⟩, hNear⟩ := stationCutSpace_dense hb n hX hε
    exact ⟨_, ⟨f, p, hf, hp, (hOff 0 hδ).1, rfl⟩, by simpa only [dist_eq_norm] using hNear⟩
  let ramp (x : ℝ) := x / b
  have hRamp : ContDiff ℝ ∞ ramp := contDiff_id.div_const b
  have hRamp₀ : ramp 0 = 0 := zero_div b
  have hRampB : ramp b = 1 := div_self hb.ne'
  let U := stationCutMode b n ramp 0
  let correct (Y : StationCutMode b) := Y - stationCutRim b Y • U
  have hCorrect : Continuous correct :=
    continuous_id.sub ((stationCutRim b).continuous.smul continuous_const)
  have hImage : correct X ∈ closure (correct '' smooth) :=
    image_closure_subset_closure_image hCorrect ⟨X, hSmooth, rfl⟩
  have hFixed : correct X = X := by simp only [correct, hRim, zero_smul, sub_zero]
  rw [hFixed] at hImage
  refine closure_minimal ?_ isClosed_closure hImage
  rintro _ ⟨Y, ⟨f, p, hf, hp, hf₀, rfl⟩, rfl⟩
  have hF := smoothCutRegular (b := b) hf hp hf₀
  have hZeroSmooth : ContDiff ℝ ∞ (0 : ℝ → ℝ) := contDiff_zero_fun
  have hU := smoothCutRegular (b := b) hRamp hZeroSmooth hRamp₀
  have hScaledSmooth : ContDiff ℝ ∞ (f b • ramp) := hRamp.const_smul (f b)
  have hScaled₀ : (f b • ramp) 0 = 0 := by
    simp only [Pi.smul_apply, hRamp₀, smul_zero]
  have hScaled := smoothCutRegular (b := b) hScaledSmooth hZeroSmooth hScaled₀
  have hScale := stationCutMode_scale hb n (f b) hU hScaled
    (fun _ _ => ⟨rfl, (mul_zero _).symm⟩)
  have hCorrected₀ : (f - f b • ramp) 0 = 0 := by
    simp only [Pi.sub_apply, hf₀, hScaled₀, sub_self]
  have hCorrectedSmooth : ContDiff ℝ ∞ (f - f b • ramp) := hf.sub hScaledSmooth
  have hCorrected := smoothCutRegular (b := b) hCorrectedSmooth hp hCorrected₀
  have hSub := stationCutMode_sub hb n hF hScaled hCorrected
    (fun _ _ => ⟨rfl, (sub_zero _).symm⟩)
  change stationCutMode b n f p -
    stationCutRim b (stationCutMode b n f p) • stationCutMode b n ramp 0 ∈
      closure {u : StationCutMode b | StationCutTest b n u}
  rw [stationCutRim_apply hb n hF, ← hScale, ← hSub]
  apply smoothCutCompact hb n hCorrectedSmooth hp hCorrected₀
  simp only [Pi.sub_apply, Pi.smul_apply, hRampB, smul_eq_mul, mul_one, sub_self]

end QG.Scalar.Measurements.Stations
