import QG.Scalar.BlackHoles.Records.Release.ReleasedOpticalTravelInverse
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureTiming

/-! Parameter integrals for the original aperture source and optical path,
and joint measurability for the explicit shutter and stage. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology
open QG.ScalarModel.BH
open QG.Canonical.Aperture (Family Travel Optics lightSource opticalShift path lossRate)
open QG.Scalar.Barriers

namespace QG.Scalar.Records

abbrev ApertureValidTag (s : Schedule) := {l : Tag // QG.Canonical.BH.valid s l}

private abbrev OpticalChart (s : Schedule) := (ApertureValidTag s × ℝ) × ℝ

private theorem validTag_total_measurable (s : Schedule) :
    Measurable (fun l : ApertureValidTag s => total l.1) :=
  measurable_snd.fst.comp measurable_subtype_coe

private theorem validTag_prompt_measurable (s : Schedule) :
    Measurable (fun l : ApertureValidTag s => prompt l.1) :=
  (measurable_snd.snd.fst.comp measurable_subtype_coe).min measurable_const

theorem apertureValidTag_mass_measurable (s : Schedule) :
    Measurable (fun l : ApertureValidTag s => M l.1) :=
  (validTag_total_measurable s).mul (measurable_const.sub (validTag_prompt_measurable s))

private theorem validTag_K_measurable (s : Schedule) :
    Measurable (fun l : ApertureValidTag s => K l.1) :=
  (measurable_of_countable (fun j => Real.sqrt (r j))).comp
    (measurable_fst.comp measurable_subtype_coe)

private theorem opticalSmooth_measurable : Measurable (fun p : ℝ × ℝ => smooth p.1 p.2) := by
  have hBump : Measurable baseBump := by
    unfold baseBump
    exact Measurable.ite (measurableSet_lt measurable_id.abs measurable_const)
      (Real.continuous_exp.measurable.comp ((measurable_const.sub (measurable_id.pow_const 2)).inv.neg))
      measurable_const
  exact (hBump.comp (measurable_snd.div measurable_fst)).div (measurable_fst.mul_const _)

private theorem opticalAhead_measurable : Measurable (fun p : ℝ × ℝ => ahead p.1 p.2) := by
  have hCore : Measurable (fun p : ℝ × ℝ => 1 + p.2 / p.1) :=
    measurable_const.add (measurable_snd.div measurable_fst)
  exact Measurable.ite (measurableSet_le measurable_const measurable_snd)
    ((hCore.log.const_mul 2).add (measurable_fst.div (measurable_fst.add measurable_snd)))
    (measurable_const.max hCore)

variable {F : Barrier} {E : Family F} {s : Schedule} {b : Travel E s}

private def chartWeightedRate (b : Travel E s) (p : ℝ × ℝ) : ℝ :=
  if _ : p ∈ apertureTravelTimeChart s then b.weightedRate p.1 p.2 else 0

private theorem chartWeightedRate_measurable
    (hRate : Measurable (fun p : apertureTravelTimeChart s => b.weightedRate p.1.1 p.1.2)) :
    Measurable (chartWeightedRate b) :=
  hRate.dite measurable_const (measurableSet_apertureTravelTimeChart s)

/-- Joint Borel measurability of the exact source. The integration set
is the original moving interval, with its own mass and no label-law premise. -/
theorem apertureLightSource_measurable
    (hRate : Measurable (fun p : apertureTravelTimeChart s => b.weightedRate p.1.1 p.1.2)) :
    Measurable (fun p : ApertureValidTag s × ℝ => lightSource b (total p.1.1) (prompt p.1.1) p.2) := by
  let Z := ApertureValidTag s × ℝ
  let m (p : Z) : ℝ := M p.1.1
  let e (p : Z) : ℝ := total p.1.1
  let z (p : Z) : ℝ := prompt p.1.1
  have hm : Measurable m := (apertureValidTag_mass_measurable s).comp measurable_fst
  have he : Measurable e := (validTag_total_measurable s).comp measurable_fst
  have hz : Measurable z := (validTag_prompt_measurable s).comp measurable_fst
  let domain : Set (Z × ℝ) := {p | p.2 ∈ Ioc 0 (200 * m p.1 ^ 2)}
  have hDomain : MeasurableSet domain :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (((hm.comp measurable_fst).pow_const 2).const_mul 200))
  let kernel (p : Z × ℝ) : ℝ :=
    smooth (Real.sqrt (m p.1)) (p.1.2 - p.2) * chartWeightedRate b (e p.1, p.2 / m p.1 ^ 2)
  have hKernel : Measurable kernel :=
    (opticalSmooth_measurable.comp ((hm.sqrt.comp measurable_fst).prodMk
      (measurable_fst.snd.sub measurable_snd))).mul
      ((chartWeightedRate_measurable hRate).comp ((he.comp measurable_fst).prodMk
        (measurable_snd.div ((hm.comp measurable_fst).pow_const 2))))
  have hIntegral := ((hKernel.indicator hDomain).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ))).measurable
  have hPulse : Measurable (fun p : Z => e p * z p / m p * smooth (Real.sqrt (m p)) p.2) :=
    (((he.mul hz).div hm).mul (opticalSmooth_measurable.comp (hm.sqrt.prodMk measurable_snd)))
  convert hPulse.add (hIntegral.div (hm.pow_const 2)) using 1
  funext p
  change e p * z p / m p * smooth (Real.sqrt (m p)) p.2 + _ =
    e p * z p / m p * smooth (Real.sqrt (m p)) p.2 +
      (∫ v, domain.indicator kernel (p,v)) / m p ^ 2
  congr 2
  have hm₂ : 0 < m p ^ 2 := pow_pos (label_factors p.1.2).2.2.1 2
  have hi : (fun v => domain.indicator kernel (p,v)) =
      (Ioc 0 (200 * m p ^ 2)).indicator (fun v => kernel (p,v)) := rfl
  rw [intervalIntegral.integral_of_le (by positivity), hi, integral_indicator measurableSet_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro v hv
  have ht : v / m p ^ 2 ∈ Icc (0 : ℝ) 200 :=
    ⟨div_nonneg hv.1.le hm₂.le, (div_le_iff₀ hm₂).mpr hv.2⟩
  have hmem : (e p, v / m p ^ 2) ∈ apertureTravelTimeChart s :=
    ⟨⟨p.1.1.1, p.1.2.1, p.1.2.2.1⟩, ht⟩
  have hIdent : chartWeightedRate b (e p, v / m p ^ 2) = b.weightedRate (e p) (v / m p ^ 2) := by
    rw [chartWeightedRate, dite_eq_left hmem]
  exact congrArg (smooth (Real.sqrt (m p)) (p.2 - v) * ·) hIdent.symm

/-- Joint Borel measurability of the exact optical path at all input dates
and times over valid tags. -/
theorem apertureOpticalPath_measurable
    (hRate : Measurable (fun p : apertureTravelTimeChart s => b.weightedRate p.1.1 p.1.2)) :
    Measurable (fun p : (ApertureValidTag s × ℝ) × ℝ => path b p.1.1.1 p.1.2 p.2) := by
  let Z := OpticalChart s
  let e (p : Z) : ℝ := total p.1.1.1
  let m (p : Z) : ℝ := M p.1.1.1
  let base (p : Z) : ℝ := e p ^ (5 / 2 : ℝ) / m p
  let sep (p : Z) : ℝ := p.1.2 - p.2
  have he : Measurable e := (validTag_total_measurable s).comp measurable_fst.fst
  have hm : Measurable m := (apertureValidTag_mass_measurable s).comp measurable_fst.fst
  have hBase : Measurable base :=
    ((Real.continuous_rpow_const (q := 5 / 2)).measurable.comp he).div hm
  have hSep : Measurable sep := measurable_fst.snd.sub measurable_snd
  let kernel (p : Z × ℝ) : ℝ :=
    (ahead (sep p.1) (p.1.2 - p.2) - ahead (base p.1) (p.1.2 - p.2)) *
      lightSource b (total p.1.1.1.1) (prompt p.1.1.1.1) p.2
  have hv : Measurable (fun p : Z × ℝ => p.1.2 - p.2) := measurable_fst.snd.sub measurable_snd
  have hSourceArg : Measurable (fun p : Z × ℝ => (p.1.1.1, p.2)) :=
    (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd
  have hSource : Measurable (fun p : Z × ℝ =>
      lightSource b (total p.1.1.1.1) (prompt p.1.1.1.1) p.2) :=
    (apertureLightSource_measurable hRate).comp hSourceArg
  have hKernel : Measurable kernel :=
    ((opticalAhead_measurable.comp ((hSep.comp measurable_fst).prodMk hv)).sub
      (opticalAhead_measurable.comp ((hBase.comp measurable_fst).prodMk hv))).mul hSource
  exact (((he.const_mul 2).div hm).mul ((hSep.div hBase).log)).add
    (hKernel.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable

private theorem apertureOpticalPath_differentiable
    (hBound : ∀ j ≥ s.floor, ∀ c ∈ QG.Canonical.Aperture.massRange j, ∀ t ∈ Icc (0 : ℝ) 200,
      b.density c t ∈ Ioo (0.97 : ℝ) 1.01)
    (l : ApertureValidTag s) {U v : ℝ} (hp : 0 < U - v) :
    DifferentiableAt ℝ (path b l.1 U) v := by
  obtain ⟨he, _, hm, _⟩ := label_factors l.2
  obtain ⟨hn, hi, hmass, _⟩ := travel_light b l.2 (hBound l.1.1 l.2.1 (total l.1) l.2.2.1)
  exact (aperture_path_slope he hm hi hn (hmass.trans (by linarith)) hp).1

private theorem apertureOpticalLoss_measurable
    (hPath : Measurable (fun p : OpticalChart s => path b p.1.1.1 p.1.2 p.2))
    (hBound : ∀ j ≥ s.floor, ∀ c ∈ QG.Canonical.Aperture.massRange j, ∀ t ∈ Icc (0 : ℝ) 200,
      b.density c t ∈ Ioo (0.97 : ℝ) 1.01) :
    Measurable (fun p : OpticalChart s =>
      if 0 < p.1.2 - p.2 then lossRate b p.1.1.1 p.1.2 p.2 else 0) := by
  let δ (n : ℕ) : ℝ := 1 / (n + 1)
  have hδ : Tendsto δ atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall fun n => show δ n ≠ 0 by dsimp [δ]; positivity
  have hSep : MeasurableSet {p : OpticalChart s | 0 < p.1.2 - p.2} :=
    measurableSet_lt measurable_const (measurable_fst.snd.sub measurable_snd)
  refine measurable_of_tendsto_metrizable
    (f := fun n (p : OpticalChart s) => if 0 < p.1.2 - p.2 then
      -((δ n)⁻¹ • (path b p.1.1.1 p.1.2 (p.2 + δ n) - path b p.1.1.1 p.1.2 p.2)) else 0) ?_ ?_
  · intro n
    have hd := hPath.comp (measurable_fst.prodMk (measurable_snd.add_const (δ n)))
    exact Measurable.ite hSep (((hd.sub hPath).const_smul (δ n)⁻¹).neg) measurable_const
  · refine tendsto_pi_nhds.mpr fun p => ?_
    by_cases hp : 0 < p.1.2 - p.2
    · have hd := apertureOpticalPath_differentiable hBound p.1.1 hp
      simpa only [ite_eq_left hp, QG.Canonical.Aperture.lossRate, Function.comp_apply] using ((hd.hasDerivAt.tendsto_slope_zero.comp hδ).neg)
    · simp only [ite_eq_right hp]
      exact tendsto_const_nhds

private theorem apertureStep_comp_measurable {Z : Type*} [MeasurableSpace Z]
    {a b x : Z → ℝ} (ha : Measurable a) (hb : Measurable b) (hx : Measurable x) :
    Measurable (fun p => apertureStep (a p) (b p) (x p)) :=
  Real.smoothTransition.continuous.measurable.comp ((hx.sub ha).div (hb.sub ha))

private theorem opticalShut_measurable (s : Schedule) :
    Measurable (fun p : OpticalChart s => apertureShut p.1.1.1 (p.1.2 - p.2)) := by
  have hk := (validTag_K_measurable s).comp (measurable_fst.fst :
    Measurable (fun p : OpticalChart s => p.1.1))
  have hM := (apertureValidTag_mass_measurable s).comp (measurable_fst.fst :
    Measurable (fun p : OpticalChart s => p.1.1))
  have hPow := (Real.continuous_rpow_const (q := 5 / 2)).measurable.comp hM
  have hp : Measurable (fun p : OpticalChart s => p.1.2 - p.2) := measurable_fst.snd.sub measurable_snd
  exact (apertureStep_comp_measurable (hk.div_const 8) (hk.div_const 4) hp).mul
    (measurable_const.sub (apertureStep_comp_measurable (hPow.div_const 2) hPow hp))

private theorem opticalStage_measurable (s : Schedule) :
    Measurable (fun p : OpticalChart s => apertureStage p.1.1.1 (p.1.2 - p.2)) := by
  have hk := (validTag_K_measurable s).comp (measurable_fst.fst :
    Measurable (fun p : OpticalChart s => p.1.1))
  have hM := (apertureValidTag_mass_measurable s).comp (measurable_fst.fst :
    Measurable (fun p : OpticalChart s => p.1.1))
  have hPow := (Real.continuous_rpow_const (q := 5 / 2)).measurable.comp hM
  have hp : Measurable (fun p : OpticalChart s => p.1.2 - p.2) := measurable_fst.snd.sub measurable_snd
  exact (apertureStep_comp_measurable (hk.div_const 4) (hk.div_const 2) hp).mul
    (measurable_const.sub (apertureStep_comp_measurable (hPow.div_const 3) (hPow.div_const 2) hp))

private theorem opticalSwitch_measurable (s : Schedule) :
    Measurable (fun p : OpticalChart s => apertureStep 1 2 (p.1.2 / (M p.1.1.1) ^ (3 / 2 : ℝ))) := by
  have hM := (apertureValidTag_mass_measurable s).comp (measurable_fst.fst :
    Measurable (fun p : OpticalChart s => p.1.1))
  have hPow := (Real.continuous_rpow_const (q := 3 / 2)).measurable.comp hM
  exact apertureStep_comp_measurable measurable_const measurable_const (measurable_fst.snd.div hPow)

/-- Joint Borel measurability of the installed coordinate if its shutter
and switch agree with the explicit aperture laws for the same travel. -/
theorem apertureCoordinate_measurable_of_explicit
    (y : ∀ l : ApertureValidTag s, Optics b l.1)
    (hRate : Measurable (fun p : apertureTravelTimeChart s => b.weightedRate p.1.1 p.1.2))
    (hShut : ∀ l, (y l).shut = apertureShut l.1)
    (hSwitch : ∀ l, (y l).η = apertureStep 1 2) :
    Measurable (fun p : (ApertureValidTag s × ℝ) × ℝ => (y p.1.1).coordinate p.1.2 p.2) := by
  have hm : Measurable (fun p : OpticalChart s => p.2 -
      apertureShut p.1.1.1 (p.1.2 - p.2) *
      apertureStep 1 2 (p.1.2 / (M p.1.1.1) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) *
      path b p.1.1.1 p.1.2 p.2) :=
    measurable_snd.sub (((opticalShut_measurable s).mul ((opticalSwitch_measurable s).pow_const 2)).mul
      (apertureOpticalPath_measurable hRate))
  simpa only [QG.Canonical.Aperture.Optics.coordinate, hShut, hSwitch] using hm

/-- The cosine in the installed transmitted time wave. -/
def apertureOpticalAttenuation {l : Tag} (y : Optics b l) (U v : ℝ) : ℝ :=
  Real.cos (y.stage (U-v) * Real.arctan
    (y.η (U / (M l) ^ (3 / 2 : ℝ)) * Real.sqrt (lossRate b l U v)))

/-- The stage support lies at positive separation, where the original
path is differentiable. This suffices for the exact cosine multiplier. -/
theorem apertureAttenuation_measurable_of_explicit
    (y : ∀ l : ApertureValidTag s, Optics b l.1)
    (hRate : Measurable (fun p : apertureTravelTimeChart s => b.weightedRate p.1.1 p.1.2))
    (hBound : ∀ j ≥ s.floor, ∀ c ∈ QG.Canonical.Aperture.massRange j, ∀ t ∈ Icc (0 : ℝ) 200,
      b.density c t ∈ Ioo (0.97 : ℝ) 1.01)
    (hStage : ∀ l, (y l).stage = apertureStage l.1)
    (hSwitch : ∀ l, (y l).η = apertureStep 1 2) :
    Measurable (fun p : (ApertureValidTag s × ℝ) × ℝ => apertureOpticalAttenuation (y p.1.1) p.1.2 p.2) := by
  let maskedLoss (p : OpticalChart s) : ℝ :=
    if 0 < p.1.2 - p.2 then lossRate b p.1.1.1 p.1.2 p.2 else 0
  have hLoss : Measurable maskedLoss :=
    apertureOpticalLoss_measurable (apertureOpticalPath_measurable hRate) hBound
  have hArg := Real.continuous_arctan.measurable.comp ((opticalSwitch_measurable s).mul hLoss.sqrt)
  have hCos := Real.continuous_cos.measurable.comp ((opticalStage_measurable s).mul hArg)
  convert hCos using 1
  funext p
  change apertureOpticalAttenuation (y p.1.1) p.1.2 p.2 =
    Real.cos (apertureStage p.1.1.1 (p.1.2 - p.2) * Real.arctan
      (apertureStep 1 2 (p.1.2 / (M p.1.1.1) ^ (3 / 2 : ℝ)) * Real.sqrt (maskedLoss p)))
  unfold apertureOpticalAttenuation
  rw [hStage, hSwitch]
  by_cases hp : 0 < p.1.2 - p.2
  · simp only [maskedLoss, ite_eq_left hp]
  · have hs : apertureStage p.1.1.1 (p.1.2 - p.2) = 0 := by
      by_contra hn
      have hmem : p.1.2 - p.2 ∈ tsupport (y p.1.1).stage := subset_tsupport _ (by
        rw [Function.mem_support, hStage]
        exact hn)
      have hk : 0 < K p.1.1.1 := (label_factors p.1.1.2).2.2.2
      exact hp ((by positivity : 0 < K p.1.1.1 / 4).trans_le ((y p.1.1).window.2.1 hmem).1)
    rw [hs, zero_mul, zero_mul]

end QG.Scalar.Records
