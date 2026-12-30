import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureTiming
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Joint measurability of the controlled travelling density from its
reciprocal-rate inverse, with a statement for the unchanged physical law. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.Aperture (Family Travel massRange Optics lossless)
open QG.Canonical.ReleasedColumn (opticalSquare)
open QG.Scalar.Barriers

namespace QG.Scalar.Records

private abbrev Positive := ↥(Ioi (0 : ℝ))

/-- The mass and normalized time variables on which `Travel.evolution` applies. -/
def apertureTravelTimeChart (s : Schedule) : Set (ℝ × ℝ) :=
  {p | (∃ j ≥ s.floor, p.1 ∈ massRange j) ∧ p.2 ∈ Icc 0 200}

theorem measurableSet_apertureTravelTimeChart (s : Schedule) :
    MeasurableSet (apertureTravelTimeChart s) := by
  let D := ⋃ j : {j : ℕ // j ≥ s.floor}, massRange j.1
  have hD : MeasurableSet D := MeasurableSet.iUnion fun _ => measurableSet_Icc
  have he : apertureTravelTimeChart s = D ×ˢ Icc (0 : ℝ) 200 := by
    ext p
    simp [apertureTravelTimeChart, D, mem_iUnion, Subtype.exists]
  rw [he]
  exact hD.prod measurableSet_Icc

private theorem apertureTravelMass_pos {s : Schedule} (p : apertureTravelTimeChart s) : 0 < p.1.1 := by
  obtain ⟨j, _, hj⟩ := p.2.1
  exact (show 0 < 0.45 * r j by unfold r; positivity).trans_le hj.1

def apertureDensityClamp (x : ℝ) : ℝ := max 0.97 (min x 1.01)

private theorem apertureDensityClamp_mem (x : ℝ) : apertureDensityClamp x ∈ Icc (0.97 : ℝ) 1.01 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

private theorem apertureDensityClamp_eq {x : ℝ} (hx : x ∈ Icc (0.97 : ℝ) 1.01) :
    apertureDensityClamp x = x := by
  simp only [apertureDensityClamp, min_eq_left hx.2, max_eq_right hx.1]

private theorem apertureDensityClamp_continuous : Continuous apertureDensityClamp :=
  continuous_const.max (continuous_id.min continuous_const)

private theorem continuous_log_positive : Continuous (fun c : Positive => Real.log c.1) :=
  continuous_iff_continuousAt.mpr fun c =>
    (Real.continuousAt_log (show 0 < c.1 from c.2).ne').comp continuous_subtype_val.continuousAt

private theorem apertureLogParam_continuous {Y : Type*} [TopologicalSpace Y] {h : ℝ → Y}
    (hh : Continuous (fun u => h (Real.exp u))) : Continuous (fun c : Positive => h c.1) := by
  convert hh.comp continuous_log_positive using 1
  funext c
  exact (congrArg h (Real.exp_log c.2)).symm

private theorem apertureExit_jointContinuous {F : Barrier} (E : Family F) {i : Multiplet}
    (hi : validMode i.1 i.2) : Continuous (fun p : Positive × Positive =>
      frozenExit (taperedV (E.design p.1.1).ζ i) p.2.1) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  let k₀ : ℝ := p.2.1
  have hk₀ : 0 < k₀ := p.2.2
  let c := k₀ / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hck : c < k₀ := by dsimp [c]; linarith
  let D (x : ℝ) : ℝ := |untaperedV i x| / c
  have hD : Continuous D := (continuous_radialV i.1 i.2 hi).abs.div_const c
  have hInt : Integrable D := (integrable_radialV i.1 i.2 hi).abs.div_const c
  have hMajor (m s : ℝ) (hs : c ≤ s) (x : ℝ) : |taperedV (E.design m).ζ i x| ≤ D x * s :=
    (taperedV_abs_le (E.design m) i x).trans (calc
      |untaperedV i x| = D x * c := (div_mul_cancel₀ _ hc.ne').symm
      _ ≤ D x * s := mul_le_mul_of_nonneg_left hs (div_nonneg (abs_nonneg _) hc.le))
  have hk : Tendsto (fun q : Positive × Positive => q.2.1) (𝓝 p) (𝓝 k₀) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt
  refine frozenExit_tendsto (M := D) ?_
    (frozenKernel_on hk₀ (taperedV_continuous _ i hi) hD hInt (hMajor _ _ hck.le)) ?_ hk hk₀
  · filter_upwards [hk.eventually (Ioi_mem_nhds hck)] with q hq
    exact frozenKernel_on (hc.trans hq) (taperedV_continuous _ i hi) hD hInt (hMajor _ _ hq.le)
  · intro x
    have hζ : Continuous (fun m : Positive => (E.design m.1).ζ (1 - 2 / radius x)) :=
      apertureLogParam_continuous (h := fun m => (E.design m).ζ (1 - 2 / radius x))
        ((E.smooth 0).2.1.continuous.comp
        (continuous_id.prodMk continuous_const))
    exact ((hζ.comp continuous_fst).mul continuous_const).continuousAt

private abbrev RateChart := Positive × ℝ

private def apertureFrequency (p : RateChart × Positive) : ℝ :=
  apertureDensityClamp p.1.2 * p.2.1

private theorem apertureFrequency_pos (p : RateChart × Positive) : 0 < apertureFrequency p :=
  mul_pos ((by norm_num : (0 : ℝ) < 0.97).trans_le (apertureDensityClamp_mem _).1) p.2.2

private theorem apertureFrequency_measurable : Measurable apertureFrequency :=
  (apertureDensityClamp_continuous.measurable.comp measurable_fst.snd).mul
    (measurable_subtype_coe.comp measurable_snd)

private theorem apertureOpen_measurable {F : Barrier} (E : Family F) (i : Multiplet) :
    Measurable (fun p : RateChart × Positive => amplitudeOpen (E.design p.1.1.1) i p.2.1) := by
  have hσ : Continuous (fun p : Positive × Positive => (E.design p.1.1).σ p.2.1) := by
    have hArg : Continuous (fun p : Positive × Positive => (Real.log p.1.1, p.2.1)) :=
      (continuous_log_positive.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
    have h := (E.smooth 0).2.2.1.continuous.comp hArg
    convert h using 1
    funext p
    simp only [Function.comp_apply, Real.exp_log p.1.2]
  have hAngle : Continuous (fun m : Positive => (E.design m.1).angle i) :=
    apertureLogParam_continuous (h := fun m => (E.design m).angle i)
      ((E.smooth 0).2.2.2.2 i).continuous
  exact (hσ.measurable.comp (measurable_fst.fst.prodMk measurable_snd)).mul
    (Real.continuous_sin.measurable.comp (hAngle.measurable.comp measurable_fst.fst))

private def apertureRateIntegrand {F : Barrier} (E : Family F) (i : Multiplet)
    (p : RateChart × Positive) : ℝ :=
  let d := E.design p.1.1.1
  let k : ℝ := p.2.1
  let q : ℝ := apertureFrequency p
  k * (amplitudeOpen d i k ^ 2 * (‖(frozenExit (taperedV d.ζ i) q).1⁻¹‖ ^ 2 * thermal q)) /
    (2 * Real.pi)

private def apertureExitCoefficient {F : Barrier} (E : Family F) (i : Multiplet)
    (p : RateChart × Positive) : ℂ :=
  (frozenExit (taperedV (E.design p.1.1.1).ζ i) (apertureFrequency p)).1

private theorem apertureExitCoefficient_measurable {F : Barrier} (E : Family F) {i : Multiplet}
    (hi : validMode i.1 i.2) : Measurable (apertureExitCoefficient E i) := by
  let q (p : RateChart × Positive) : Positive := ⟨apertureFrequency p, apertureFrequency_pos p⟩
  have hq : Measurable q := apertureFrequency_measurable.subtype_mk
  have hArg : Measurable (fun p : RateChart × Positive => (p.1.1, q p)) :=
    measurable_fst.fst.prodMk hq
  have he : Measurable (fun p : Positive × Positive =>
      (frozenExit (taperedV (E.design p.1.1).ζ i) p.2.1).1) :=
    measurable_fst.comp (apertureExit_jointContinuous E hi).measurable
  have hComp := he.comp hArg
  exact hComp

private theorem apertureThermal_measurable : Measurable thermal := by
  have h : Measurable (fun x : ℝ => (8 * Real.pi) * x) := measurable_id.const_mul _
  exact ((Real.continuous_exp.measurable.comp h).sub_const 1).inv

private theorem apertureRateIntegrand_measurable {F : Barrier} (E : Family F) {i : Multiplet}
    (hi : validMode i.1 i.2) : Measurable (apertureRateIntegrand E i) := by
  let f (p : RateChart × Positive) : ℝ := amplitudeOpen (E.design p.1.1.1) i p.2.1
  let g (p : RateChart × Positive) : ℂ := apertureExitCoefficient E i p
  let h (p : RateChart × Positive) : ℝ := thermal (apertureFrequency p)
  have hf : Measurable f := apertureOpen_measurable E i
  have hg : Measurable g := apertureExitCoefficient_measurable E hi
  have hh : Measurable h := apertureThermal_measurable.comp apertureFrequency_measurable
  have hk : Measurable (fun p : RateChart × Positive => p.2.1) := measurable_subtype_coe.comp measurable_snd
  change Measurable (fun p : RateChart × Positive =>
    p.2.1 * (f p ^ (2 : ℕ) * (‖(g p)⁻¹‖ ^ (2 : ℕ) * h p)) / (2 * Real.pi))
  exact (hk.mul ((hf.pow_const (2 : ℕ)).mul ((hg.inv.norm.pow_const (2 : ℕ)).mul hh))).div_const _

private def positiveVolume : Measure Positive := (volume : Measure ℝ).comap Subtype.val

private theorem positiveVolume_sigmaFinite : SigmaFinite positiveVolume :=
  SigmaFinite.of_map positiveVolume measurable_subtype_coe.aemeasurable (by
    change SigmaFinite (((volume : Measure ℝ).comap (Subtype.val : Positive → ℝ)).map Subtype.val)
    rw [map_comap_subtype_coe measurableSet_Ioi]
    infer_instance)

private def apertureRateTerm {F : Barrier} (E : Family F) (i : Multiplet) (p : RateChart) : ℝ :=
  if validMode i.1 i.2 then (multiplicity i : ℝ) * (∫ k, apertureRateIntegrand E i (p,k) ∂positiveVolume)
  else 0

private theorem apertureRateTerm_measurable {F : Barrier} (E : Family F) (i : Multiplet) :
    Measurable (apertureRateTerm E i) := by
  let _ : SigmaFinite positiveVolume := positiveVolume_sigmaFinite
  change Measurable (fun p => apertureRateTerm E i p)
  by_cases hi : validMode i.1 i.2
  · simpa only [apertureRateTerm, ite_eq_left hi] using
      ((apertureRateIntegrand_measurable E hi).stronglyMeasurable.integral_prod_right'
        (ν := positiveVolume)).measurable.const_mul (multiplicity i : ℝ)
  · simpa only [apertureRateTerm, ite_eq_right hi] using
      (measurable_const : Measurable (fun _ : RateChart => (0 : ℝ)))

private theorem apertureRateTerm_present {F : Barrier} (E : Family F) (p : RateChart)
    {i : Multiplet} (hi : i ∈ (E.design p.1.1).list) :
    (multiplicity i : ℝ) * (∫ k in Ioi (0 : ℝ),
      k * transmitted (E.design p.1.1) (apertureDensityClamp p.2) i k / (2 * Real.pi)) =
    apertureRateTerm E i p := by
  rw [apertureRateTerm, ite_eq_left ((E.design p.1.1).valid i hi)]
  congr 1
  unfold positiveVolume
  rw [← integral_subtype_comap measurableSet_Ioi]
  congr 1
  funext k
  have hExit : (frozenExit (taperedV (E.design p.1.1).ζ i) (apertureFrequency (p, k))).1 =
      (E.design p.1.1).A i (apertureFrequency (p, k)) :=
    congrArg Prod.fst (taper_exit (E.design p.1.1) hi (apertureFrequency_pos (p, k)))
  change (k : ℝ) * (amplitudeOpen (E.design p.1.1) i k ^ 2 *
      (‖((E.design p.1.1).A i (apertureFrequency (p, k)))⁻¹‖ ^ 2 *
        thermal (apertureFrequency (p, k)))) / (2 * Real.pi) = _
  rw [← hExit]
  rfl

private theorem apertureRateTerm_absent {F : Barrier} (E : Family F) (p : RateChart)
    {i : Multiplet} (hi : i ∉ (E.design p.1.1).list) : apertureRateTerm E i p = 0 := by
  by_cases hv : validMode i.1 i.2
  · have hang := ((E.design p.1.1).opening.2.2.2.2.2.2 i).2 hi
    have hIntegrand (k : Positive) : apertureRateIntegrand E i (p, k) = 0 := by
      unfold apertureRateIntegrand amplitudeOpen
      dsimp only [Prod.fst, Prod.snd]
      rw [hang, Real.sin_zero, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
        zero_mul, mul_zero, zero_div]
    rw [apertureRateTerm, ite_eq_left hv]
    simp only [hIntegrand, integral_zero, mul_zero]
  · exact ite_eq_right hv

/-- The exact aperture rate has joint Borel dependence at positive mass
and clamped density. The taper's scattering coefficient uses the unique
frozen Volterra exit wherever its angular mode is admitted. -/
theorem apertureAccepted_measurable {F : Barrier} (E : Family F) :
    Measurable (fun p : Positive × ℝ => accepted (E.design p.1.1) (apertureDensityClamp p.2)) := by
  let countSpecies : Species → ℕ := fun s => match s with | .scalar => 0 | .odd => 1 | .polar => 2
  let : Countable Species := Function.Injective.countable (f := countSpecies)
    (fun {s t} h => by cases s <;> cases t <;> simp_all [countSpecies])
  have hEq (p : RateChart) :
      accepted (E.design p.1.1) (apertureDensityClamp p.2) = ∑' i, apertureRateTerm E i p := by
    rw [tsum_eq_sum (s := (E.design p.1.1).list) (fun i hi => apertureRateTerm_absent E p hi)]
    exact Finset.sum_congr rfl fun _ hi => apertureRateTerm_present E p hi
  simpa only [hEq] using Measurable.tsum (apertureRateTerm_measurable E)

private def reciprocalClock {F : Barrier} (E : Family F) (c x : ℝ) : ℝ :=
  ∫ y in x..1, (accepted (E.design c) (apertureDensityClamp y))⁻¹

private theorem reciprocalClock_measurable {F : Barrier} {E : Family F}
    (hRate : Measurable (fun p : Positive × ℝ => accepted (E.design p.1.1) (apertureDensityClamp p.2)))
    (x : ℝ) : Measurable (fun c : Positive => reciprocalClock E c.1 x) := by
  let k (p : Positive × ℝ) := (accepted (E.design p.1.1) (apertureDensityClamp p.2))⁻¹
  have hk : Measurable k := hRate.inv
  have hlo := (hk.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Ioc x 1))).measurable
  have hhi := (hk.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Ioc 1 x))).measurable
  exact hlo.sub hhi

private theorem reciprocalClock_deriv {F : Barrier} (E : Family F) {c : ℝ}
    (hPos : ∀ y ∈ Icc (0.97 : ℝ) 1.01, 0 < accepted (E.design c) y) (x : ℝ) :
    HasDerivAt (reciprocalClock E c) (-(accepted (E.design c) (apertureDensityClamp x))⁻¹) x := by
  have hA : Continuous (fun y => accepted (E.design c) (apertureDensityClamp y)) :=
    (accepted_continuous _).comp_continuous apertureDensityClamp_continuous
      (fun y => (by norm_num : (0:ℝ) < 0.97).trans_le (apertureDensityClamp_mem y).1)
  have hk := hA.inv₀ (fun y => (hPos (apertureDensityClamp y) (apertureDensityClamp_mem y)).ne')
  exact intervalIntegral.integral_hasDerivAt_left (hk.intervalIntegrable x 1)
    (hk.stronglyMeasurableAtFilter volume (𝓝 x)) hk.continuousAt

private theorem reciprocalClock_density {F : Barrier} {E : Family F} {s : Schedule}
    (b : Travel E s) {j : ℕ} (hj : s.floor ≤ j) {c y : ℝ} (hc : c ∈ massRange j)
    (hy : y ∈ Icc 0 200)
    (hPos : ∀ x ∈ Icc (0.97 : ℝ) 1.01, 0 < accepted (E.design c) x)
    (hBound : ∀ t ∈ Icc (0 : ℝ) 200, b.density c t ∈ Icc (0.97 : ℝ) 1.01) :
    reciprocalClock E c (b.density c y) = y := by
  obtain ⟨hStart, hODE⟩ := b.evolution j hj c hc
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 200) :
      HasDerivAt (reciprocalClock E c ∘ b.density c) 1 t := by
    have hComp := (reciprocalClock_deriv E hPos (b.density c t)).comp t (hODE t ht)
    rw [apertureDensityClamp_eq (hBound t ht), neg_mul_neg,
      inv_mul_cancel₀ (hPos _ (hBound t ht)).ne'] at hComp
    exact hComp
  have hInt : (∫ _ in (0 : ℝ)..y, (1 : ℝ)) =
      reciprocalClock E c (b.density c y) - reciprocalClock E c (b.density c 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hd t (by
        rw [uIcc_of_le hy.1] at ht
        exact ⟨ht.1, ht.2.trans hy.2⟩)) intervalIntegrable_const
  rw [hStart, show reciprocalClock E c 1 = 0 from intervalIntegral.integral_same, sub_zero] at hInt
  simpa using hInt.symm

private theorem apertureTravel_density_lt_iff {F : Barrier} {E : Family F} {s : Schedule}
    (b : Travel E s) {j : ℕ} (hj : s.floor ≤ j) {c t : ℝ} (hc : c ∈ massRange j)
    (ht : t ∈ Icc 0 200) (q : ℝ) (hr : statRate (E.design c) ∈ Ioo (0 : ℝ) 0.0001)
    (ha : discrepancy (E.design c) (0.0001 * statRate (E.design c)))
    (hBound : ∀ y ∈ Icc (0 : ℝ) 200, b.density c y ∈ Icc (0.97 : ℝ) 1.01) :
    b.density c t < q ↔ reciprocalClock E c q < t := by
  have hPos (x : ℝ) (hx : x ∈ Icc (0.97 : ℝ) 1.01) :
      0 < accepted (E.design c) x := (aperture_rate_bounds _ hr ha hx).1
  have hAnti : StrictAnti (reciprocalClock E c) := strictAnti_of_deriv_neg fun x => by
    rw [(reciprocalClock_deriv E hPos x).deriv]
    exact neg_neg_of_pos (inv_pos.mpr (hPos _ (apertureDensityClamp_mem x)))
  calc
    b.density c t < q ↔ reciprocalClock E c q < reciprocalClock E c (b.density c t) :=
      ⟨fun hh => hAnti hh, fun hh => lt_of_not_ge fun hq => (not_lt_of_ge (hAnti.antitone hq)) hh⟩
    _ ↔ reciprocalClock E c q < t := by rw [reciprocalClock_density b hj hc ht hPos hBound]

private theorem measurable_of_clock_sublevel {Z : Type*} [MeasurableSpace Z]
    (density time : Z → ℝ) (clock : ℝ → Z → ℝ) (hTime : Measurable time)
    (hClock : ∀ q, Measurable (clock q)) (hSub : ∀ z q, density z < q ↔ clock q z < time z) :
    Measurable density := by
  refine measurable_of_Iio fun q => ?_
  have hEq : density ⁻¹' Iio q = {p | clock q p < time p} := Set.ext fun p => hSub p q
  rw [hEq]
  exact measurableSet_lt (hClock q) hTime

/-- The exact travel density is jointly Borel on the covered mass and time
chart under the aperture rate and density bounds. The pointwise selection
used by the existing travel existence proof is immaterial. -/
private theorem apertureTravel_density_from_rate {F : Barrier} {E : Family F} {s : Schedule}
    (b : Travel E s)
    (hRate : Measurable (fun p : Positive × ℝ => accepted (E.design p.1.1) (apertureDensityClamp p.2)))
    (hReady : ∀ j ≥ s.floor, ∀ c ∈ massRange j,
      statRate (E.design c) ∈ Ioo (0 : ℝ) 0.0001 ∧
      discrepancy (E.design c) (0.0001 * statRate (E.design c)))
    (hBound : ∀ j ≥ s.floor, ∀ c ∈ massRange j, ∀ y ∈ Icc (0 : ℝ) 200,
      b.density c y ∈ Icc (0.97 : ℝ) 1.01) :
    Measurable (fun p : apertureTravelTimeChart s => b.density p.1.1 p.1.2) := by
  let mass (p : apertureTravelTimeChart s) : Positive := ⟨p.1.1, apertureTravelMass_pos p⟩
  let clock (q : ℝ) (p : apertureTravelTimeChart s) : ℝ := reciprocalClock E (mass p).1 q
  let density (p : apertureTravelTimeChart s) : ℝ := b.density p.1.1 p.1.2
  let time (p : apertureTravelTimeChart s) : ℝ := p.1.2
  have hMass : Measurable mass := (measurable_fst.comp measurable_subtype_coe).subtype_mk
  have hTime : Measurable time := measurable_snd.comp measurable_subtype_coe
  have hClock (q : ℝ) : Measurable (clock q) :=
    (reciprocalClock_measurable (E := E) hRate q).comp hMass
  have hSub (p : apertureTravelTimeChart s) (q : ℝ) : density p < q ↔ clock q p < time p := by
    obtain ⟨⟨j, hj, hc⟩, ht⟩ := p.2
    obtain ⟨hr, ha⟩ := hReady j hj p.1.1 hc
    exact apertureTravel_density_lt_iff (E := E) b hj hc ht q hr ha (hBound j hj p.1.1 hc)
  exact measurable_of_clock_sublevel density time clock hTime hClock hSub

/-- With the jointly Borel aperture rate, the physical travel density
is jointly Borel on the covered mass and normalized time chart. -/
theorem apertureTravel_density_measurable_on_chart {F : Barrier} {E : Family F} {s : Schedule}
    (b : Travel E s)
    (hReady : ∀ j ≥ s.floor, ∀ c ∈ massRange j,
      statRate (E.design c) ∈ Ioo (0 : ℝ) 0.0001 ∧
      discrepancy (E.design c) (0.0001 * statRate (E.design c)))
    (hBound : ∀ j ≥ s.floor, ∀ c ∈ massRange j, ∀ y ∈ Icc (0 : ℝ) 200,
      b.density c y ∈ Icc (0.97 : ℝ) 1.01) :
    Measurable (fun p : apertureTravelTimeChart s => b.density p.1.1 p.1.2) :=
  apertureTravel_density_from_rate b (apertureAccepted_measurable E) hReady hBound

/-- The weighted rate on the physical travel interval, including the
inactive part of the dyadic partition, is jointly Borel. -/
theorem apertureTravel_weightedRate_measurable {F : Barrier} {E : Family F} {s : Schedule}
    (b : Travel E s)
    (hReady : ∀ j ≥ s.floor, ∀ c ∈ massRange j,
      statRate (E.design c) ∈ Ioo (0 : ℝ) 0.0001 ∧
      discrepancy (E.design c) (0.0001 * statRate (E.design c)))
    (hBound : ∀ j ≥ s.floor, ∀ c ∈ massRange j, ∀ y ∈ Icc (0 : ℝ) 200,
      b.density c y ∈ Icc (0.97 : ℝ) 1.01) :
    Measurable (fun p : apertureTravelTimeChart s => b.weightedRate p.1.1 p.1.2) := by
  let mass (p : apertureTravelTimeChart s) : Positive := ⟨p.1.1, apertureTravelMass_pos p⟩
  have hMass : Measurable mass := (measurable_fst.comp measurable_subtype_coe).subtype_mk
  have hLow : Measurable (fun p : apertureTravelTimeChart s => 1 - s.lowχ p.1.1 ^ 2) :=
    measurable_const.sub (((s.inactive.2.1 0).continuous.measurable.comp
      (measurable_fst.comp measurable_subtype_coe)).pow_const 2)
  have hRate := (apertureAccepted_measurable E).comp
    (hMass.prodMk (apertureTravel_density_measurable_on_chart b hReady hBound))
  convert hLow.mul hRate using 1
  funext p
  obtain ⟨⟨j, hj, hc⟩, ht⟩ := p.2
  rw [travel_weight b (apertureTravelMass_pos p)]
  change _ = _ * accepted (E.design p.1.1) (apertureDensityClamp (b.density p.1.1 p.1.2))
  rw [apertureDensityClamp_eq (hBound j hj p.1.1 hc p.1.2 ht)]

/-- The original explicit timing construction supplies a jointly Borel
density on the covered mass and time chart on the same schedule. -/
theorem aperture_travel_explicit_timing_measurable {F : Barrier} (E : Family F) :
    ∃ n : ℕ, ∀ s : Schedule, n ≤ s.floor → ∃ b : Travel E s,
      Measurable (fun p : apertureTravelTimeChart s => b.density p.1.1 p.1.2) ∧
      (∀ j ≥ s.floor, ∀ c ∈ massRange j, ∀ y ∈ Icc (0:ℝ) 200,
        b.density c y ∈ Ioo (0.97:ℝ) 1.01) ∧
      ∀ l, QG.Canonical.BH.valid s l → ∃ y : Optics b l,
        y.shut = apertureShut l ∧ y.stage = apertureStage l ∧ y.η = apertureStep 1 2 ∧
        (∀ U v, 0 < deriv (y.coordinate U) v) ∧ lossless y ∧ ∀ u, opticalSquare y u := by
  obtain ⟨n, hn⟩ := aperture_travel_explicit_timing E
  obtain ⟨m, hm⟩ := eventually_atTop.mp (aperture_rate_ready E)
  refine ⟨max n m, fun s hs => ?_⟩
  obtain ⟨b, hb, ho⟩ := hn s ((le_max_left n m).trans hs)
  refine ⟨b, apertureTravel_density_measurable_on_chart b ?_ ?_, hb, ho⟩
  · exact fun j hj => hm j ((le_max_right n m).trans (hs.trans hj))
  · exact fun j hj c hc t ht => Ioo_subset_Icc_self (hb j hj c hc t ht)

end QG.Scalar.Records
