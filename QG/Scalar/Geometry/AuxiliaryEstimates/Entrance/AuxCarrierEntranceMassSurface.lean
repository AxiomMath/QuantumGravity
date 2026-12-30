import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceFluxCoefficient
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceMass

/-! The physical mass flux follows from a convergent rescaled current. -/

noncomputable section
open Filter MeasureTheory Matrix QG.ScalarModel QG.Canonical QG.Geometry
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open QG.Scalar.Geometry.ADM QG.Geometry.SpatialSimilarity
open private CylinderInitialSlice.entrance_regular_constraints entrance_metric_partial_memLp from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceCharge
open private falls_of_norm_le_weight metricEntries from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceFluxCoefficient

set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

private theorem sqrt_one_add_lp (u : Function3) (hu : ContDiff ℝ 1 u)
    (hu₆ : MemLp u 6 volume) (hud : ∀ i, MemLp (partialD u i) 2 volume)
    (hsmall : ∀ x, ‖u x‖ ≤ 1 / 2) :
    let b : Function3 := fun x => Real.sqrt (1 + u x)
    ContDiff ℝ 1 b ∧ (∀ x, (1 : ℝ) / 2 ≤ b x ∧ ‖b x‖ ≤ 2) ∧
      MemLp (fun x => b x - 1) 6 volume ∧ (∀ i, MemLp (partialD b i) 2 volume) := by
  let s : Function3 := fun x => 1 + u x
  let b : Function3 := fun x => Real.sqrt (s x)
  have hs : ContDiff ℝ 1 s := contDiff_const.add hu
  have hsl (x : Space3) : 1 / 2 ≤ s x := by
    simpa only [s] using (show (1 : ℝ) / 2 ≤ 1 + u x by
      linarith [(abs_le.mp (hsmall x)).1])
  have hsu (x : Space3) : s x ≤ 3 / 2 := by
    simpa only [s] using (show 1 + u x ≤ (3 : ℝ) / 2 by
      linarith [(abs_le.mp (hsmall x)).2])
  have hp (x : Space3) : 0 < s x := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hsl x)
  have hb : ContDiff ℝ 1 b := hs.sqrt (fun x => (hp x).ne')
  have hbl (x : Space3) : 1 / 2 ≤ b x := Real.le_sqrt_of_sq_le (by linarith [hsl x])
  refine ⟨hb, fun x => ⟨hbl x, ?_⟩, ?_, ?_⟩
  · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff]
    exact ⟨by norm_num, (hsu x).trans (by norm_num)⟩
  · apply hu₆.mono ((hb.continuous.sub continuous_const).aestronglyMeasurable)
    filter_upwards with x
    have hprod : (b x - 1) * (b x + 1) = u x := by
      have hsq : b x ^ 2 = 1 + u x := Real.sq_sqrt (hp x).le
      linarith only [hsq, show (b x - 1) * (b x + 1) = b x ^ 2 - 1 by ring]
    rw [← hprod, norm_mul]
    exact le_mul_of_one_le_right (norm_nonneg _) (by
      rw [Real.norm_of_nonneg (by linarith [hbl x])]
      linarith [hbl x])
  · intro i
    apply (hud i).mono ((partialD_continuous hb i).aestronglyMeasurable)
    filter_upwards with x
    have he : partialD b i x = partialD u i x / (2 * b x) := by
      have hd := (Real.hasDerivAt_sqrt (hp x).ne').hasFDerivAt.comp x
        ((hu.differentiable one_ne_zero x).hasFDerivAt.const_add 1)
      change fderiv ℝ ((fun x : ℝ => Real.sqrt x) ∘ s) x (axis i) = _
      rw [hd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul, partialD, b, div_eq_mul_inv, one_mul]
    have hn : ‖2 * b x‖ = 2 * b x := Real.norm_of_nonneg (by linarith [hbl x])
    rw [he, norm_div, hn]
    exact div_le_self (norm_nonneg _) (by linarith [hbl x])

private theorem falls_memLp_two {f : Function3} (hf : Falls 10 f) (hc : Continuous f) :
    MemLp f 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  simp only [Real.norm_eq_abs, sq_abs]
  simpa only [pow_two] using (hf.mul hf).integrable (by decide)

private theorem admVector_memLp_two {H : Metric3} (hm : MatSmooth 1 H)
    (hD : ∀ k i j, MemLp (entryD H k i j) 2 volume) (i : Axis) :
    MemLp (admVector H i) 2 volume := by
  have he : admVector H i =
      fun x => (∑ j, entryD H j i j x) - ∑ j, entryD H i j j x := by
    funext x
    rw [admVector, partialD_sum _ (f := fun j y => H y j j)
      (fun j _ => hm.differentiable le_rfl j j x)]
    rfl
  rw [he]
  exact (memLp_finsetSum Finset.univ fun j _ => hD j i j).sub
    (memLp_finsetSum Finset.univ fun j _ => hD i j j)

private theorem flux_memLp_two_of_rescaled {H : Metric3} {b : Function3}
    (hm : MatSmooth 2 H) (hp : ∀ x, 0 < (H x).det)
    (hb : ContDiff ℝ 1 b) (hbl : ∀ x, 1 / 2 ≤ b x)
    (hD : ∀ k i j, MemLp (entryD H k i j) 2 volume)
    (hEnd : ∀ i, Falls 10 (fun x => b x * Energy.flux H i x - admVector H i x))
    (i : Axis) : MemLp (Energy.flux H i) 2 volume := by
  have hF := Energy.flux_current hm hp
  have hA : Current (admVector H) := fun i =>
    (ContDiff.sum fun j _ => partialD_smooth (m := 1) (hm i j) j).sub
      (partialD_smooth (m := 1) (ContDiff.sum fun j _ => hm j j) i)
  have hRest : Continuous (fun x => b x * Energy.flux H i x - admVector H i x) :=
    (hb.continuous.mul (hF i).continuous).sub (hA i).continuous
  have hW : MemLp (fun x => b x * Energy.flux H i x) 2 volume := by
    have hR := (falls_memLp_two (hEnd i) hRest).add (admVector_memLp_two (hm.of_le (by decide)) hD i)
    have he : (fun x => b x * Energy.flux H i x - admVector H i x) + admVector H i =
        (fun x => b x * Energy.flux H i x) := by
      funext x
      exact sub_add_cancel _ _
    rwa [he] at hR
  apply (hW.const_mul (2 : ℝ)).mono (hF i).continuous.aestronglyMeasurable
  exact .of_forall fun x => by
    have hn : ‖b x‖ = b x := Real.norm_of_nonneg (by linarith [hbl x])
    change ‖Energy.flux H i x‖ ≤ ‖(2 : ℝ) * (b x * Energy.flux H i x)‖
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hn, ← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [hbl x])

/-- For a small entrance metric, bounded first jets and rapid decay of
the free metric displacement suffice for the actual coordinate ADM limit. -/
theorem exists_entrance_mass_surface_limit :
    ∃ r > (0 : ℝ), ∀ {c : Constants} {a : Aux} {y : Amp} {Z : Development}
      (_h : CylinderInitialSlice c a y Z),
      let H := (Energy.data y).metric c (Energy.potentials a)
      (∀ x, ‖a.1.1 x‖ ≤ 1 / 2) →
      (∀ x, ‖a.1.1 x‖ < r) →
      (∀ x, ‖metricEntries (H x) - (fun i j => kr i j)‖ < r) →
      (∀ i j, Falls 10 (position y (tt i j))) →
      (∀ k i j, Falls 0 (entryD H k i j)) →
      Tendsto (fun r => surfaceFlux (admVector (Lab.sliceMetric Z (-1))) r / c.gamma) atTop
        (𝓝 (∫ x, Energy.bulk c (Energy.data y) (Energy.potentials a) x)) := by
  obtain ⟨r,hr,hFall⟩ := exists_rescaledFlux_falls_of_conformal (d := 10)
  refine ⟨r,hr,?_⟩
  intro c a y Z h H hus hur hHr hQ hD
  let s : Function3 := fun x => 1 + a.1.1 x
  let b : Function3 := fun x => Real.sqrt (s x)
  have hReg := h.regular _ (auxiliarySlot_mem a (false,none))
  have hu : ContDiff ℝ 1 a.1.1 := hReg.1.of_le (by decide)
  have hs : ContDiff ℝ 1 s := contDiff_const.add hu
  have hspos (x : Space3) : 0 < s x := by
    change 0 < 1 + a.1.1 x
    linarith [(abs_le.mp (hus x)).1]
  obtain ⟨hb,hbl,hb₆,hdb⟩ := sqrt_one_add_lp a.1.1 hu hReg.2.2.2 hReg.2.2.1 hus
  obtain ⟨hR,_⟩ := CylinderInitialSlice.entrance_regular_constraints h
  have hmat (x : Space3) : 0 < (H x).det := (hR.positive x).det_pos
  have hsym (x : Space3) : (H x).IsSymm := isHermitian_iff_isSymm.mp (hR.positive x).1
  have hbs : Falls 0 b := falls_of_norm_le_weight hb.continuous (fun x => by simpa using (hbl x).2)
  have hsr (x : Space3) : ‖metricEntries (s x • (1 : Mat3)) - (fun i j => kr i j)‖ < r := by
    have hle : ‖metricEntries (s x • (1 : Mat3)) - (fun i j => kr i j)‖ ≤ ‖a.1.1 x‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
      change ‖(1 + a.1.1 x) * kr i j - kr i j‖ ≤ _
      by_cases hij : i = j <;> simp [kr, hij]
    exact hle.trans_lt (hur x)
  have hQ' (i j : Axis) : Falls 10 (fun x => H x i j - (s x • (1 : Mat3)) i j) := by
    have he : (fun x => H x i j - (s x • (1 : Mat3)) i j) =
        fun x => c.kappa * position y (tt i j) x := by
      funext x
      change (1 + a.1.1 x) * kr i j + c.kappa * position y (tt i j) x -
        (1 + a.1.1 x) * kr i j = _
      ring
    rw [he]
    exact (hQ i j).scale _
  have hG (k i j : Axis) : Falls 0 (flatGamma H k i j) := by
    have he : flatGamma H k i j =
        fun x => (2 : ℝ)⁻¹ * (entryD H i k j x + entryD H j k i x - entryD H k i j x) := by
      funext x
      simp only [flatGamma, div_eq_mul_inv, mul_comm]
    rw [he]
    exact ((hD i k j).add (hD j k i) |>.sub (hD k i j)).scale (2⁻¹ : ℝ)
  have hEnd := hFall (hR.metric.of_le (by decide)) hsym hmat hs.continuous hspos hbs hHr hsr hQ' hG
  have hF₂ := flux_memLp_two_of_rescaled hR.metric hmat hb (fun x => (hbl x).1)
    (fun k i j => entrance_metric_partial_memLp h i j k) hEnd
  apply h.energy_surface_limit_of_rescaledFlux hb (fun x => (hbl x).2) hb₆ hdb
  · rwa [h.canonicalSlices.1]
  · rwa [h.canonicalSlices.1]

private theorem evalMode_norm_le_of_price {s : ℕ} {Q t : ℝ} {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) {T : ℝ≥0∞} (hT : T < ∞) (hPrice : modeSourceNorm s 1 f ≤ T)
    (x : Space3) : ‖evalMode Q f t x‖ ≤ (‖(auxFourierNormalization : ℂ)‖ₑ * T).toReal := by
  have h := (evalMode_enorm_le Q t x (fun l => (hf l).aestronglyMeasurable)).trans
    (mul_le_mul_right hPrice _)
  have hh := ENNReal.toReal_mono (ENNReal.mul_lt_top enorm_lt_top hT).ne h
  simpa only [toReal_enorm] using hh

private theorem initialCarrier_metric_offset_bound {c : Constants} {B L S Q : ℝ}
    {u : CarrierData} (hu : CarrierInput S Q B u) (hB : 0 ≤ B) (hL : 0 ≤ L)
    {z : AuxiliaryModeGraph Q} (hz : z ∈ RealAuxiliaryModeGraph 45 Q)
    (hzPrice : ‖z‖ ≤ L * weakScale S ^ 2)
    (E : CarrierEntranceSlice c Q u (reconstructedAux Q (fun j => graphDensity 45 (z j))))
    (t : ℝ) (x : Space3) (i j : Axis) :
    let a := reconstructedAux Q (fun k => graphDensity 45 (z k)) t
    let V := freeCarrierConstant c * ENNReal.ofReal B + affineValueConstant * ENNReal.ofReal L
    ‖(baseDensityValues c (E.amplitude t) a x).metric i j - kr i j‖ ≤
      (‖(auxFourierNormalization : ℂ)‖ₑ * V).toReal * weakScale S ^ 2 := by
  dsimp only
  let a := reconstructedAux Q (fun k => graphDensity 45 (z k)) t
  let V := freeCarrierConstant c * ENNReal.ofReal B + affineValueConstant * ENNReal.ofReal L
  let v : ValueIndex := .inl (i,j)
  let f := affineCarrierValues 45 (carrierFreeValues c u) z v
  have hV : V < ∞ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top affineValueConstant_lt_top ENNReal.ofReal_lt_top⟩
  have hp : modeSourceNorm 45 1 f ≤ V * ENNReal.ofReal (weakScale S ^ 2) := by
    apply (affineCarrierValues_bound z v).trans
    have hFree := (CarrierInput_freeBudgets (s := 45) le_rfl c hu).1 v
    have hz' : ‖z‖ₑ ≤ ENNReal.ofReal (L * weakScale S ^ 2) := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hzPrice
    simp only [V, add_mul, mul_assoc, ← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_mul hL]
    exact add_le_add hFree (mul_le_mul_right hz' _)
  have hm := affineCarrierValues_measurable (s := 45) (carrierFreeValues_measurable c u) z v
  have he := (evalMode_initialCarrier_affineSource (by decide : 1 ≤ 45) le_rfl c hu hz t
    (E.slice t).smooth (E.data t) x).1 v
  change evalMode Q f t x = (((baseDensityValues c (E.amplitude t) a x).metric i j - kr i j : ℝ) : ℂ)
    at he
  have hh := evalMode_norm_le_of_price (Q := Q) (t := t) hm (ENNReal.mul_lt_top hV ENNReal.ofReal_lt_top) hp x
  rwa [he, Complex.norm_real, ← mul_assoc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at hh

private theorem initialCarrier_conformal_offset_bound {L S Q : ℝ} (hL : 0 ≤ L)
    {z : AuxiliaryModeGraph Q} (hz : ‖z‖ ≤ L * weakScale S ^ 2) (t : ℝ) (x : Space3) :
    let a := reconstructedAux Q (fun k => graphDensity 45 (z k)) t
    ‖a.1.1 x‖ ≤ (‖(auxFourierNormalization : ℂ)‖ₑ * (7 * ENNReal.ofReal L)).toReal * weakScale S ^ 2 := by
  dsimp only
  let j : AuxiliarySlot := (false,none)
  let f := graphDensity 45 (z j)
  have hPrice : modeSourceNorm 45 1 f ≤ (7 * ENNReal.ofReal L) * ENNReal.ofReal (weakScale S ^ 2) := by
    refine (affineAuxJetMode_norm_le 45 z (.inl j)).trans ?_
    rw [mul_assoc, ← ENNReal.ofReal_mul hL, ← ofReal_norm]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hz) _
  have h := evalMode_norm_le_of_price (Q := Q) (t := t) (graphDensity_measurable 45 (z j))
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)
      ENNReal.ofReal_lt_top) hPrice x
  rw [← mul_assoc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at h
  have he := reconstructedAux_slot_evalMode Q t (fun k => graphDensity 45 (z k)) j x
  change (reconstructedAux Q (fun k => graphDensity 45 (z k)) t).1.1 x =
    (evalMode Q f t x).re at he
  rw [he, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans h

private theorem initialCarrier_metric_rate_falls {c : Constants} {S Q B : ℝ} {u : CarrierData}
    (hu : CarrierInput S Q B u) {z : AuxiliaryModeGraph Q} (hz : z ∈ RealAuxiliaryModeGraph 45 Q)
    (E : CarrierEntranceSlice c Q u (reconstructedAux Q (fun j => graphDensity 45 (z j))))
    (t : ℝ) (k i j : Axis) :
    let a := reconstructedAux Q (fun l => graphDensity 45 (z l)) t
    Falls 0 (entryD ((Energy.data (E.amplitude t)).metric c (Energy.potentials a)) k i j) := by
  dsimp only
  let v : RateIndex := .inl (k,i,j)
  let f := affineCarrierRates 45 (carrierFreeRates c Q u) z v
  let T := freeCarrierConstant c * ENNReal.ofReal (B * weakScale S) + affineRateConstant * ‖z‖ₑ
  have hT : T < ∞ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top affineRateConstant_lt_top enorm_lt_top⟩
  have hPrice : modeSourceNorm 45 1 f ≤ T :=
    (affineCarrierRates_bound z v (Or.inl rfl)).trans
      (add_le_add ((CarrierInput_freeBudgets (s := 45) le_rfl c hu).2.1 v) le_rfl)
  have hMeas := affineCarrierRates_measurable (s := 45) (carrierFreeRates_measurable c Q u) z v
  obtain ⟨hR,_⟩ := CylinderInitialSlice.entrance_regular_constraints (E.slice t)
  refine falls_of_norm_le_weight (K := (‖(auxFourierNormalization : ℂ)‖ₑ * T).toReal) (partialD_continuous ((hR.metric i j).of_le (by decide)) k) fun x => ?_
  have h := evalMode_norm_le_of_price (Q := Q) (t := t) hMeas hT hPrice x
  rw [(evalMode_initialCarrier_affineSource (by decide : 1 ≤ 45) le_rfl c hu hz t
    (E.slice t).smooth (E.data t) x).2 v, Complex.norm_real] at h
  change ‖entryD ((Energy.data (E.amplitude t)).metric c
    (Energy.potentials (reconstructedAux Q (fun k => graphDensity 45 (z k)) t))) k i j x‖ ≤ _ at h
  simpa only [weight_zero, mul_one] using h

/-- At large scale the actual entrance ADM sphere mass exists on the
original periodic Newton graph, uniformly as to the choice of carrier. -/
theorem eventually_CarrierEntranceSlice_mass_surface_limit (c : Constants) {B L : ℝ}
    (hB : 0 ≤ B) (hL : 0 ≤ L) :
    ∀ᶠ S in atTop, ∀ {Q : ℝ} {u : CarrierData}, CarrierInput S Q B u →
      ∀ {z : AuxiliaryModeGraph Q}, z ∈ RealAuxiliaryModeGraph 45 Q →
      ‖z‖ ≤ L * weakScale S ^ 2 →
      ∀ (E : CarrierEntranceSlice c Q u (reconstructedAux Q (fun j => graphDensity 45 (z j)))) (t : ℝ),
      let a := reconstructedAux Q (fun j => graphDensity 45 (z j)) t
      Tendsto (fun r => surfaceFlux (admVector (Lab.sliceMetric (E.development t) (-1))) r / c.gamma) atTop
        (𝓝 (∫ x, Energy.bulk c (Energy.data (E.amplitude t)) (Energy.potentials a) x)) := by
  obtain ⟨r,hr,hMass⟩ := exists_entrance_mass_surface_limit
  let V := freeCarrierConstant c * ENNReal.ofReal B + affineValueConstant * ENNReal.ofReal L
  let K := (‖(auxFourierNormalization : ℂ)‖ₑ * V).toReal
  let J := (‖(auxFourierNormalization : ℂ)‖ₑ * (7 * ENNReal.ofReal L)).toReal
  have hlim (C : ℝ) : Tendsto (fun S => C * weakScale S ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
      (weakScale_tendsto_zero.pow 2).const_mul C
  filter_upwards [(hlim K).eventually_lt_const hr, (hlim J).eventually_lt_const hr,
    (hlim J).eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with S hKS hJS hJs Q u hu z hz hzPrice E t
  let a := reconstructedAux Q (fun j => graphDensity 45 (z j)) t
  have hQ (i j : Axis) : Falls 10 (position (E.amplitude t) (tt i j)) := by
    obtain ⟨q,p,hq,_⟩ := hu.2.physical Q t (tt i j)
    rw [(E.data t (tt i j)).1, ← hq]
    exact (test_falls 2 q).weaken (by decide)
  have hSmall (x : Space3) (i j : Axis) := initialCarrier_metric_offset_bound hu hB hL hz hzPrice E t x i j
  have hSmallU (x : Space3) := initialCarrier_conformal_offset_bound hL hzPrice t x
  refine hMass (E.slice t) (fun x => (hSmallU x).trans hJs.le)
    (fun x => (hSmallU x).trans_lt hJS) (fun x => ?_) hQ
    (initialCarrier_metric_rate_falls hu hz E t)
  have hPi : ‖metricEntries (((Energy.data (E.amplitude t)).metric c (Energy.potentials a)) x) -
      (fun i j => kr i j)‖ ≤ K * weakScale S ^ 2 :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))).mpr fun i =>
      (pi_norm_le_iff_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))).mpr fun j => hSmall x i j
  exact hPi.trans_lt hKS

/-- All four coordinate sphere charges exist and obey a common quadratic
bound on the same entrance and the same graph. -/
theorem eventually_CarrierEntranceSlice_ADM_charges (c : Constants) {B L : ℝ}
    (hB : 0 ≤ B) (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ S in atTop, ∀ {Q : ℝ} {u : CarrierData}, CarrierInput S Q B u →
      ∀ {z : AuxiliaryModeGraph Q}, z ∈ RealAuxiliaryModeGraph 45 Q →
      ‖z‖ ≤ L * weakScale S ^ 2 →
      ∀ (E : CarrierEntranceSlice c Q u (reconstructedAux Q (fun j => graphDensity 45 (z j)))) (t : ℝ),
      let a := reconstructedAux Q (fun j => graphDensity 45 (z j)) t
      let H := Lab.sliceMetric (E.development t) (-1)
      let P := Lab.sliceMomentum c (E.development t) (-1)
      let m := ∫ x, Energy.bulk c (Energy.data (E.amplitude t)) (Energy.potentials a) x
      let p := fun i => -(∫ x, entranceTranslationDensity c (E.amplitude t) a i x)
      Tendsto (fun r => surfaceFlux (admVector H) r / c.gamma) atTop (𝓝 m) ∧
      (∀ i, Tendsto (fun r => -2 * surfaceFlux (momentumVector H P i) r) atTop (𝓝 (p i))) ∧
      |m| ≤ K * weakScale S ^ 2 ∧ ∀ i, |p i| ≤ K * weakScale S ^ 2 := by
  obtain ⟨K,hK,hMassPrice⟩ := exists_CarrierEntranceSlice_bulk_weakScale_le c hB hL
  let A := 10 * ((freeCarrierConstant c).toReal * B + affineRateConstant.toReal * L) ^ 2
  refine ⟨max K A, hK.trans (le_max_left _ _), ?_⟩
  filter_upwards [eventually_CarrierEntranceSlice_mass_surface_limit c hB hL,
    eventually_ge_atTop (1 : ℝ), weakScale_tendsto_zero.eventually_lt_const zero_lt_one]
    with S hMass hS hμ Q u hu z hz hzPrice E t
  refine ⟨hMass hu hz hzPrice E t, E.translation_surface_limit t, ?_, fun i => ?_⟩
  · exact (hMassPrice hu hS hμ.le hz hzPrice E t).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · exact (E.translation_weakScale_le hu hB hS hμ.le hL hz hzPrice t i).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

/-- The charge theorem can consume the graph witness after the entrance
auxiliary functions have been named by the surrounding construction. -/
theorem eventually_CarrierEntranceSlice_ADM_charges_of_graph (c : Constants) {B L : ℝ}
    (hB : 0 ≤ B) (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ S in atTop, ∀ {Q : ℝ} {u : CarrierData}, CarrierInput S Q B u →
      ∀ {a : ℝ → Aux} (E : CarrierEntranceSlice c Q u a),
      (∃ z ∈ RealAuxiliaryModeGraph 45 Q, ‖z‖ ≤ L * weakScale S ^ 2 ∧
        a = reconstructedAux Q (fun j => graphDensity 45 (z j))) →
      ∀ t : ℝ,
      let H := Lab.sliceMetric (E.development t) (-1)
      let P := Lab.sliceMomentum c (E.development t) (-1)
      let m := ∫ x, Energy.bulk c (Energy.data (E.amplitude t)) (Energy.potentials (a t)) x
      let p := fun i => -(∫ x, entranceTranslationDensity c (E.amplitude t) (a t) i x)
      Tendsto (fun r => surfaceFlux (admVector H) r / c.gamma) atTop (𝓝 m) ∧
      (∀ i, Tendsto (fun r => -2 * surfaceFlux (momentumVector H P i) r) atTop (𝓝 (p i))) ∧
      |m| ≤ K * weakScale S ^ 2 ∧ ∀ i, |p i| ≤ K * weakScale S ^ 2 := by
  obtain ⟨K,hK,h⟩ := eventually_CarrierEntranceSlice_ADM_charges c hB hL
  refine ⟨K,hK,h.mono ?_⟩
  intro S hS Q u hu a E hGraph t
  obtain ⟨z,hz,hzPrice,rfl⟩ := hGraph
  exact hS hu hz hzPrice E t

end QG.Scalar.Geometry.AuxiliaryPrice
