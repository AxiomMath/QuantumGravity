import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockReserveTransverse
import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockReserveFibres
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBall

/-! The cutoff unused store in the original late-age measure. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Null QG.Recognition
open QG.ScalarModel.BH hiding HighClock

namespace QG.Scalar.Microscopic.ReleasedClockResolution

open QG.Scalar.Binding.BindingSourceBall (restrictIsometry restrictIsometry_ae)
open ClockAnalysisDilation (positiveAges positiveAges_measurable)
open private enteredSpeed_pos from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockReserveTransverse
open private enorm_Lp_sq from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle
open private blockLine_unused_iff from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockReserveLine
open private mask maskValue_ae from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockAnalysisDilation

section Dilation

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

private theorem realVolume_scale {s : ℝ} (hs : 0 < s) :
    (volume : Measure ℝ).map (fun t => s * t) = ENNReal.ofReal s⁻¹ • volume := by
  rw [Real.map_volume_mul_left hs.ne', abs_of_pos (inv_pos.mpr hs)]

private theorem realScale_qmp {s : ℝ} (hs : 0 < s) :
    Measure.QuasiMeasurePreserving (fun t : ℝ => s * t) volume volume :=
  Measure.quasiMeasurePreserving_smul volume hs.ne'

private def scaleValue (s : ℝ) (g : ℝ → H) (t : ℝ) : H :=
  (Real.sqrt s : ℂ) • g (s * t)

private theorem scaleValue_memLp {s : ℝ} (hs : 0 < s)
    (g : Lp H 2 (volume : Measure ℝ)) :
    MemLp (scaleValue s g) 2 (volume : Measure ℝ) := by
  have h := Lp.memLp g
  have hc : MemLp (fun t => g (s * t)) 2 (volume : Measure ℝ) := by
    have hm : Measurable (fun t : ℝ => s * t) := measurable_const.mul measurable_id
    refine MemLp.comp_of_map ?_ hm.aemeasurable
    rw [realVolume_scale hs]
    exact h.smul_measure ENNReal.ofReal_ne_top
  exact hc.const_smul (Real.sqrt s : ℂ)

private def dilate {s : ℝ} (hs : 0 < s) (g : Lp H 2 (volume : Measure ℝ)) :
    Lp H 2 (volume : Measure ℝ) := (scaleValue_memLp hs g).toLp _

private theorem dilate_ae {s : ℝ} (hs : 0 < s) (g : Lp H 2 (volume : Measure ℝ)) :
    dilate hs g =ᵐ[volume] scaleValue s g := (scaleValue_memLp hs g).coeFn_toLp

private theorem dilate_norm {s : ℝ} (hs : 0 < s) (g : Lp H 2 (volume : Measure ℝ)) :
    ‖dilate hs g‖ = ‖g‖ := by
  have he : ‖dilate hs g‖ₑ ^ 2 = ‖g‖ₑ ^ 2 := by
    rw [enorm_Lp_sq, enorm_Lp_sq, lintegral_congr_ae
      ((dilate_ae hs g).mono fun _ h => congrArg (fun z : H => ‖z‖ₑ ^ (2 : ℕ)) h)]
    have hsq : ‖(Real.sqrt s : ℂ)‖ₑ ^ (2 : ℕ) = ENNReal.ofReal s := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hs.le]
    simp_rw [scaleValue, enorm_smul, mul_pow, hsq]
    have hg : AEMeasurable (fun t => ‖g t‖ₑ ^ (2 : ℕ))
        ((volume : Measure ℝ).map fun t => s * t) :=
      ((Lp.aestronglyMeasurable g).enorm.pow_const _).mono_ac (realScale_qmp hs).absolutelyContinuous
    have hm : Measurable (fun t : ℝ => s * t) := measurable_const.mul measurable_id
    change (∫⁻ t, ENNReal.ofReal s * ((fun u => ‖g u‖ₑ ^ (2 : ℕ)) ∘ (fun u => s * u)) t) = _
    rw [lintegral_const_mul'' _ (hg.comp_aemeasurable hm.aemeasurable)]
    change ENNReal.ofReal s * (∫⁻ t, ‖g (s * t)‖ₑ ^ (2 : ℕ)) = _
    rw [← lintegral_map' hg hm.aemeasurable, realVolume_scale hs, lintegral_smul_measure]
    rw [smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hs.le,
      mul_inv_cancel₀ hs.ne', ENNReal.ofReal_one, one_mul]
  have hr := congrArg ENNReal.toReal he
  simp only [ENNReal.toReal_pow, toReal_enorm] at hr
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hr

private def dilateIsometry {s : ℝ} (hs : 0 < s) :
    Lp H 2 (volume : Measure ℝ) →ₗᵢ[ℂ] Lp H 2 (volume : Measure ℝ) where
  toFun := dilate hs
  map_add' g f := by
    apply Lp.ext
    filter_upwards [dilate_ae hs (g + f), dilate_ae hs g, dilate_ae hs f,
      (realScale_qmp hs).ae (Lp.coeFn_add g f), Lp.coeFn_add (dilate hs g) (dilate hs f)]
      with t h₁ h₂ h₃ h₄ h₅
    change (dilate hs (g + f)) t = (dilate hs g + dilate hs f) t
    rw [h₁, h₅, Pi.add_apply, h₂, h₃]
    simp only [scaleValue, h₄, Pi.add_apply, smul_add]
  map_smul' z g := by
    apply Lp.ext
    filter_upwards [dilate_ae hs (z • g), dilate_ae hs g, (realScale_qmp hs).ae (Lp.coeFn_smul z g),
      Lp.coeFn_smul z (dilate hs g)] with t h₁ h₂ h₃ h₄
    change (dilate hs (z • g)) t = (z • dilate hs g) t
    rw [h₁, h₄, Pi.smul_apply, h₂]
    simp only [scaleValue, h₃, Pi.smul_apply, smul_comm (Real.sqrt s : ℂ)]
  norm_map' := dilate_norm hs

private theorem dilate_inverse {s : ℝ} (hs : 0 < s) (g : Lp H 2 (volume : Measure ℝ)) :
    dilate hs (dilate (inv_pos.mpr hs) g) = g := by
  apply Lp.ext
  filter_upwards [dilate_ae hs (dilate (inv_pos.mpr hs) g),
    (realScale_qmp hs).ae (dilate_ae (inv_pos.mpr hs) g)] with t ht hu
  change dilate (inv_pos.mpr hs) g (s * t) = _ at hu
  rw [ht, scaleValue, hu, scaleValue, smul_smul]
  rw [← Complex.ofReal_mul, Real.sqrt_inv, mul_inv_cancel₀ (Real.sqrt_pos.mpr hs).ne',
    Complex.ofReal_one, one_smul, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]

/-- Unitary dilation on the whole Lebesgue line with its square-root Jacobian. -/
def clockLineDilation {s : ℝ} (hs : 0 < s) :
    Lp H 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp H 2 (volume : Measure ℝ) :=
  LinearIsometryEquiv.ofSurjective (dilateIsometry hs)
    (fun g => ⟨dilate (inv_pos.mpr hs) g, dilate_inverse hs g⟩)

theorem clockLineDilation_ae {s : ℝ} (hs : 0 < s) (g : Lp H 2 (volume : Measure ℝ)) :
    clockLineDilation hs g =ᵐ[volume] fun t => (Real.sqrt s : ℂ) • g (s * t) :=
  dilate_ae hs g

theorem clockLineDilation_symm {s : ℝ} (hs : 0 < s) (g : Lp H 2 (volume : Measure ℝ)) :
    (clockLineDilation hs).symm g = clockLineDilation (inv_pos.mpr hs) g :=
  (clockLineDilation hs).injective (by rw [LinearIsometryEquiv.apply_symm_apply]; exact (dilate_inverse hs g).symm)

end Dilation

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {a : QG.Canonical.BH.Inputs B}
  {j : ℕ} {hj : B.clock.s.floor ≤ j}

private abbrev Speed (B : QG.Canonical.BH.System w f J F) (j : ℕ) := clockSpeed B.clock.s j
private abbrev Neg (hj : B.clock.s.floor ≤ j) := (B.clockEntry.reversal j hj).negative
private abbrev Age (B : QG.Canonical.BH.System w f J F) (j : ℕ) := lateAgeMeasure B j

private theorem negative_idempotent (v : x.H.E) : Neg hj (Neg hj v) = Neg hj v :=
  DFunLike.congr_fun (B.clockEntry.reversal j hj).negativeProjection.2 v

private def negativeRead : x.H.E →L[ℂ] unusedLeftFibre B hj :=
  (Neg hj).codRestrict _ fun v => (mem_unusedLeftFibre _).mpr (negative_idempotent v)

private def ageAmbient (g : unusedPositionFibre B hj) : Lp x.H.E 2 (volume : Measure ℝ) :=
  clockLineDilation (enteredSpeed_pos (B := B) (j := j)) g.val

private theorem ageAmbient_support (g : unusedPositionFibre B hj) :
    ∀ᵐ u ∂(volume : Measure ℝ), u ∉ positiveAges B j → ageAmbient g u = 0 := by
  have hc := ((unusedPositionFibre_iff_ae g.val).mp g.property).1
  have hs := enteredSpeed_pos (B := B) (j := j)
  filter_upwards [clockLineDilation_ae hs g.val, (realScale_qmp hs).ae hc] with u hu hcut hn
  have hle : Speed B j * u ≤ 3 * Δ B.clock.s j := le_of_not_gt hn
  exact hu.trans (by rw [hcut hle, smul_zero])

private theorem ageAmbient_negative (g : unusedPositionFibre B hj) :
    ∀ᵐ u ∂(volume : Measure ℝ), Neg hj (ageAmbient g u) = ageAmbient g u := by
  have hc := ((unusedPositionFibre_iff_ae g.val).mp g.property).2
  have hs := enteredSpeed_pos (B := B) (j := j)
  filter_upwards [clockLineDilation_ae hs g.val, (realScale_qmp hs).ae hc] with u hu hn
  change ageAmbient g u = _ at hu
  rw [hu, map_smul, hn]

private def ambientAgeIsometry : unusedPositionFibre B hj →ₗᵢ[ℂ] Lp x.H.E 2 (Age B j) :=
  restrictIsometry (positiveAges_measurable B j)
    ((clockLineDilation (enteredSpeed_pos (B := B) (j := j))).toLinearIsometry.comp
      (unusedPositionFibre B hj).subtypeₗᵢ)
    (fun g => (ageAmbient_support g).mono fun u hu => by
      by_cases hm : u ∈ positiveAges B j
      · exact indicator_of_mem hm _
      · rw [indicator_of_notMem hm]
        exact (hu hm).symm)

private theorem ambientAgeIsometry_ae (g : unusedPositionFibre B hj) :
    ambientAgeIsometry g =ᵐ[Age B j] ageAmbient g :=
  restrictIsometry_ae _ _ _ g

private def negativeAgeIsometry : unusedPositionFibre B hj →ₗᵢ[ℂ]
    Lp (unusedLeftFibre B hj) 2 (Age B j) where
  toLinearMap := ((negativeRead (hj := hj)).compLpL 2 (Age B j)).toLinearMap.comp
    ambientAgeIsometry.toLinearMap
  norm_map' g := by
    let b := ambientAgeIsometry g
    change ‖(negativeRead (hj := hj)).compLp b‖ = ‖g‖
    rw [← ambientAgeIsometry.norm_map g, Lp.norm_def, Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    filter_upwards [(negativeRead (hj := hj)).coeFn_compLp' b, ambientAgeIsometry_ae g,
      ae_restrict_of_ae (ageAmbient_negative g)] with u hu hb hn
    change ‖(negativeRead (hj := hj)).compLp b u‖ = ‖b u‖
    rw [show b u = ageAmbient g u from hb, hu]
    change ‖Neg hj (b u)‖ = ‖ageAmbient g u‖
    rw [show b u = ageAmbient g u from hb, hn]

private theorem negativeAgeIsometry_ae (g : unusedPositionFibre B hj) :
    ∀ᵐ u ∂Age B j, (negativeAgeIsometry g u).val =
      (Real.sqrt (Speed B j) : ℂ) • g.val (Speed B j * u) := by
  let N := negativeRead (hj := hj)
  let b := ambientAgeIsometry g
  filter_upwards [N.coeFn_compLp' b, ambientAgeIsometry_ae g,
    ae_restrict_of_ae (ageAmbient_negative g),
    ae_restrict_of_ae (clockLineDilation_ae (enteredSpeed_pos (B := B) (j := j)) g.val)]
    with u hu hb hn hs
  change ((N.compLp b) u).val = _
  rw [hu]
  change Neg hj (b u) = _
  change b u = ageAmbient g u at hb
  rw [hb, hn]
  exact hs

private theorem negativeAgeIsometry_surjective :
    Function.Surjective (negativeAgeIsometry (B := B) (hj := hj)) := by
  intro v
  let s := Speed B j
  let S := positiveAges B j
  let hs : 0 < s := enteredSpeed_pos (B := B) (j := j)
  let U : Lp x.H.E 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] _ := clockLineDilation hs
  let In := (unusedLeftFibre B hj).subtypeL
  let b := In.compLp v
  have hb : MemLp (S.indicator b) 2 (volume : Measure ℝ) :=
    (memLp_indicator_iff_restrict (positiveAges_measurable B j).nullMeasurableSet).mpr (Lp.memLp b)
  let e := hb.toLp _
  let q := U.symm e
  have he : e =ᵐ[(volume : Measure ℝ)] S.indicator b := hb.coeFn_toLp
  have hq : q =ᵐ[(volume : Measure ℝ)] fun t => (Real.sqrt s⁻¹ : ℂ) • e (s⁻¹ * t) := by
    change ⇑(U.symm e) =ᵐ[_] _
    rw [clockLineDilation_symm hs]
    exact clockLineDilation_ae (inv_pos.mpr hs) e
  have hb_neg : ∀ᵐ u ∂Age B j, Neg hj (b u) = b u := by
    filter_upwards [In.coeFn_compLp' v] with u hu
    change b u = (v u).val at hu
    rw [hu]
    exact (mem_unusedLeftFibre _).mp (v u).property
  have he_neg : ∀ᵐ u ∂(volume : Measure ℝ), Neg hj (e u) = e u := by
    have hsupp := (ae_restrict_iff' (positiveAges_measurable B j)).mp hb_neg
    filter_upwards [he, hsupp] with u hu hn
    change e u = S.indicator b u at hu
    rw [hu]
    by_cases hm : u ∈ S
    · rw [indicator_of_mem hm]
      exact hn hm
    · rw [indicator_of_notMem hm, map_zero]
  have hq_mem : q ∈ unusedPositionFibre B hj := by
    apply (unusedPositionFibre_iff_ae q).mpr
    constructor
    · filter_upwards [hq, (realScale_qmp (inv_pos.mpr hs)).ae he] with t ht ht' hcut
      change e (s⁻¹ * t) = _ at ht'
      have hout : s⁻¹ * t ∉ S := by
        change ¬ (3 * Δ B.clock.s j < s * (s⁻¹ * t))
        simpa only [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] using not_lt.mpr hcut
      rw [ht, ht', indicator_of_notMem hout, smul_zero]
    · filter_upwards [hq, (realScale_qmp (inv_pos.mpr hs)).ae he_neg] with t ht hn
      change Neg hj (e (s⁻¹ * t)) = e (s⁻¹ * t) at hn
      rw [ht, map_smul, hn]
  refine ⟨⟨q,hq_mem⟩, Lp.ext ?_⟩
  let g : unusedPositionFibre B hj := ⟨q,hq_mem⟩
  have heq : ageAmbient g = e := U.apply_symm_apply e
  filter_upwards [(negativeRead (hj := hj)).coeFn_compLp' (ambientAgeIsometry g),
    ambientAgeIsometry_ae g, ae_restrict_of_ae he, ae_restrict_mem (positiveAges_measurable B j),
    In.coeFn_compLp' v] with u hu hage he' hmem hb'
  change ((negativeRead (hj := hj)).compLp (ambientAgeIsometry g)) u = v u
  rw [hu]
  apply Subtype.ext
  change Neg hj (ambientAgeIsometry g u) = (v u).val
  change ambientAgeIsometry g u = ageAmbient g u at hage
  change e u = S.indicator b u at he'
  change b u = (v u).val at hb'
  rw [hage, heq, he', indicator_of_mem hmem, hb']
  exact (mem_unusedLeftFibre _).mp (v u).property

/-- The unused store in the negative left multiplicity on the late-age measure, with the
original position-to-age Jacobian and cutoff. -/
def cutoffStoreAgeCoordinates :
    cutoffUnusedStore a hj ≃ₗᵢ[ℂ] Lp (unusedLeftFibre B hj) 2 (lateAgeMeasure B j) :=
  cutoffStorePositionCoordinates.trans
    (LinearIsometryEquiv.ofSurjective negativeAgeIsometry negativeAgeIsometry_surjective)

theorem cutoffStoreAgeCoordinates_ae (v : cutoffUnusedStore a hj) :
    ∀ᵐ u ∂lateAgeMeasure B j, (cutoffStoreAgeCoordinates v u).val =
      (Real.sqrt (clockSpeed B.clock.s j) : ℂ) •
        (cutoffStorePositionCoordinates v).val (clockSpeed B.clock.s j * u) :=
  negativeAgeIsometry_ae (cutoffStorePositionCoordinates v)

private abbrev positionAgeEvent (B : QG.Canonical.BH.System w f J F) (j : ℕ) (E : Set ℝ) :=
  (fun t : ℝ => (Speed B j)⁻¹ * t) ⁻¹' E

private theorem positionAgeEvent_measurable {E : Set ℝ} (hE : MeasurableSet E) :
    MeasurableSet (positionAgeEvent B j E) :=
  (measurable_const.mul measurable_id) hE

/-- Cut an unused block by the entered line spectral projection on the
position image of an age event. -/
def cutoffBlockAgeCut {E : Set ℝ} (hE : MeasurableSet E) (v : cutoffUnusedBlock B hj) :
    cutoffUnusedBlock B hj := by
  let Q := (B.clock.join j).right.pull (B.clock.line.X.P (positionAgeEvent B j E))
  refine ⟨Q v.val, (blockLine_unused_iff _).mp ?_⟩
  rw [blockLineCoordinates_position _ _ (positionAgeEvent_measurable hE)]
  let g := blockLineCoordinates B.clock j v.val
  have hg := (unusedPositionFibre_iff_ae g).mp ((blockLine_unused_iff _).mpr v.property)
  apply (unusedPositionFibre_iff_ae _).mpr
  constructor
  · filter_upwards [hg.1, maskValue_ae g (positionAgeEvent_measurable (B := B) (j := j) hE)]
    with t ht hm hcut
    change mask (positionAgeEvent_measurable (B := B) (j := j) hE) g t = _ at hm
    rw [hm]
    by_cases h : t ∈ positionAgeEvent B j E
    · rw [indicator_of_mem h, ht hcut]
    · rw [indicator_of_notMem h]
  · filter_upwards [hg.2, maskValue_ae g (positionAgeEvent_measurable (B := B) (j := j) hE)]
    with t ht hm
    change mask (positionAgeEvent_measurable (B := B) (j := j) hE) g t = _ at hm
    rw [hm]
    by_cases h : t ∈ positionAgeEvent B j E
    · rw [indicator_of_mem h, ht]
    · rw [indicator_of_notMem h, map_zero]

/-- In the age chart the original line spectral projection reads as
the age indicator, with the literal cutoff and multiplicity retained. -/
theorem cutoffStoreAgeCoordinates_blockAgeCut_ae {E : Set ℝ} (hE : MeasurableSet E)
    (v : cutoffUnusedBlock B hj) :
    cutoffStoreAgeCoordinates (cutoffBlockToStore (a := a) (cutoffBlockAgeCut hE v))
      =ᵐ[lateAgeMeasure B j]
        E.indicator (cutoffStoreAgeCoordinates (cutoffBlockToStore (a := a) v)) := by
  let W := blockLineCoordinates B.clock j
  have hPos : (cutoffStorePositionCoordinates
      (cutoffBlockToStore (a := a) (cutoffBlockAgeCut hE v))).val =
      mask (positionAgeEvent_measurable (B := B) (j := j) hE) (W v.val) := by
    rw [cutoffStorePositionCoordinates_block]
    exact blockLineCoordinates_position _ _ (positionAgeEvent_measurable hE) _
  have hread := (realScale_qmp (enteredSpeed_pos (B := B) (j := j))).ae
    (maskValue_ae (W v.val) (positionAgeEvent_measurable (B := B) (j := j) hE))
  filter_upwards [cutoffStoreAgeCoordinates_ae (cutoffBlockToStore (a := a) (cutoffBlockAgeCut hE v)),
    cutoffStoreAgeCoordinates_ae (cutoffBlockToStore (a := a) v), ae_restrict_of_ae hread]
    with u hc hv hm
  apply Subtype.ext
  rw [hPos] at hc
  rw [cutoffStorePositionCoordinates_block] at hv
  change mask (positionAgeEvent_measurable (B := B) (j := j) hE)
    (W v.val) (Speed B j * u) = _ at hm
  have hmem : Speed B j * u ∈ positionAgeEvent B j E ↔ u ∈ E := by
    change (Speed B j)⁻¹ * (Speed B j * u) ∈ E ↔ u ∈ E
    rw [← mul_assoc, inv_mul_cancel₀ (enteredSpeed_pos (B := B) (j := j)).ne', one_mul]
  by_cases hu : u ∈ E
  · rw [indicator_of_mem hu, hv, hc, hm, indicator_of_mem (hmem.mpr hu)]
  · rw [indicator_of_notMem hu, hc, hm, indicator_of_notMem (fun hp => hu (hmem.mp hp)),
      smul_zero]
    rfl

end QG.Scalar.Microscopic.ReleasedClockResolution
