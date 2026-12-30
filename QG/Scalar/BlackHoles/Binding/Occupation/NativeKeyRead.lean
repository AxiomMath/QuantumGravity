import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockInitialRead
import QG.Scalar.BlackHoles.Binding.Occupation.ReachedOriginalMass
import QG.Scalar.BlackHoles.Binding.Occupation.NativeFront

/-! The native key section of an incoming field has exactly the norm and
spatial realization of the original two-resolution analysis. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Null QG.Recognition
open QG.ScalarModel.BH hiding LineFibre analyse analysed bandProject blockVector
open QG.Canonical.BH (LineFibre analyse analysed bandProject blockVector)
open QG.Canonical.ClockEntry (originalJoined)
open QG.Canonical.IncidentCalibration QG.Canonical.IncidentCalibration.TerminalDecoder
open QG.Canonical.ReleasedColumn (ReleaseIndex CompletedInput)
open QG.Scalar.Microscopic.ReleasedClockResolution
open QG.Scalar.Microscopic.ClockAnalysisDilation (Keys positiveAges positiveAges_measurable)

namespace QG.Scalar.Binding.NativeKeyRead

open private event_mass_eq_read_norm_sq originalChart_read from QG.Scalar.BlackHoles.Binding.Occupation.ReachedOriginalMass
open private nativeSection_sq from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockFibrePlacement
open private nativeFibre_label_ae ageFirst_measurePreserving nativeFibreSeparable ageFirst from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockFibreCode
open private ofReal_norm_sq_L2 from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockAnalysisDilation
open private incidentLineFibre_band incidentAnalysed_band from QG.Scalar.BlackHoles.Barriers.Apertures.IncidentReturnCoordinates
open private analysed_lineFibre_congr from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockLabelLaw

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {j : ℕ} {hj : B.clock.s.floor ≤ j}

private def event (k : Keys B j) : Set Tag :=
  {l | l.1 = j ∧ BH.total l = k.val.1 ∧ l.2.2.1 = k.val.2}

private theorem event_measurable (k : Keys B j) : MeasurableSet (event k) :=
  (measurable_fst (measurableSet_singleton j)).inter
    (((measurable_fst.comp measurable_snd) (measurableSet_singleton k.val.1)).inter
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)) (measurableSet_singleton k.val.2)))

private theorem key_mem (k : Keys B j) (p : ReleaseIndex) :
    p ∈ nativeLabel ⁻¹' keyCell B j k ↔ p.1.1 ∈ event k := by
  change (p.1.1.1, BH.total p.1.1, p.1.1.2.2.1) = (j, k.val.1, k.val.2) ↔ _
  simp only [Prod.mk.injEq, event, mem_ofPred_eq]

private theorem key_flags (k : Keys B j) (p : ReleaseIndex) :
    fibreTest a (labelAt 0 p) (event k) = if p.1.1 ∈ event k then 1 else 0 := by
  have hflag (s : Bool) : flagged (labelAt 0 p) s ∈ event k ↔ p.1.1 ∈ event k := Iff.rfl
  by_cases hp : p.1.1 ∈ event k
  · cases he : (labelAt 0 p).2.2.2.2.2.1 <;> simp [fibreTest, hflag, hp, classified, he]
  · simp [fibreTest, hflag, hp]

/-- On a single mass and fraction, the two physical flags add to the identity. -/
theorem event_mass (S : OnInputs a) (hj : B.clock.s.floor ≤ j) (v : x.H.E) (k : Keys B j) :
    (B.Y.μ 0 v).real {l | l.1 = j ∧ BH.total l = k.val.1 ∧ l.2.2.1 = k.val.2} =
      ‖nativeMask a j (keyCell_measurable k) (initialNativeRead a hj v).val‖ ^ 2 := by
  change (B.Y.μ 0 v).real (event k) = _
  rw [event_mass_eq_read_norm_sq S (r j) 0 (event k) (event_measurable k) v]
  congr 2
  apply Lp.ext
  filter_upwards [(S.chart (r j) 0).flags _ (event_measurable k)
    (S.terminal.decode (r j) 0 v), originalChart_read S (r j) 0 v,
    nativeMask_ae a j (keyCell_measurable k) (initialNativeRead a hj v).val] with p hf hc hm
  rw [hf, key_flags, hm]
  by_cases hp : p.1.1 ∈ event k
  · rw [ite_eq_left hp, one_apply_eq_self, indicator_of_mem ((key_mem k p).mpr hp), hc]
    have he : p.1.1.1 = j := hp.1
    subst j
    simp only [hj, dite_true]
    rfl
  · rw [ite_eq_right hp, zero_apply, indicator_of_notMem (mt (key_mem k p).mp hp)]

variable [SFinite (a.released.placement (r j)).labelMeasure]

theorem section_norm_sq (g : LateRange a hj) (k : Keys B j) :
    ‖nativeSection k g.val‖ ^ 2 = ‖nativeMask a j (keyCell_measurable k) g.val‖ ^ 2 := by
  let _ := nativeFibreSeparable (a := a) k
  let H : Hilbert := { E := NativeFibre a k }
  apply (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp
  refine (ofReal_norm_sq_L2 (H := H) (nativeSection k g.val)).trans ?_
  rw [← nativeLaw_mask_norm,
    lintegral_congr_ae (nativeSection_sq g k)]
  have hm : nativeKeyAge g k univ = nativeLaw g.val (keyCell B j k) := by
    rw [nativeKeyAge, Measure.map_apply measurable_snd MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ]
  rw [← hm, nativeKeyAge_density, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

/-- The identity uses the actual `Y`-law and every representative of the physical line. -/
theorem initial_norm_sq (S : OnInputs a) (hj : B.clock.s.floor ≤ j) (v : x.H.E)
    {y : ℝ → x.H.E} (hy : LineFibre B.clock j (blockVector B.clock j v) y) (k : Keys B j) :
    ‖nativeSection k (initialNativeRead a hj v).val‖ ^ 2 =
      ∫ u, ‖analysed B.clock B.Y.Z j k.val.1 k.val.2 y u‖ ^ 2 ∂lateAgeMeasure B j := by
  rw [section_norm_sq, ← event_mass S hj v k]
  obtain ⟨y', hy', hLaw⟩ := (B.Y.actualLaw 0 v).2.2.2 j hj
  have hm := hLaw k.val.1 k.property.1 k.property.2.1 k.val.2 k.property.2.2 univ MeasurableSet.univ
  simp only [mem_univ, and_true, true_and] at hm
  rw [hm]
  apply integral_congr_ae
  have he := analysed_lineFibre_congr B (j := j) (lineFibre_unique B.clock j hy' hy) k.val.1 k.val.2
  filter_upwards [he.filter_mono ae_restrict_le] with u hu
  rw [hu]

/-- The native fibre over a key is the actual spatial section evaluated on
the original analysed amplitude, with the true product measure. -/
theorem initial_spatial (a : QG.Canonical.BH.Inputs B) [SFinite (a.released.placement (r j)).labelMeasure]
    (hj : B.clock.s.floor ≤ j) (v : x.H.E) {y : ℝ → x.H.E}
    (hy : LineFibre B.clock j (blockVector B.clock j v) y) (k : Keys B j) :
    ∀ᵐ u ∂lateAgeMeasure B j,
      nativeSection k (initialNativeRead a hj v).val u =ᵐ[nativeFibreMeasure a k]
        a.released.spatial.full j k.val.1 k.val.2 (analysed B.clock B.Y.Z j k.val.1 k.val.2 y u) := by
  let z := blockVector B.clock j v
  have hOrig := (a.released.completed j hj).original z _ (incidentLineFibre_band j hy)
  have hCut := ReachedPositiveAnalysis.positive_cut a j hj (originalJoined B.clock j z)
  have hread := (ageFirst_measurePreserving (a := a) k).quasiMeasurePreserving.ae
    ((hCut.and hOrig).filter_mono ae_restrict_le)
  filter_upwards [nativeSection_ae k (initialNativeRead a hj v).val,
    Measure.ae_ae_of_ae_prod hread, ae_restrict_mem (positiveAges_measurable B j)] with u hsec hu hpos
  filter_upwards [hsec, hu, nativeFibre_label_ae (a := a) k u] with p hs he hkey
  have hlabel : (p.1.1.1, BH.total p.1.1, p.1.1.2.2.1) = (j,k.val.1,k.val.2) :=
    congrArg Prod.fst hkey
  simp only [Prod.mk.injEq] at hlabel
  have hdelay : u ∈ aboveDelay B.clock.s j := hpos
  rw [hs]
  change (a.released.completed j hj).positive true
    (QG.Canonical.BH.IdleLaw.originalProjection B j z) (p.1,u,p.2) = _
  rw [show ageFirst (u, p) = (p.1,u,p.2) from rfl] at he
  refine he.1.trans ?_
  rw [ite_eq_left hdelay]
  refine he.2.trans ?_
  simp only [hlabel.1, hlabel.2.1, hlabel.2.2, ite_true, incidentAnalysed_band]

end QG.Scalar.Binding.NativeKeyRead
