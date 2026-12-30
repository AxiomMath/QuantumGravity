import QG.Scalar.BlackHoles.Barriers.Apertures.IncidentReturnBounds
import QG.Cutoffs.Trial
import QG.Witness.Apparatus

/-! Recover the common return chart when the admitted incident input is
its sampled vacuum projection. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Recognition
open QG.Canonical.IncidentCalibration QG.Canonical.IncidentCalibration.TerminalDecoder
open QG.Canonical.ReleasedColumn
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Barriers

open private ofReal_norm_sq_incidentLp from QG.Scalar.BlackHoles.Barriers.Apertures.IncidentReturnBounds

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
variable {F : Barrier} {B : QG.Canonical.BH.System w f J F} {a : QG.Canonical.BH.Inputs B}

/-- The label gate of the admitted transfer input. The sampling bit is
handled separately in the product section. -/
def incidentReturnEvent (B : QG.Canonical.BH.System w f J F) (t : ℝ) : Set Tag :=
  {l | QG.Canonical.BH.valid B.clock.s l ∧
    t - shift l ∈ aboveDelay B.clock.s l.1 ∧ selected l}

theorem measurableSet_incidentReturnEvent (t : ℝ) : MeasurableSet (incidentReturnEvent B t) := by
  have hj : Measurable (fun l : Tag => l.1) := measurable_fst
  have hJ (g : ℕ → ℝ) : Measurable (fun l : Tag => g l.1) := (measurable_of_countable g).comp hj
  have hTotal : Measurable (fun l : Tag => total l) := measurable_fst.comp measurable_snd
  have hFraction : Measurable (fun l : Tag => l.2.2.1) := by fun_prop
  have hShift : Measurable (fun l : Tag => t - shift l) := by unfold shift; fun_prop
  have hValid : MeasurableSet {l : Tag | QG.Canonical.BH.valid B.clock.s l} :=
    (measurableSet_le measurable_const hj).inter
      (((measurableSet_le (hJ fun j => 0.45 * r j) hTotal).inter
        (measurableSet_le hTotal (hJ fun j => 2.1 * r j))).inter
        ((measurableSet_le measurable_const hFraction).inter
          (measurableSet_le hFraction measurable_const)))
  have hDelay : MeasurableSet {l : Tag | t - shift l ∈ aboveDelay B.clock.s l.1} :=
    measurableSet_lt (hJ fun j => 3 * Δ B.clock.s j) ((hJ (clockSpeed B.clock.s)).mul hShift)
  have hSelected : MeasurableSet {l : Tag | selected l} :=
    (measurableSet_singleton (true,true)).preimage (by fun_prop)
  exact hValid.inter (hDelay.inter hSelected)

def incidentReturnAdmission (B : QG.Canonical.BH.System w f J F) (t : ℝ) : Set ReleaseIndex :=
  {p | labelAt t p ∈ incidentReturnEvent B t ∧ p.1.2.1 = true}

theorem measurableSet_incidentReturnAdmission (t : ℝ) :
    MeasurableSet (incidentReturnAdmission B t) := by
  have hLabel : Measurable (labelAt t : ReleaseIndex → Tag) := by
    unfold labelAt atAge BH.total
    fun_prop
  exact ((measurableSet_incidentReturnEvent t).preimage hLabel).inter
    ((measurableSet_singleton true).preimage (by fun_prop))

theorem incidentTransferInput_zero_off_admission {R t : ℝ} (v : x.H.E) {p : ReleaseIndex}
    (hp : p ∉ incidentReturnAdmission B t) : incidentTransferInput a R t v p = 0 := by
  unfold incidentTransferInput
  refine ite_eq_right ?_
  rintro ⟨hValid, hDelay, hSelect, hSample⟩
  apply hp
  have hAge : t - shift (labelAt t p) = p.2.1 := by
    change t - (t - p.2.1) = p.2.1
    ring
  exact ⟨⟨hValid, by rw [hAge]; exact hDelay, hSelect⟩, hSample⟩

/-- The transfer input is the sampled part of the original return section
after applying the admitted label event and its vacuum projection. -/
def incidentReturnAgreement {T : TerminalDecoder a} {R t : ℝ} (C : T.ReturnChart R t)
    (v : x.H.E) : Prop :=
  incidentTransferInput a R t v =ᵐ[TerminalDecoder.sectionMeasure a R]
    (incidentReturnAdmission B t).indicator
      (C.pre (T.labels.P (incidentReturnEvent B t) (T.original (T.decode R t v))))

/-- The check on the admitted part uses the actual prompt and sampling
flags. The spectral vacancy test uses the same label only on this part. -/
theorem incidentReturnAgreement_iff {T : TerminalDecoder a} {R t : ℝ}
    (C : T.ReturnChart R t) (v : x.H.E) : incidentReturnAgreement C v ↔
      ∀ᵐ p ∂sectionMeasure a R, p ∈ incidentReturnAdmission B t →
        incidentTransferInput a R t v p = classified a true true (C.pre (T.decode R t v) p) := by
  have h := C.flags (incidentReturnEvent B t) (measurableSet_incidentReturnEvent t) (T.decode R t v)
  have hFibre (p : ReleaseIndex) (hp : p ∈ incidentReturnAdmission B t) :
      fibreTest a (labelAt t p) (incidentReturnEvent B t) = classified a true true := by
    have hFlags : (labelAt t p).2.2.2.2.2 = (true, true) := hp.1.2.2
    have hLive : (labelAt t p).2.2.2.2.2.1 = true := congrArg Prod.fst hFlags
    have hFalse : flagged (labelAt t p) false ∉ incidentReturnEvent B t := fun h =>
      Bool.false_ne_true (congrArg Prod.snd h.2.2)
    have hTrue : flagged (labelAt t p) true = labelAt t p := by
      rcases hl : labelAt t p with ⟨j, b, z, s, X, live, vacant⟩
      have hv : vacant = true := by simpa only [hl] using congrArg Prod.snd hFlags
      simp [flagged, BH.total, shift, centre, hv]
    simp [fibreTest, hLive, hFalse, hTrue, hp.1]
  constructor
  · intro hAgree
    filter_upwards [h, hAgree] with p hp hValue hAdmit
    simpa only [Set.indicator_of_mem hAdmit, hp, hFibre p hAdmit] using hValue
  · intro hValue
    filter_upwards [h, hValue] with p hp ha
    by_cases hAdmit : p ∈ incidentReturnAdmission B t
    · simpa only [Set.indicator_of_mem hAdmit, hp, hFibre p hAdmit] using ha hAdmit
    · rw [Set.indicator_of_notMem hAdmit, incidentTransferInput_zero_off_admission v hAdmit]

private theorem incidentVacuum_pythagoras (z : x.H.E) :
    ‖z - classified a true true z‖ ^ 2 + ‖classified a true true z‖ ^ 2 = ‖z‖ ^ 2 := by
  let V := a.released.spatial.split.right.pull (QG.ScalarModel.outer x.o x.o)
  have hS : V.adjoint = V := by
    dsimp only [V]
    rw [← QG.Witness.pullAdjoint, QG.ScalarModel.outer, InnerProductSpace.adjoint_rankOne]
  have hP : V * V = V := by
    apply onTotal (QG.Witness.pairTotal a.released.spatial.split)
    rintro ⟨v,u⟩
    simp only [V, mul_apply_eq_comp, Split.second]
    congr 1
    have hn : ‖x.o‖ = 1 := QG.Cutoffs.vacuumNorm x.C.D
    simp [QG.ScalarModel.outer, inner_self_eq_norm_sq_to_K, hn]
  have hVV : V (V z) = V z := DFunLike.congr_fun hP z
  have hOrth : ⟪z - V z, V z⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hS, map_sub, hVV, sub_self, inner_zero_left]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (z - V z) (V z) hOrth
  rw [sub_add_cancel] at h
  change ‖z - V z‖ ^ 2 + ‖V z‖ ^ 2 = ‖z‖ ^ 2
  simpa only [pow_two] using h.symm

/-- The sampled input has square integrability and its omitted component is
orthogonal to it. Its norm is bounded by the live part of the same decoder. -/
theorem incidentReturn_projection {T : TerminalDecoder a} {R t : ℝ}
    (C : T.ReturnChart R t) (v : x.H.E) (hAgree : incidentReturnAgreement C v) :
    ∃ hInput : MemLp (incidentTransferInput a R t v) 2 (TerminalDecoder.sectionMeasure a R),
      let d := T.decode R t v
      let y := C.pre d
      let q := hInput.toLp (incidentTransferInput a R t v)
      ‖y - q‖ ^ 2 + ‖q‖ ^ 2 = ‖y‖ ^ 2 ∧ ‖q‖ ≤ ‖T.live d‖ := by
  let ν := TerminalDecoder.sectionMeasure a R
  let E := incidentReturnEvent B t
  let sample := incidentReturnAdmission B t
  let d := T.decode R t v
  let s := T.labels.P E (T.original d)
  let y := C.pre d
  have hE : MeasurableSet E := measurableSet_incidentReturnEvent t
  have hSample : MeasurableSet sample := measurableSet_incidentReturnAdmission t
  have hInput : MemLp (incidentTransferInput a R t v) 2 ν :=
    ((Lp.memLp (C.pre s)).indicator hSample.nullMeasurableSet).ae_eq hAgree.symm
  let q := hInput.toLp (incidentTransferInput a R t v)
  refine ⟨hInput, ?_, ?_⟩
  · have hPoint : ∀ᵐ p ∂ν, ‖(y - q) p‖ ^ 2 + ‖q p‖ ^ 2 = ‖y p‖ ^ 2 := by
      filter_upwards [Lp.coeFn_sub y q, hInput.coeFn_toLp, hAgree, C.flags E hE d] with
        p hSub hInputRep hRep hFlags
      change (y - q) p = y p - q p at hSub
      change q p = incidentTransferInput a R t v p at hInputRep
      change incidentTransferInput a R t v p = sample.indicator (C.pre s) p at hRep
      change C.pre s p = fibreTest a (TerminalDecoder.labelAt t p) E (y p) at hFlags
      rw [hSub, hInputRep, hRep]
      by_cases hS : p ∈ sample
      · rw [indicator_of_mem hS, hFlags, fibreTest]
        let l := TerminalDecoder.labelAt t p
        have hNot : flagged l false ∉ E := by
          intro h
          exact Bool.false_ne_true (congrArg Prod.snd h.2.2)
        rw [ite_eq_right hNot, add_zero]
        by_cases hIn : flagged l true ∈ E
        · rw [ite_eq_left hIn]
          have hLive : (labelAt t p).2.2.2.2.2.1 = true := congrArg Prod.fst hIn.2.2
          simpa only [hLive] using incidentVacuum_pythagoras (a := a) (y p)
        · rw [ite_eq_right hIn]
          simp
      · simp [indicator_of_notMem hS]
    apply ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity) |>.mp
    rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ofReal_norm_sq_incidentLp,
      ofReal_norm_sq_incidentLp, ofReal_norm_sq_incidentLp]
    have hMeas : AEMeasurable (fun p => ENNReal.ofReal (‖(y - q) p‖ ^ 2)) ν :=
      (Lp.aestronglyMeasurable (y - q)).norm.aemeasurable.pow_const 2 |>.ennreal_ofReal
    rw [← lintegral_add_left' hMeas]
    apply lintegral_congr_ae
    filter_upwards [hPoint] with p hp
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), hp]
  · have hq : ‖q‖ ≤ ‖C.pre s‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
      rw [ofReal_norm_sq_incidentLp, ofReal_norm_sq_incidentLp]
      apply lintegral_mono_ae
      filter_upwards [hInput.coeFn_toLp, hAgree] with p hp he
      change q p = incidentTransferInput a R t v p at hp
      change incidentTransferInput a R t v p = sample.indicator (C.pre s) p at he
      rw [hp, he]
      by_cases hS : p ∈ sample <;> simp [hS]
    have hd : T.original (T.original d) = T.original d :=
      DFunLike.congr_fun T.originalProjection.2 d
    have hs : T.original s = s :=
      (DFunLike.congr_fun (T.compatible E hE).eq (T.original d)).trans
        (congrArg (T.labels.P E) hd)
    refine hq.trans ?_
    rw [C.full, hs]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    change ‖T.labels.P E (T.original d)‖ ^ 2 ≤
      ‖T.labels.P incidentLiveSet (T.original d)‖ ^ 2
    rw [← T.labels.mass _ E hE, ← T.labels.mass _ incidentLiveSet measurableSet_incidentLiveSet]
    have hSub : E ⊆ incidentLiveSet := fun _ hl => congrArg Prod.fst hl.2.2
    let _ : IsFiniteMeasure (T.labels.law (T.original d)) := T.labels.finite _
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hSub)

end QG.Scalar.Barriers
