import QG.Scalar.BlackHoles.Records.Release.ReleasedAgeConcentration
import QG.Scalar.BlackHoles.Microscopic.Clocks.ClockHalves

/-! The recovered shift on the literal release placement is the original
clock-position read at the transformed argument on the positive branch. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap QG.ScalarModel QG.ScalarModel.Null
open QG.ScalarModel.BH hiding LineFibre analysed bandProject blockVector
open QG.Canonical.BH (LineFibre analysed bandProject blockVector)
open QG.Recognition QG.Canonical QG.Canonical.BH.Driven QG.ScalarModel.BH.Driven
open QG.Canonical.ReleasedColumn QG.Canonical.IncidentCalibration
open QG.Canonical.IncidentCalibration.TerminalDecoder
open scoped Classical ENNReal ComplexConjugate InnerProductSpace

namespace QG.Scalar.Records

open private ofReal_norm_sq_L2 norm_sq_releaseBudget releaseGood_measurable
  from QG.Scalar.BlackHoles.Records.Release.ReleasedArrivalComparison
open private boundedSmul from QG.Spectral.Continuous
open private clockBandProject pullLeftProject pullLegsCommute from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockHalves

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}

def releaseShiftEvent (E : Set ℝ) : Set Tag := shift ⁻¹' E

def releaseShiftSection (t : ℝ) (E : Set ℝ) : Set ReleaseIndex :=
  (fun p => t - p.2.1) ⁻¹' E

private theorem releaseShiftEvent_measurable {E : Set ℝ} (hE : MeasurableSet E) :
    MeasurableSet (releaseShiftEvent E) :=
  hE.preimage (by unfold shift; fun_prop)

private theorem releaseShiftSection_measurable (t : ℝ) {E : Set ℝ} (hE : MeasurableSet E) :
    MeasurableSet (releaseShiftSection t E) := hE.preimage (by fun_prop)

private theorem releasePlacement_eq_tag_of_flags (I : QG.Canonical.BH.Inputs B) (cal : OnInputs I)
    (R t : ℝ) (v : x.H.E) {S : Set ReleaseIndex} {D : Set Tag}
    (hS : MeasurableSet S) (hD : MeasurableSet D)
    (hMatch : ∀ p b, flagged (labelAt t p) b ∈ D ↔ p ∈ S) :
    let ν := sectionMeasure I R
    let y := (cal.chart R t).pre (cal.terminal.decode R t v)
    (∫⁻ p in S, ENNReal.ofReal (‖y p‖ ^ 2) ∂ν) = B.Y.μ t v D := by
  intro ν y
  let T := cal.terminal
  let C := cal.chart R t
  let d := T.decode R t v
  let p := T.labels.P D (T.original d)
  have hOriginal : T.original (T.original d) = T.original d :=
    DFunLike.congr_fun T.originalProjection.2 d
  have hp : T.original p = p :=
    (DFunLike.congr_fun (T.compatible D hD).eq (T.original d)).trans
      (congrArg (T.labels.P D) hOriginal)
  have he : C.pre p =ᵐ[ν] S.indicator y := by
    filter_upwards [C.flags D hD d] with z hz
    have hTrue : flagged (labelAt t z) true ∈ D ↔ z ∈ S := hMatch z true
    have hFalse : flagged (labelAt t z) false ∈ D ↔ z ∈ S := hMatch z false
    change C.pre p z = S.indicator y z
    rw [hz, fibreTest]
    by_cases h : z ∈ S
    · rw [Set.indicator_of_mem h, ite_eq_left (hTrue.mpr h), ite_eq_left (hFalse.mpr h)]
      cases (labelAt t z).2.2.2.2.2.1 <;> simp [classified, y, C, d, T]
    · rw [Set.indicator_of_notMem h, ite_eq_right (mt hTrue.mp h), ite_eq_right (mt hFalse.mp h)]
      simp
  calc
    _ = ∫⁻ z, ENNReal.ofReal (‖C.pre p z‖ ^ 2) ∂ν := by
      rw [← lintegral_indicator hS]
      apply lintegral_congr_ae
      filter_upwards [he] with z hz
      rw [hz]
      by_cases h : z ∈ S <;> simp [h]
    _ = ENNReal.ofReal (‖C.pre p‖ ^ 2) := (ofReal_norm_sq_L2 (C.pre p)).symm
    _ = _ := by
      rw [C.full, hp, T.weights]
      let : IsFiniteMeasure (T.labels.law (T.original d)) := T.labels.finite _
      rw [← T.labels.mass _ _ hD, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The complete return chart has exactly the canonical tag probability
on each measurable set of recovered shifts. -/
theorem releaseShift_placement_eq_tag (I : QG.Canonical.BH.Inputs B) (cal : OnInputs I)
    (R t : ℝ) (v : x.H.E) {E : Set ℝ} (hE : MeasurableSet E) :
    let ν := sectionMeasure I R
    let y := (cal.chart R t).pre (cal.terminal.decode R t v)
    (∫⁻ p in releaseShiftSection t E, ENNReal.ofReal (‖y p‖ ^ 2) ∂ν) =
      B.Y.μ t v (releaseShiftEvent E) :=
  releasePlacement_eq_tag_of_flags I cal R t v (releaseShiftSection_measurable t hE)
    (releaseShiftEvent_measurable hE) (fun _ _ => Iff.rfl)

/-- Neither redating nor the incident flag changes the physical mass
read on the original rounded total and prompt label. -/
theorem releaseLowMass_placement_eq_tag (I : QG.Canonical.BH.Inputs B) (cal : OnInputs I)
    (R t : ℝ) (v : x.H.E) (a : ℝ) :
    let ν := sectionMeasure I R
    let y := (cal.chart R t).pre (cal.terminal.decode R t v)
    (∫⁻ p in releaseLowMass a, ENNReal.ofReal (‖y p‖ ^ 2) ∂ν) =
      B.Y.μ t v {l | M l < a} := by
  have hM : Measurable (fun l : Tag => M l) := by
    unfold M BH.total prompt
    fun_prop
  exact releasePlacement_eq_tag_of_flags I cal R t v (measurableSet_releaseLowMass a)
    (measurableSet_lt hM measurable_const) (fun _ _ => Iff.rfl)

/-- A recovered-shift set in the native position units. The lower
endpoint is the actual positive-age entrance at \(3\Delta_j\). -/
def releaseClockPosition (B : QG.Canonical.BH.System w f J F)
    (j : ℕ) (t : ℝ) (E : Set ℝ) : Set ℝ :=
  Ioi (3 * Δ B.clock.s j) ∩ (fun q => t - q / clockSpeed B.clock.s j) ⁻¹' E

private theorem releaseClockPosition_measurable (j : ℕ) (t : ℝ) {E : Set ℝ}
    (hE : MeasurableSet E) :
    MeasurableSet (releaseClockPosition B j t E) :=
  measurableSet_Ioi.inter (hE.preimage (by fun_prop))

private theorem releaseClockPosition_speed (j : ℕ) (t u : ℝ) (E : Set ℝ) :
    clockSpeed B.clock.s j * u ∈ releaseClockPosition B j t E ↔
      u ∈ aboveDelay B.clock.s j ∧ t - u ∈ E := by
  have h : clockSpeed B.clock.s j ≠ 0 := by unfold clockSpeed gain r; positivity
  change (_ ∧ t - (clockSpeed B.clock.s j * u / clockSpeed B.clock.s j) ∈ E) ↔ _
  rw [show clockSpeed B.clock.s j * u / clockSpeed B.clock.s j = u by
    rw [mul_comm, mul_div_cancel_right₀ _ h]]
  rfl

/-- The original left-band detection column with the prescribed
right-leg positive position projection. -/
def releaseClockDetection (B : QG.Canonical.BH.System w f J F)
    (j : ℕ) (t : ℝ) (E : Set ℝ) : Op (B.clock.H j) :=
  (B.clock.join j).right.pull (B.clock.line.X.P (releaseClockPosition B j t E)) *
    ClockEntry.originalJoined B.clock j

private theorem lineFibre_right_position (j : ℕ) {v : (B.clock.H j).E} {y : ℝ → x.H.E}
    (hy : LineFibre B.clock j v y) {S : Set ℝ} (hS : MeasurableSet S) :
    LineFibre B.clock j ((B.clock.join j).right.pull (B.clock.line.X.P S) v) (S.indicator y) := by
  let P := (B.clock.join j).right.pull (B.clock.line.X.P S)
  have hAdj : P.adjoint = P := by
    dsimp only [P]
    rw [← QG.Witness.pullAdjoint, (B.clock.line.X.symm S hS).adjoint_eq]
  refine ⟨hy.1.indicator hS.nullMeasurableSet, ?_⟩
  intro u a
  change ⟪(B.clock.join j).pair u a, P v⟫_ℂ = _
  rw [← adjoint_inner_left, hAdj]
  change ⟪(B.clock.join j).right.pull (B.clock.line.X.P S) ((B.clock.join j).pair u a), v⟫_ℂ = _
  rw [Split.second, hy.2]
  apply integral_congr_ae
  filter_upwards [B.clock.line.position S hS a] with q hq
  simp only [hq]
  by_cases h : q ∈ S <;> simp [h]

private theorem completedCoeff_original_norm (I : QG.Canonical.BH.Inputs B)
    (j : ℕ) (hj : B.clock.s.floor ≤ j) (v : (B.clock.H j).E) :
    ‖(I.released.completed j hj).coefficient (ClockEntry.originalJoined B.clock j v)‖ =
      ‖ClockEntry.originalJoined B.clock j v‖ := by
  let O := ClockEntry.originalJoined B.clock j
  let K := B.clockEntry.reversal j hj
  have hL := clockBandProject B.clock.data j
  have hO : Body.project O := pullLeftProject (B.clock.join j) hL
  have hZ : K.positiveJoined * O = 0 := by
    have hz : K.positive * bandProject B.clock.data j = 0 := by
      simpa only [star_mul, K.positiveProjection.1.star_eq, hL.1.star_eq, star_zero] using
        congrArg star K.positiveOriginal
    apply onTotal (QG.Witness.pairTotal (B.clock.join j))
    rintro ⟨u, q⟩
    have hu := DFunLike.congr_fun hz u
    simp only [K, O, ClockEntry.Reversal.positiveJoined, ClockEntry.originalJoined,
      mul_apply_eq_comp, Split.first, zero_apply] at *
    rw [hu]
    rw [← inner_self_eq_zero (𝕜 := ℂ), (B.clock.join j).inner]
    simp
  rw [(I.released.completed j hj).norm]
  change ‖(O + K.positiveJoined) (O v)‖ = ‖O v‖
  rw [add_apply, show O (O v) = O v from DFunLike.congr_fun hO.2 v,
    ← mul_apply_eq_comp, hZ, zero_apply, add_zero]

private theorem completedCoeff_shift_read (I : QG.Canonical.BH.Inputs B)
    (j : ℕ) (hj : B.clock.s.floor ≤ j) (t : ℝ) {E : Set ℝ} (hE : MeasurableSet E)
    (v : (B.clock.H j).E) :
    (I.released.completed j hj).coefficient (releaseClockDetection B j t E v) =ᵐ[
        sectionMeasure I (r j)] fun p =>
      if (p.2.1 ∈ aboveDelay B.clock.s j ∧ p ∈ releaseShiftSection t E) ∧ p.1.1.1 = j then
        (I.released.completed j hj).coefficient (ClockEntry.originalJoined B.clock j v) p else 0 := by
  let C := I.released.completed j hj
  let O := ClockEntry.originalJoined B.clock j
  let S := releaseClockPosition B j t E
  let P := (B.clock.join j).right.pull (B.clock.line.X.P S)
  obtain ⟨y, hy⟩ := C.line (O v)
  have hcom : P (O v) = O (P v) :=
    DFunLike.congr_fun (pullLegsCommute (B.clock.join j) (B.clock.line.X.P S)
      (bandProject B.clock.data j)).eq v
  have hcut := lineFibre_right_position j hy (releaseClockPosition_measurable (B := B) j t hE)
  rw [hcom] at hcut
  change C.coefficient (P (O v)) =ᵐ[_] _
  rw [hcom]
  filter_upwards [C.original v y hy, C.original (P v) (S.indicator y) hcut]
    with p hp hq
  rw [hp, hq]
  have hs : clockSpeed B.clock.s j * p.2.1 ∈ S ↔
      p.2.1 ∈ aboveDelay B.clock.s j ∧ p ∈ releaseShiftSection t E :=
    releaseClockPosition_speed (B := B) j t p.2.1 E
  by_cases hJ : p.1.1.1 = j <;> by_cases h : p.2.1 ∈ aboveDelay B.clock.s j ∧
      p ∈ releaseShiftSection t E
  all_goals simp only [hJ, h, and_true, and_false, ite_true, ite_false]
  · simp only [analysed, Set.indicator_of_mem (hs.mpr h)]
  · rw [show analysed B.clock B.Y.Z j (BH.total p.1.1) p.1.1.2.2.1
        (S.indicator y) p.2.1 = 0 by
        simp [analysed, Set.indicator_of_notMem (mt hs.mp h)]]
    rw [map_zero, Pi.zero_apply]


private def releaseShiftDyad (t : ℝ) (E : Set ℝ) (j : ℕ) : Set ReleaseIndex :=
  releaseShiftSection t E ∩ {p | p.1.1.1 = j}

private theorem releaseShiftDyad_measurable (t : ℝ) {E : Set ℝ} (hE : MeasurableSet E) (j : ℕ) :
    MeasurableSet (releaseShiftDyad t E j) :=
  (releaseShiftSection_measurable t hE).inter ((measurable_fst.comp
    (measurable_fst.comp measurable_fst)) (measurableSet_singleton j))

private theorem releaseShiftDyad_norm (I : QG.Canonical.BH.Inputs B) (cal : OnInputs I)
    (R t : ℝ) (v : x.H.E) {E : Set ℝ} (hE : MeasurableSet E) (j : ℕ) :
    let ν := sectionMeasure I R
    let y := (cal.chart R t).pre (cal.terminal.decode R t v)
    (∫⁻ p in releaseShiftDyad t E j, ENNReal.ofReal (‖y p‖ ^ 2) ∂ν) =
      if B.clock.s.floor ≤ j then
        ENNReal.ofReal (‖releaseClockDetection B j t E (blockVector B.clock j v)‖ ^ 2)
      else 0 := by
  intro ν y
  let S := releaseShiftDyad t E j
  have hS : MeasurableSet S := releaseShiftDyad_measurable t hE j
  have hy := (cal.chart R t).resolution v
  by_cases hj : B.clock.s.floor ≤ j
  · rw [ite_eq_left hj]
    let C := I.released.completed j hj
    let q := blockVector B.clock j v
    let W := releaseClockDetection B j t E
    let O := ClockEntry.originalJoined B.clock j
    let P := (B.clock.join j).right.pull (B.clock.line.X.P (releaseClockPosition B j t E))
    have hν : ν = sectionMeasure I (r j) :=
      congrArg (fun m : Measure Front.Fine => m.prod (volume : Measure (ℝ × Space3)))
        (cal.commonMeasure R j)
    have hcomp := completedCoeff_shift_read I j hj t hE q
    have hcomp' : C.coefficient (W q) =ᵐ[ν] _ := hν.symm ▸ hcomp
    have hei : S.indicator y =ᵐ[ν] C.coefficient (W q) := by
      filter_upwards [hy, hcomp'] with p hp hc
      change
        y p = (if hh : B.clock.s.floor ≤ p.1.1.1 then
          if p.2.1 ∈ aboveDelay B.clock.s p.1.1.1 then
            (I.released.completed p.1.1.1 hh).positive true
              (ClockEntry.originalJoined B.clock p.1.1.1 (blockVector B.clock p.1.1.1 v)) p
          else 0
        else 0) at hp
      rw [hc]
      by_cases h : p ∈ S
      · obtain ⟨hs, he⟩ := h
        rw [Set.indicator_of_mem (show p ∈ S from ⟨hs, he⟩), hp]
        change p.1.1.1 = j at he
        subst j
        simp only [hj, dite_true, CompletedInput.positive, ite_true, and_true, hs]
        by_cases hage : p.2.1 ∈ aboveDelay B.clock.s p.1.1.1
        · rw [ite_eq_left hage]
        · rw [ite_eq_right hage]
      · rw [Set.indicator_of_notMem h, ite_eq_right]
        exact fun ht => h ⟨ht.1.2, ht.2⟩
    have hN : ‖C.coefficient (W q)‖ = ‖W q‖ := by
      have hc : W q = O (P q) := DFunLike.congr_fun
        (pullLegsCommute (B.clock.join j) (B.clock.line.X.P (releaseClockPosition B j t E))
          (bandProject B.clock.data j)).eq q
      rw [hc]
      exact completedCoeff_original_norm I j hj (P q)
    change (∫⁻ p in S, ENNReal.ofReal (‖y p‖ ^ 2) ∂ν) = ENNReal.ofReal (‖W q‖ ^ 2)
    calc
      _ = ∫⁻ p, ENNReal.ofReal (‖C.coefficient (W q) p‖ ^ 2) ∂ν := by
        rw [← lintegral_indicator hS]
        apply lintegral_congr_ae
        filter_upwards [hei] with p hp
        rw [← hp]
        by_cases h : p ∈ S <;> simp [h]
      _ = _ := by rw [hν, ← ofReal_norm_sq_L2, hN]
  · rw [ite_eq_right hj]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hy.filter_mono ae_restrict_le, ae_restrict_mem hS] with p hp hz
    have he : p.1.1.1 = j := hz.2
    rw [hp]
    simp [he, hj]

/-- The recovered-shift mass on the original placement is exactly the
sum of squared native detection projections on the original clock
blocks. The original age entrance and the left band are both retained. -/
theorem releaseShift_placement_eq_detection (I : QG.Canonical.BH.Inputs B) (cal : OnInputs I)
    (R t : ℝ) (v : x.H.E) {E : Set ℝ} (hE : MeasurableSet E) :
    let ν := sectionMeasure I R
    let y := (cal.chart R t).pre (cal.terminal.decode R t v)
    (∫⁻ p in releaseShiftSection t E, ENNReal.ofReal (‖y p‖ ^ 2) ∂ν) =
      ∑' j : {j : ℕ // B.clock.s.floor ≤ j}, ENNReal.ofReal
        (‖releaseClockDetection B j t E (blockVector B.clock j v)‖ ^ 2) := by
  intro ν y
  have he : releaseShiftSection t E = ⋃ j, releaseShiftDyad t E j := by
    ext p
    simp only [mem_iUnion]
    exact ⟨fun hp => ⟨p.1.1.1, hp, rfl⟩, fun ⟨_, hp, _⟩ => hp⟩
  have hdis : Pairwise (fun j k => Disjoint (releaseShiftDyad t E j) (releaseShiftDyad t E k)) := by
    intro j k h
    exact Set.disjoint_left.mpr fun p hp hq => h (hp.2.symm.trans hq.2)
  rw [he, lintegral_iUnion (releaseShiftDyad_measurable t hE) hdis]
  calc
    _ = ∑' j : ℕ, if B.clock.s.floor ≤ j then
          ENNReal.ofReal (‖releaseClockDetection B j t E (blockVector B.clock j v)‖ ^ 2)
        else 0 := tsum_congr (releaseShiftDyad_norm I cal R t v hE)
    _ = _ := by
      let installed : Set ℕ := {j | B.clock.s.floor ≤ j}
      let cost (j : ℕ) := ENNReal.ofReal (‖releaseClockDetection B j t E (blockVector B.clock j v)‖ ^ 2)
      refine Eq.trans ?_ (tsum_subtype installed cost).symm
      apply tsum_congr
      intro j
      by_cases hj : B.clock.s.floor ≤ j
      · rw [ite_eq_left hj, Set.indicator_of_mem (show j ∈ installed from hj)]
      · rw [ite_eq_right hj, Set.indicator_of_notMem (show j ∉ installed from hj)]

/-- The probability of any measured recovered-shift event is the
same sum of original block detection norms. -/
theorem releaseShift_tag_eq_detection (I : QG.Canonical.BH.Inputs B) (cal : OnInputs I)
    (R t : ℝ) (v : x.H.E) {E : Set ℝ} (hE : MeasurableSet E) :
    B.Y.μ t v (releaseShiftEvent E) =
      ∑' j : {j : ℕ // B.clock.s.floor ≤ j}, ENNReal.ofReal
        (‖releaseClockDetection B j t E (blockVector B.clock j v)‖ ^ 2) :=
  (releaseShift_placement_eq_tag I cal R t v hE).symm.trans
    (releaseShift_placement_eq_detection I cal R t v hE)


/-- The two-sided recovered-time tail used by the upper-age bound. -/
def releaseRecoveredTail (anchor width : ℝ) : Set ℝ :=
  {s | width < |s - anchor|}

private theorem releaseRecoveredTail_measurable (anchor width : ℝ) :
    MeasurableSet (releaseRecoveredTail anchor width) :=
  measurableSet_lt measurable_const ((measurable_id.sub_const anchor).abs)

/-- The exact time tail on the literal release coordinates at the
occupied load date. Each term uses the original band and position
detection column for the same incident input. -/
theorem arrival_releaseShiftTail_eq_detection (I : QG.Canonical.BH.Inputs B) (cal : OnInputs I)
    (A : QG.Canonical.BH.Occupation B) (i : Bool) (R : ℝ) (h : A.first ≤ R)
    (v : Letters.E) (anchor width : ℝ) :
    let t := loadTime R
    let u := arrival A i R h v
    let y := (cal.chart R t).pre (cal.terminal.decode R t u)
    let ν := sectionMeasure I R
    (∫⁻ p in releaseShiftTail t anchor width, ENNReal.ofReal (‖y p‖ ^ 2) ∂ν) =
      ∑' j : {j : ℕ // B.clock.s.floor ≤ j}, ENNReal.ofReal
        (‖releaseClockDetection B j t (releaseRecoveredTail anchor width)
          (blockVector B.clock j u)‖ ^ 2) :=
  releaseShift_placement_eq_detection I cal R _ _ (releaseRecoveredTail_measurable anchor width)

private theorem right_pull_mul {H K L : Hilbert} (G : Split H K L) (P Q : Op K) :
    G.right.pull (P * Q) = G.right.pull P * G.right.pull Q := by
  apply onTotal (QG.Witness.pairTotal G)
  rintro ⟨u, v⟩
  simp only [mul_apply_eq_comp, Split.second]

private def clockPositionWeight (B : QG.Canonical.BH.System w f J F) (j : ℕ)
    (t anchor width : ℝ) (n : ℕ) : ℝ → ℂ :=
  (Ioi (3 * Δ B.clock.s j)).indicator fun q =>
    ((min (clockSpeed B.clock.s j * width)
      |q - clockSpeed B.clock.s j * (t-anchor)| ^ n : ℝ) : ℂ)

/-- The bounded moment operator on the native position line, clipped
at the tail threshold in position units. The tested block is exactly
the original left-band column, with the positive age entrance. -/
def releaseClockMoment (B : QG.Canonical.BH.System w f J F) (j : ℕ)
    (t anchor width : ℝ) (n : ℕ) : Op (B.clock.H j) :=
  (B.clock.join j).right.pull
      (B.clock.line.X.bounded (clockPositionWeight B j t anchor width n)) *
    ClockEntry.originalJoined B.clock j

private theorem clockPositionWeight_borel (j : ℕ) (t anchor : ℝ) {width : ℝ}
    (hw : 0 < width) (n : ℕ) :
    IsBoundedBorel (clockPositionWeight B j t anchor width n) := by
  have hSpeed : 0 < clockSpeed B.clock.s j := by unfold clockSpeed gain r; positivity
  let L := clockSpeed B.clock.s j * width
  refine bbInd measurableSet_Ioi ⟨by fun_prop, L^n, ?_⟩
  intro q
  let a := |q - clockSpeed B.clock.s j * (t-anchor)|
  change ‖((min L a ^ n : ℝ) : ℂ)‖ ≤ _
  have hmin : 0 ≤ min L a := le_min (mul_nonneg hSpeed.le hw.le) (abs_nonneg _)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hmin _)]
  exact pow_le_pow_left₀ hmin (min_le_left _ _) n

private theorem clockPositionWeight_on_tail (j : ℕ) (t anchor : ℝ) {width : ℝ}
    (n : ℕ) {q : ℝ} (hq : q ∈ releaseClockPosition B j t (releaseRecoveredTail anchor width)) :
    clockPositionWeight B j t anchor width n q = ((clockSpeed B.clock.s j * width) ^ n : ℝ) := by
  have hSpeed : 0 < clockSpeed B.clock.s j := by unfold clockSpeed gain r; positivity
  let speed := clockSpeed B.clock.s j
  have hTail : width < |t - q / speed - anchor| := hq.2
  have he : |q - speed * (t-anchor)| = speed * |t - q / speed - anchor| := by
    rw [show q - speed * (t-anchor) = -speed * (t - q / speed - anchor) by
      field_simp [show speed ≠ 0 from hSpeed.ne']; ring, abs_mul, abs_neg, abs_of_pos hSpeed]
  rw [clockPositionWeight, Set.indicator_of_mem hq.1, min_eq_left]
  rw [he]
  exact mul_le_mul_of_nonneg_left hTail.le hSpeed.le

private theorem releaseClockDetection_moment_le (j : ℕ) (t anchor : ℝ) {width : ℝ}
    (hw : 0 < width) (n : ℕ) (v : (B.clock.H j).E) :
    ‖releaseClockDetection B j t (releaseRecoveredTail anchor width) v‖ ^ 2 ≤
      ‖releaseClockMoment B j t anchor width n v‖ ^ 2 /
        ((clockSpeed B.clock.s j * width) ^ (2 * n)) := by
  let S := releaseClockPosition B j t (releaseRecoveredTail anchor width)
  let D := B.clock.line.X
  let G := B.clock.join j
  let Q := G.right.pull (D.P S)
  let g := clockPositionWeight B j t anchor width n
  let P := G.right.pull (D.bounded g)
  let C := (clockSpeed B.clock.s j * width) ^ n
  let y := ClockEntry.originalJoined B.clock j v
  have hSpeed : 0 < clockSpeed B.clock.s j := by unfold clockSpeed gain r; positivity
  have hC : 0 < C := pow_pos (mul_pos hSpeed hw) _
  have hS : MeasurableSet S :=
    releaseClockPosition_measurable j t (releaseRecoveredTail_measurable anchor width)
  have hg : IsBoundedBorel g := clockPositionWeight_borel j t anchor hw n
  have he : ind S * g = (C : ℂ) • ind S := by
    funext q
    by_cases hq : q ∈ S
    · simp [ind, hq, g, clockPositionWeight_on_tail j t anchor n hq, C]
    · simp [ind, hq]
  have hx : Q (P y) = (C : ℂ) • Q y := by
    have hD : D.P S * D.bounded g = (C : ℂ) • D.P S := by
      ext u
      rw [mul_apply_eq_comp, ← boundedInd D hS, boundedMul D (indBB hS) hg, he, smul_apply]
      exact boundedSmul D _ (indBB hS) u
    change (G.right.pull (D.P S) * G.right.pull (D.bounded g)) y = _
    rw [← right_pull_mul, hD, map_smul, smul_apply]
  have hn : ‖Q‖ ≤ 1 := by
    refine (QG.Witness.pullNorm G.right.toOperation _).trans ?_
    rw [← boundedInd D hS]
    refine boundedNorm D (indBB hS) zero_le_one ?_
    intro q
    by_cases hq : q ∈ S <;> simp [ind, hq]
  have hle := Q.le_of_opNorm_le hn (P y)
  rw [hx, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC] at hle
  change ‖Q y‖ ^ 2 ≤ ‖P y‖ ^ 2 / _
  rw [show (clockSpeed B.clock.s j * width) ^ (2 * n) = C ^ 2 by
    dsimp [C]
    rw [← pow_mul, Nat.mul_comm 2 n]]
  apply (le_div_iff₀ (pow_pos hC _)).mpr
  have hs := pow_le_pow_left₀ (mul_nonneg hC.le (norm_nonneg _)) hle 2
  rw [one_mul, mul_pow, mul_comm] at hs
  exact hs

/-- A squared moment bound for the recovered-time tail on the literal
occupied load section. The denominator converts the time width to
native position units separately on each installed dyad. -/
theorem arrival_releaseShiftTail_le_moments (I : QG.Canonical.BH.Inputs B) (cal : OnInputs I)
    (A : QG.Canonical.BH.Occupation B) (i : Bool) (R : ℝ) (h : A.first ≤ R)
    (v : Letters.E) (anchor : ℝ) {width : ℝ} (hw : 0 < width) (n : ℕ) :
    let t := loadTime R
    let u := arrival A i R h v
    let y := (cal.chart R t).pre (cal.terminal.decode R t u)
    (∫⁻ p in releaseShiftTail t anchor width, ENNReal.ofReal (‖y p‖ ^ 2) ∂sectionMeasure I R) ≤
      ∑' j : {j : ℕ // B.clock.s.floor ≤ j}, ENNReal.ofReal
        (‖releaseClockMoment B j t anchor width n (blockVector B.clock j u)‖ ^ 2 /
          (clockSpeed B.clock.s j * width) ^ (2 * n)) := by
  dsimp only
  rw [arrival_releaseShiftTail_eq_detection I cal A i R h v anchor width]
  exact ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal
    (releaseClockDetection_moment_le j (loadTime R) anchor hw n
      (blockVector B.clock j (arrival A i R h v)))

/-- A polynomial bound of order one on every fixed normalized squared
moment suffices for arbitrary inverse powers on the cubic-width tail,
uniformly on the occupied incident unit ball. -/
theorem arrival_releaseShiftTail_cubic_rapid_of_moments
    (I : QG.Canonical.BH.Inputs B) (cal : OnInputs I)
    (A : QG.Canonical.BH.Occupation B) (i : Bool) (anchor : ℝ → ℝ)
    (hMoment : ∀ n : ℕ, ∀ᶠ R : ℝ in atTop, ∀ h : A.first ≤ R, ∀ v : Letters.E, ‖v‖ ≤ 1 →
      (∑' j : {j : ℕ // B.clock.s.floor ≤ j}, ENNReal.ofReal
        (‖releaseClockMoment B j (loadTime R) (anchor R) (R ^ 3) n
          (blockVector B.clock j (arrival A i R h v))‖ ^ 2 / clockSpeed B.clock.s j ^ (2 * n))) ≤
        ENNReal.ofReal R) :
    ∀ m : ℕ, ∀ᶠ R : ℝ in atTop, ∀ h : A.first ≤ R, ∀ v : Letters.E, ‖v‖ ≤ 1 →
      let t := loadTime R
      let y := (cal.chart R t).pre (cal.terminal.decode R t (arrival A i R h v))
      (∫⁻ p in releaseShiftTail t (anchor R) (R ^ 3),
        ENNReal.ofReal (‖y p‖ ^ 2) ∂sectionMeasure I R) ≤ ENNReal.ofReal ((R ^ m)⁻¹) := by
  intro m
  let n := m + 1
  filter_upwards [eventually_ge_atTop (1 : ℝ), hMoment n] with R hOne hBound
  intro h v hv
  dsimp only
  have hR : 0 < R := zero_lt_one.trans_le hOne
  let weight : ℝ := (R ^ 3) ^ (2 * n)
  have hWeight : 0 < weight := by dsimp only [weight]; positivity
  let jType := {j : ℕ // B.clock.s.floor ≤ j}
  let moment (j : jType) :=
    ‖releaseClockMoment B j (loadTime R) (anchor R) (R ^ 3) n
      (blockVector B.clock j (arrival A i R h v))‖ ^ 2
  refine (arrival_releaseShiftTail_le_moments I cal A i R h v (anchor R) (pow_pos hR 3) n).trans ?_
  change (∑' j : jType, ENNReal.ofReal
    (moment j / (clockSpeed B.clock.s j * R ^ 3) ^ (2 * n))) ≤ _
  calc
    _ = (∑' j : jType, ENNReal.ofReal (moment j / clockSpeed B.clock.s j ^ (2 * n))) *
          ENNReal.ofReal weight⁻¹ := by
      rw [← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro j
      have hSpeed : 0 < clockSpeed B.clock.s j := by unfold clockSpeed gain r; positivity
      rw [mul_pow, ← div_div]
      change ENNReal.ofReal ((moment j / clockSpeed B.clock.s j ^ (2 * n)) / weight) = _
      rw [div_eq_mul_inv (moment j / clockSpeed B.clock.s j ^ (2 * n)),
        ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) (pow_nonneg hSpeed.le _))]
    _ ≤ ENNReal.ofReal R * ENNReal.ofReal weight⁻¹ := by
      gcongr
      exact hBound h v hv
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul hR.le, ← div_eq_mul_inv]
      apply ENNReal.ofReal_le_ofReal
      rw [← one_div, div_le_div_iff₀ hWeight (pow_pos hR _), one_mul, ← pow_succ',
        show weight = R ^ (3 * (2 * n)) by exact (pow_mul R 3 (2 * n)).symm]
      apply pow_le_pow_right₀ hOne
      dsimp only [n]
      omega

/-- Recovery and the exact occupied transfer compare the two sections using
their common stopped output. This applies to any measurable event in the
original placement, including the late-age source tails. -/
theorem arrivalReleasedSection_event_le_returnChart
    (I : QG.Canonical.BH.Inputs B) (cal : OnInputs I)
    (R : ℝ) (hR : 0 < R) (t : ℝ) (v : x.H.E) (m : ℕ)
    (hTransfer : I.released.transfers R hR t v m) (hRecover : (cal.chart R t).recovers hR v m)
    {S : Set ReleaseIndex} :
    let y := (cal.chart R t).pre (cal.terminal.decode R t v)
    let ν := sectionMeasure I R
    let budget := (R ^ m)⁻¹
    (∫⁻ p in S, ENNReal.ofReal (‖arrivalReleasedSection I R hR t v p‖ ^ 2) ∂ν) ≤
      2 * (∫⁻ p in S, ENNReal.ofReal (‖y p‖ ^ 2) ∂ν) +
      2 * ENNReal.ofReal ((budget + Real.sqrt (2 * budget)) ^ 2) := by
  intro y ν budget
  let P := I.released.placement R
  let working := P.working (f.stopped.symm v)
  let out := (P.output.square working).toLp (P.output.read working)
  let fieldLift := (I.released.releasedField R hR t true).lift ν
  let F := I.released.fourier R true
  let g := arrivalReleasedSection I R hR t v
  obtain ⟨hg, hTarget⟩ := transfer_target_eq_releasedSection I R hR t v m hTransfer
  let released := hg.toLp g
  let returned := fieldLift y
  have hBudget : 0 ≤ budget := by dsimp only [budget]; positivity
  have hOut := norm_sq_releaseBudget releaseGood_measurable (P.output.square working)
    (Classical.choose_spec hTransfer).1
  rw [hTarget] at hOut
  change ENNReal.ofReal (‖out - F released‖ ^ 2) ≤ _ at hOut
  have hOutSq : ‖out - F released‖ ^ 2 ≤ 2 * budget := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) hBudget)).mp
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num only [ENNReal.ofReal_ofNat]
    refine hOut.trans ?_
    have hb := (Classical.choose_spec hTransfer).2.2.2
    change _ ≤ ENNReal.ofReal budget at hb
    refine le_trans ?_ (mul_le_mul_right hb 2)
    let good : Set JointIndex := {a | BH.selected a.1.1 ∧ a.1.2.1 = true ∧
      workingFrequencies a.1.1.1 a.2.1 a.2.2.1}
    let μ : Measure JointIndex := P.labelMeasure.prod volume
    let gErr := ∫⁻ a in good, ENNReal.ofReal
      (‖P.output.read working a - Classical.choose hTransfer a‖ ^ 2) ∂μ
    let left := ∫⁻ a in goodᶜ, ENNReal.ofReal (‖P.output.read working a‖ ^ 2) ∂μ
    let right := ∫⁻ a in goodᶜ, ENNReal.ofReal (‖Classical.choose hTransfer a‖ ^ 2) ∂μ
    let cut := ENNReal.ofReal (‖f.stopped.symm v - working‖ ^ 2)
    change gErr + 2 * left + 2 * right ≤ 2 * (gErr + left + right + cut)
    simp only [mul_add]
    have hgErr : gErr ≤ 2 * gErr := le_mul_of_one_le_left zero_le (by norm_num)
    exact (add_le_add (add_le_add hgErr le_rfl) le_rfl).trans
      (le_add_of_nonneg_right zero_le)
  have hRec : ‖F returned - out‖ ≤ budget := by
    unfold ReturnChart.recovers at hRecover
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans
      ((le_add_of_nonneg_right (norm_nonneg _)).trans
        ((le_add_of_nonneg_right (norm_nonneg _)).trans hRecover))
  have hDist : ‖released - returned‖ ≤ budget + Real.sqrt (2 * budget) := by
    rw [← F.norm_map (released - returned), map_sub]
    grw [norm_sub_le_norm_sub_add_norm_sub (F released) out (F returned)]
    rw [norm_sub_rev (F released) out, norm_sub_rev out (F returned), add_comm]
    exact add_le_add hRec ((Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hOutSq)
  have hReturned : ∀ᵐ p ∂ν, ‖returned p‖ = ‖y p‖ := by
    filter_upwards [(I.released.releasedField R hR t true).coe_lift y] with p hp
    exact (congrArg norm hp).trans (((I.released.releasedField R hR t true).fibre p).norm_map (y p))
  have hPoint : ∀ᵐ p ∂ν.restrict S,
      ENNReal.ofReal (‖g p‖ ^ 2) ≤
        2 * ENNReal.ofReal (‖y p‖ ^ 2) + 2 * ENNReal.ofReal (‖(released - returned) p‖ ^ 2) := by
    apply ae_restrict_of_ae
    filter_upwards [hg.coeFn_toLp, hReturned, Lp.coeFn_sub released returned] with p hp hy hd
    change released p = g p at hp
    rw [← hp, hd, Pi.sub_apply, ← hy]
    have hTri := norm_sub_le_norm_sub_add_norm_sub (released p) (returned p) 0
    simp only [sub_zero] at hTri
    have hSquare := pow_le_pow_left₀ (norm_nonneg _) hTri 2
    have hEstimate : ‖released p‖ ^ 2 ≤ 2 * ‖returned p‖ ^ 2 + 2 * ‖released p - returned p‖ ^ 2 := by
      nlinarith only [hSquare, sq_nonneg (‖returned p‖ - ‖released p - returned p‖)]
    apply (ENNReal.ofReal_le_ofReal hEstimate).trans_eq
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hMeas : AEMeasurable (fun p => 2 * ENNReal.ofReal (‖y p‖ ^ 2)) (ν.restrict S) :=
    aemeasurable_const.mul (((Lp.memLp y).restrict S).aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal
  change (∫⁻ p in S, ENNReal.ofReal (‖g p‖ ^ 2) ∂ν) ≤ _
  refine (lintegral_mono_ae hPoint).trans ?_
  rw [lintegral_add_left' hMeas, lintegral_const_mul' _ _ (by norm_num),
    lintegral_const_mul' _ _ (by norm_num)]
  gcongr
  calc
    _ ≤ ∫⁻ p, ENNReal.ofReal (‖(released - returned) p‖ ^ 2) ∂ν :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal (‖released - returned‖ ^ 2) := (ofReal_norm_sq_L2 _).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hDist 2)

/-- The late-age omission on the literal positive release is bounded by
the original mass and shift tag probabilities and one recovery/transfer
error. The estimate uses the uncut admitted section throughout. -/
theorem arrivalReleasedSection_lateAge_le_tag_tails
    (I : QG.Canonical.BH.Inputs B) (cal : OnInputs I)
    (R : ℝ) (hR : 0 < R) (v : x.H.E) (m : ℕ)
    (hTransfer : I.released.transfers R hR (loadTime R) v m)
    (hRecover : (cal.chart R (loadTime R)).recovers hR v m)
    {anchor width : ℝ} (hAnchor : 0 ≤ anchor) (hWidth : width ≤ R ^ 3) :
    let t := loadTime R
    let ν := sectionMeasure I R
    let budget := (R ^ m)⁻¹
    (∫⁻ p in releaseLateAges, ENNReal.ofReal (‖arrivalReleasedSection I R hR t v p‖ ^ 2) ∂ν) ≤
      2 * (B.Y.μ t v {l | M l < 9 * R / 10} + B.Y.μ t v (releaseShiftEvent (releaseRecoveredTail anchor width))) +
      2 * ENNReal.ofReal ((budget + Real.sqrt (2 * budget)) ^ 2) := by
  intro t ν budget
  let y := (cal.chart R t).pre (cal.terminal.decode R t v)
  refine (arrivalReleasedSection_event_le_returnChart I cal R hR t v m hTransfer hRecover).trans ?_
  have hLate :
      (∫⁻ p in releaseLateAges, ENNReal.ofReal (‖y p‖ ^ 2) ∂ν) ≤
        (∫⁻ p in releaseLowMass (9 * R / 10), ENNReal.ofReal (‖y p‖ ^ 2) ∂ν) +
        (∫⁻ p in releaseShiftTail t anchor width, ENNReal.ofReal (‖y p‖ ^ 2) ∂ν) :=
    (lintegral_mono_set (releaseLateAges_subset_load hR hAnchor hWidth)).trans (lintegral_union_le _ _ _)
  rw [releaseLowMass_placement_eq_tag I cal R t v] at hLate
  have hShift := releaseShift_placement_eq_tag I cal R t v (releaseRecoveredTail_measurable anchor width)
  change (∫⁻ p in releaseShiftTail t anchor width, ENNReal.ofReal (‖y p‖ ^ 2) ∂ν) = _ at hShift
  rw [hShift] at hLate
  exact add_le_add (mul_le_mul_right hLate 2) le_rfl

end QG.Scalar.Records
