import QG.Scalar.BlackHoles.Microscopic.Clocks.ClockHalves
import QG.Scalar.BlackHoles.Binding.Occupation.SavedSlots

/-! Translate the measured shift to the age coordinate of the installed
clock. The same input has the same full law on one dyad at every date. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open scoped Classical ENNReal

namespace QG.Scalar.Microscopic

variable {c : Constants} {x : Realized c} {w : Field x} {J : ℝ} {F : Barrier} {f : Factors x}
variable (B : QG.Canonical.BH.System w f J F)

private def clockKeys (j : ℕ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ (∃ k : ℤ, p.1 = k * weight B.clock.s j) ∧
    ∃ n : ℕ, p.2 = n * B.clock.s.ζ j ∧ p.2 ≤ 1/8}

private theorem clockKeys_countable (j : ℕ) : (clockKeys B j).Countable := by
  apply (Set.countable_range (fun a : ℤ × ℕ =>
    ((a.1 : ℝ) * weight B.clock.s j, (a.2 : ℝ) * B.clock.s.ζ j))).mono
  rintro ⟨b, z⟩ ⟨_, ⟨k, hk⟩, n, hn, _⟩
  exact ⟨(k,n), Prod.ext hk.symm hn.symm⟩

private def labelAge (t : ℝ) (l : Tag) : ScalarModel.BH.IdleLaw.Setting × ℝ :=
  (ScalarModel.BH.IdleLaw.key l, t - shift l)

private theorem labelAge_measurable (t : ℝ) : Measurable (labelAge t) := by
  unfold labelAge ScalarModel.BH.IdleLaw.key BH.total shift
  fun_prop

private def keyEvent (j : ℕ) (p : ℝ × ℝ) (t : ℝ)
    (E : Set (ScalarModel.BH.IdleLaw.Setting × ℝ)) : Set Tag :=
  {l | l.1 = j ∧ BH.total l = p.1 ∧ l.2.2.1 = p.2 ∧ labelAge t l ∈ E}

private theorem keyEvent_measurable (j : ℕ) (p : ℝ × ℝ) (t : ℝ)
    {E : Set (ScalarModel.BH.IdleLaw.Setting × ℝ)} (hE : MeasurableSet E) :
    MeasurableSet (keyEvent j p t E) := by
  refine (measurableSet_eq_fun measurable_fst measurable_const).inter ?_
  exact (measurableSet_eq_fun (by unfold BH.total; fun_prop) measurable_const).inter
    ((measurableSet_eq_fun (by fun_prop) measurable_const).inter (labelAge_measurable t hE))

private theorem analysed_lineFibre_congr {j : ℕ} {z z' : ℝ → x.H.E}
    (h : z =ᵐ[volume] z') (b q : ℝ) :
    Canonical.BH.analysed B.clock B.Y.Z j b q z =ᵐ[volume] Canonical.BH.analysed B.clock B.Y.Z j b q z' := by
  have hSpeed : clockSpeed B.clock.s j ≠ 0 := by
    unfold clockSpeed gain r
    positivity
  have hq := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hSpeed).ae h
  filter_upwards [hq] with u hu
  rw [smul_eq_mul] at hu
  simp only [Canonical.BH.analysed, hu]

private theorem keyEvent_time_invariant {j : ℕ} (hj : B.clock.s.floor ≤ j)
    (p : clockKeys B j) (t t' : ℝ) (v : x.H.E)
    {E : Set (ScalarModel.BH.IdleLaw.Setting × ℝ)} (hE : MeasurableSet E) :
    B.Y.μ t v (keyEvent j p t E) = B.Y.μ t' v (keyEvent j p t' E) := by
  have ht := B.Y.actualLaw t v
  have ht' := B.Y.actualLaw t' v
  let _ : IsFiniteMeasure (B.Y.μ t v) := ht.1
  let _ : IsFiniteMeasure (B.Y.μ t' v) := ht'.1
  obtain ⟨y, hy, he⟩ := ht.2.2.2 j hj
  obtain ⟨y', hy', he'⟩ := ht'.2.2.2 j hj
  let ageEvent := {u : ℝ | ((j,p.val.1,p.val.2),u) ∈ E}
  let shiftEvent (a : ℝ) := (fun u : ℝ => a - u) ⁻¹' ageEvent
  have hs (a : ℝ) : MeasurableSet (shiftEvent a) := by
    apply (measurable_const.sub measurable_id)
    exact (measurable_const.prodMk measurable_id) hE
  have hevent (a : ℝ) : keyEvent j p a E =
      {l | l.1 = j ∧ BH.total l = p.val.1 ∧ l.2.2.1 = p.val.2 ∧ shift l ∈ shiftEvent a} := by
    ext l
    constructor <;> rintro ⟨hj, hb, hc, hh⟩ <;> refine ⟨hj, hb, hc, ?_⟩
    · simpa only [labelAge, ScalarModel.BH.IdleLaw.key, hj, hb, hc, shiftEvent, ageEvent, mem_preimage,
        mem_ofPred_eq] using hh
    · simpa only [labelAge, ScalarModel.BH.IdleLaw.key, hj, hb, hc, shiftEvent, ageEvent, mem_preimage,
        mem_ofPred_eq] using hh
  have hshift (a : ℝ) :
      {u | a-u ∈ shiftEvent a ∧ 3*Δ B.clock.s j < clockSpeed B.clock.s j*u} =
      {u ∈ ageEvent | 3*Δ B.clock.s j < clockSpeed B.clock.s j*u} := by
    ext u
    simp only [shiftEvent, mem_preimage, mem_ofPred_eq]
    rw [show a - (a - u) = u by ring]
  have hreal : (B.Y.μ t v).real (keyEvent j p t E) = (B.Y.μ t' v).real (keyEvent j p t' E) := by
    rw [hevent, hevent, he p.val.1 p.property.1 p.property.2.1 p.val.2 p.property.2.2 _ (hs t),
      he' p.val.1 p.property.1 p.property.2.1 p.val.2 p.property.2.2 _ (hs t'), hshift, hshift]
    apply integral_congr_ae
    filter_upwards [(analysed_lineFibre_congr B (QG.Scalar.Binding.lineFibre_unique B.clock j hy hy')
      p.val.1 p.val.2).filter_mono ae_restrict_le] with u hu
    rw [hu]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal

/-- The pushed-forward age law of `B.Y.μ t v`, restricted to the actual
j-th bin, is independent of the date for every fixed field input. There
is no approximation and the event may depend jointly on both readings. -/
theorem clockLabelLaw_time_invariant {j : ℕ} (hj : B.clock.s.floor ≤ j)
    (t t' : ℝ) (v : x.H.E) {E : Set (ScalarModel.BH.IdleLaw.Setting × ℝ)} (hE : MeasurableSet E) :
    (B.Y.μ t v).real {l | l.1 = j ∧ (ScalarModel.BH.IdleLaw.key l, t - shift l) ∈ E} =
      (B.Y.μ t' v).real {l | l.1 = j ∧ (ScalarModel.BH.IdleLaw.key l, t' - shift l) ∈ E} := by
  change (B.Y.μ t v).real {l | l.1 = j ∧ labelAge t l ∈ E} =
    (B.Y.μ t' v).real {l | l.1 = j ∧ labelAge t' l ∈ E}
  let _ : Countable (clockKeys B j) := (clockKeys_countable B j).to_subtype
  have hcover (a : ℝ) : {l | l.1 = j ∧ labelAge a l ∈ E} =ᵐ[B.Y.μ a v]
      ⋃ p : clockKeys B j, keyEvent j p a E := by
    filter_upwards [(B.Y.actualLaw a v).2.2.1] with l h
    apply propext
    constructor
    · rintro ⟨hj', hE'⟩
      let p : clockKeys B j := ⟨(BH.total l, l.2.2.1), by
        have h' := h.2
        simpa only [clockKeys, mem_ofPred_eq, hj'] using h'⟩
      exact mem_iUnion.mpr ⟨p, hj', rfl, rfl, hE'⟩
    · intro hmem
      rcases mem_iUnion.mp hmem with ⟨p, hj', _, _, hE'⟩
      exact ⟨hj', hE'⟩
  have hdis (a : ℝ) : Pairwise (fun p q : clockKeys B j => Disjoint (keyEvent j p a E) (keyEvent j q a E)) := by
    intro p q hpq
    refine Set.disjoint_left.mpr fun l hp hq => hpq (Subtype.ext ?_)
    exact Prod.ext (hp.2.1.symm.trans hq.2.1) (hp.2.2.1.symm.trans hq.2.2.1)
  rw [measureReal_congr (hcover t), measureReal_congr (hcover t'), measureReal_def, measureReal_def,
    measure_iUnion (hdis t) (fun p => keyEvent_measurable _ _ _ hE),
    measure_iUnion (hdis t') (fun p => keyEvent_measurable _ _ _ hE)]
  exact congrArg ENNReal.toReal (tsum_congr fun p => keyEvent_time_invariant B hj p t t' v hE)

/-- The canonical chart comparison needs to be checked at one reference
date for every field input. The same spectral law then gives every read. -/
theorem clockDiagonal_of_reference {b : Radius} {p : Body.Calibration b}
    {Y : Body.Assignment f p} {T : QG.Canonical.BH.IdleLaw.Table B}
    (D : QG.Canonical.BH.IdleLaw.Placement Y T) (t₀ : ℝ)
    (h₀ : ∀ j ≥ B.clock.s.floor, ∀ v E, MeasurableSet E →
      ((D.sigma j).law (initialLateProjection B j (ScalarModel.BH.IdleLaw.lateInput f v))).real E =
        (B.Y.μ t₀ v).real {l | l.1 = j ∧ (ScalarModel.BH.IdleLaw.key l, t₀ - shift l) ∈ E}) :
    ∀ j ≥ B.clock.s.floor, ∀ t v E, MeasurableSet E →
      ((D.sigma j).law (initialLateProjection B j (ScalarModel.BH.IdleLaw.lateInput f v))).real E =
        (B.Y.μ t v).real {l | l.1 = j ∧ (ScalarModel.BH.IdleLaw.key l, t - shift l) ∈ E} :=
  fun j hj t v E hE => (h₀ j hj v E hE).trans (clockLabelLaw_time_invariant B hj t₀ t v hE)

end QG.Scalar.Microscopic
