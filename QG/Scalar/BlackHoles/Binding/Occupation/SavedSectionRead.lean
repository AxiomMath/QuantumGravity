import QG.Scalar.BlackHoles.Binding.Occupation.SavedReserveSelection
import QG.Spectral.Continuous

/-! The contractive section read for the physical switched mass and fraction
labels, on the original delay-restricted measure. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Recognition
open QG.ScalarModel.BH hiding LineFibre analyse analysed blockVector
open QG.Canonical.BH (LineFibre analyse analysed blockVector)
open QG.Scalar.Binding.SavedReserveSelection
open scoped Classical ComplexConjugate ENNReal InnerProductSpace Topology

namespace QG.Scalar.Binding.SavedSectionRead

open private memLp_two_iff from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceFubini
open private enorm_sq_eq_lintegral from QG.Scalar.BlackHoles.Binding.Occupation.SavedReserveSelection

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} (B : QG.Canonical.BH.System w f J F)

private abbrev Labels := ℤ × ℕ

private abbrev ageMeasure (s : Schedule) (j : ℕ) : Measure ℝ :=
  volume.restrict {u | 3 * Δ s j < clockSpeed s j * u}

private abbrev mass (j : ℕ) (p : Labels) : ℝ :=
  (p.1 : ℝ) * BH.weight B.clock.s j

private abbrev fraction (j : ℕ) (p : Labels) : ℝ :=
  (p.2 : ℝ) * B.clock.s.ζ j

private abbrev admitted (j : ℕ) (p : Labels) : Prop :=
  0 < mass B j p ∧ fraction B j p ≤ 1 / 8

private theorem speed_ne_zero (j : ℕ) : clockSpeed B.clock.s j ≠ 0 := by
  unfold clockSpeed gain r
  positivity

private theorem scaledLine_memLp {j : ℕ} {y : ℝ → x.H.E} (hy : MemLp y 2 volume) :
    MemLp (fun u => y (clockSpeed B.clock.s j * u)) 2 volume := by
  refine MemLp.comp_of_map ?_ ((measurable_const.mul measurable_id).aemeasurable)
  rw [Real.map_volume_mul_left (speed_ne_zero B j)]
  exact hy.smul_measure ENNReal.ofReal_ne_top

private def regular (u : ℝ) : Op x.H := B.clock.data.C.bounded (forward 1 (-u))

private theorem regular_bound (u : ℝ) : ‖regular B u‖ ≤ 1 :=
  boundedNorm _ (forwardBB 1 (-u)) zero_le_one fun e => (forwardNorm 1 (-u) e).le

private theorem regular_continuous : Continuous (fun q : ℝ × x.H.E => regular B q.1 q.2) := by
  have horbit (z : x.H.E) : Continuous (fun u : ℝ => regular B u z) := by
    have h := QG.Spectral.continuousBoundedOrbit B.clock.data.C z (f := forward 1)
      (by unfold Function.uncurry forward; fun_prop) zero_le_one
      (fun t e => (forwardNorm 1 t e).le)
    exact h.comp continuous_neg
  apply continuous_iff_continuousAt.mpr
  intro q
  exact movingInput (fun r : ℝ × x.H.E => regular_bound B r.1)
    (fun z => ((horbit z).comp continuous_fst).tendsto q) (continuous_snd.tendsto q)

private theorem regular_apply_le (u : ℝ) (z : x.H.E) : ‖regular B u z‖ ≤ ‖z‖ :=
  ((regular B u).le_opNorm z).trans
    ((mul_le_mul_of_nonneg_right (regular_bound B u) (norm_nonneg z)).trans_eq (one_mul ‖z‖))

private theorem regular_measurable {Y : ℝ → x.H.E} (hY : AEStronglyMeasurable Y volume) :
    AEStronglyMeasurable (fun u => regular B u (Y u)) volume := by
  have hp : AEStronglyMeasurable (fun u : ℝ => (u, Y u)) volume :=
    aestronglyMeasurable_id.prodMk hY
  have h := (regular_continuous B).comp_aestronglyMeasurable hp
  change AEStronglyMeasurable
    ((fun q : ℝ × x.H.E => regular B q.1 q.2) ∘ fun u => (u, Y u)) volume
  exact h

private theorem regular_memLp {Y : ℝ → x.H.E} (hY : MemLp Y 2 volume) :
    MemLp (fun u => regular B u (Y u)) 2 volume :=
  hY.mono (regular_measurable B hY.aestronglyMeasurable)
    (ae_of_all _ fun u => regular_apply_le B u (Y u))

/-- Each actual analysed coefficient is square integrable on the full time
line. The bounded analysis operator can be fixed separately for each label. -/
theorem analysed_memLp (j : ℕ) (b z : ℝ) {y : ℝ → x.H.E} (hy : MemLp y 2 volume) :
    MemLp (analysed B.clock B.Y.Z j b z y) 2 volume := by
  let Y : ℝ → x.H.E := fun u => regular B u (y (clockSpeed B.clock.s j * u))
  let A : Op x.H := analyse B.clock B.Y.Z j b z
  have hY : MemLp Y 2 volume := regular_memLp B (scaledLine_memLp B (j := j) hy)
  have hA : MemLp (A ∘ Y) 2 volume := A.comp_memLp' hY
  change MemLp (Real.sqrt (clockSpeed B.clock.s j) • (A ∘ Y)) 2 volume
  exact hA.const_smul (Real.sqrt (clockSpeed B.clock.s j))

private theorem switched_congr (j : ℕ) {y z : ℝ → x.H.E} (h : y =ᵐ[volume] z) :
    switchedSection B.clock B.Y.Z j y =ᵐ[sectionMeasure B.clock.s j]
      switchedSection B.clock B.Y.Z j z := by
  have hscale := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (speed_ne_zero B j)).ae h
  have hage : ∀ᵐ u ∂ageMeasure B.clock.s j,
      y (clockSpeed B.clock.s j * u) = z (clockSpeed B.clock.s j * u) :=
    hscale.filter_mono ae_restrict_le
  have hprod := (Measure.quasiMeasurePreserving_snd
    (μ := (Measure.count : Measure Labels)) (ν := ageMeasure B.clock.s j)).ae hage
  filter_upwards [hprod] with a ha
  simp only [switchedSection, analysed, ha]

private theorem switched_measurable (j : ℕ) {y : ℝ → x.H.E} (hy : MemLp y 2 volume) :
    AEStronglyMeasurable (switchedSection B.clock B.Y.Z j y) (sectionMeasure B.clock.s j) := by
  let y₀ := hy.aestronglyMeasurable.mk y
  have hY : StronglyMeasurable (fun u : ℝ => y₀ (clockSpeed B.clock.s j * u)) :=
    hy.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
      (measurable_const.mul measurable_id)
  have hp (p : Labels) : StronglyMeasurable
      (fun u : ℝ => switchedSection B.clock B.Y.Z j y₀ (p,u)) := by
    by_cases h : admitted B j p
    · simp only [switchedSection, ite_eq_left h, analysed]
      exact ((analyse B.clock B.Y.Z j (mass B j p) (fraction B j p)).continuous.comp_stronglyMeasurable
        (regular_continuous B |>.comp_stronglyMeasurable (stronglyMeasurable_id.prodMk hY))).const_smul _
    · simp only [switchedSection, ite_eq_right h, stronglyMeasurable_const]
  have hwhole : StronglyMeasurable (switchedSection B.clock B.Y.Z j y₀) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun _ => continuous_of_discreteTopology) hp
  exact hwhole.aestronglyMeasurable.congr (switched_congr B j hy.aestronglyMeasurable.ae_eq_mk).symm

private def tagEvent (j : ℕ) (p : Labels) : Set Tag :=
  if admitted B j p then
    {l | l.1 = j ∧ BH.total l = mass B j p ∧ l.2.2.1 = fraction B j p}
  else ∅

private theorem tagEvent_measurable (j : ℕ) (p : Labels) : MeasurableSet (tagEvent B j p) := by
  unfold tagEvent
  split_ifs
  · exact (measurableSet_eq_fun measurable_fst measurable_const).inter
      ((measurableSet_eq_fun (by unfold BH.total; fun_prop) measurable_const).inter
        (measurableSet_eq_fun (by fun_prop) measurable_const))
  · exact MeasurableSet.empty

private theorem tagEvent_disjoint (j : ℕ) :
    Pairwise (fun p q => Disjoint (tagEvent B j p) (tagEvent B j q)) := by
  have hW : BH.weight B.clock.s j ≠ 0 := by unfold BH.weight gain r; positivity
  have hz := (B.clock.scales.2.2 j).1.ne'
  intro p q hpq
  apply Set.disjoint_left.mpr
  intro l hp hq
  unfold tagEvent at hp hq
  split_ifs at hp hq with h h'
  · apply hpq
    apply Prod.ext
    · exact_mod_cast mul_right_cancel₀ hW (hp.2.1.symm.trans hq.2.1)
    · exact_mod_cast mul_right_cancel₀ hz (hp.2.2.symm.trans hq.2.2)
  all_goals simp at hp hq

private theorem tagEvent_cover (t : ℝ) (v : x.H.E) (j : ℕ) :
    {l : Tag | l.1 = j} =ᵐ[B.Y.μ t v] ⋃ p : Labels, tagEvent B j p := by
  filter_upwards [(B.Y.actualLaw t v).2.2.1] with l hl
  apply propext
  constructor
  · intro hj
    have hj' : l.1 = j := hj
    obtain ⟨_, hb, ⟨k,hk⟩, n, hn, hz⟩ := hl
    rw [hj'] at hk hn
    let p : Labels := (k,n)
    have hp : admitted B j p := by
      change 0 < (k : ℝ) * BH.weight B.clock.s j ∧ (n : ℝ) * B.clock.s.ζ j ≤ 1 / 8
      rw [← hk, ← hn]
      exact ⟨hb, hz⟩
    exact mem_iUnion.mpr ⟨p, by rw [tagEvent, ite_eq_left hp]; exact ⟨hj', hk, hn⟩⟩
  · intro h
    obtain ⟨p, hp⟩ := mem_iUnion.mp h
    unfold tagEvent at hp
    split_ifs at hp
    · exact hp.1
    · exact False.elim hp

private def line (j : ℕ) (hj : B.clock.s.floor ≤ j) (v : x.H.E) : ℝ → x.H.E :=
  ((B.Y.actualLaw 0 v).2.2.2 j hj).choose

private theorem line_spec (j : ℕ) (hj : B.clock.s.floor ≤ j) (v : x.H.E) :
    LineFibre B.clock j (blockVector B.clock j v) (line B j hj v) :=
  ((B.Y.actualLaw 0 v).2.2.2 j hj).choose_spec.1

private theorem line_mass (j : ℕ) (hj : B.clock.s.floor ≤ j) (v : x.H.E) (p : Labels)
    (hp : admitted B j p) :
    (B.Y.μ 0 v).real (tagEvent B j p) =
      ∫ u, ‖analysed B.clock B.Y.Z j (mass B j p) (fraction B j p) (line B j hj v) u‖ ^ 2
        ∂ageMeasure B.clock.s j := by
  have hl := ((B.Y.actualLaw 0 v).2.2.2 j hj).choose_spec.2
    (mass B j p) hp.1 ⟨p.1, rfl⟩ (fraction B j p) ⟨p.2, rfl, hp.2⟩ univ MeasurableSet.univ
  rw [tagEvent, ite_eq_left hp]
  simpa only [mem_univ, and_true, true_and, line, ageMeasure] using hl

private theorem lintegral_switched (j : ℕ) (hj : B.clock.s.floor ≤ j) (v : x.H.E) :
    (∫⁻ a, ‖switchedSection B.clock B.Y.Z j (line B j hj v) a‖ₑ ^ (2 : ℕ)
      ∂sectionMeasure B.clock.s j) = B.Y.μ 0 v {l | l.1 = j} := by
  let _ : IsFiniteMeasure (B.Y.μ 0 v) := (B.Y.actualLaw 0 v).1
  have hm := (switched_measurable B j (line_spec B j hj v).1).enorm.pow_const (2 : ℕ)
  rw [sectionMeasure, lintegral_prod _ hm, lintegral_count,
    measure_congr (tagEvent_cover B 0 v j), measure_iUnion (tagEvent_disjoint B j) (tagEvent_measurable B j)]
  apply tsum_congr
  intro p
  by_cases hp : admitted B j p
  · have hg := (analysed_memLp B j (mass B j p) (fraction B j p) (line_spec B j hj v).1).mono_measure
      (Measure.restrict_le_self (s := {u | 3 * Δ B.clock.s j < clockSpeed B.clock.s j * u}))
    have he := ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg)
      (ae_of_all _ fun u => sq_nonneg ‖analysed B.clock B.Y.Z j (mass B j p) (fraction B j p)
        (line B j hj v) u‖)
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ (tagEvent B j p))]
    change _ = ENNReal.ofReal ((B.Y.μ 0 v).real (tagEvent B j p))
    rw [line_mass B j hj v p hp, he]
    simp only [switchedSection, ite_eq_left hp, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  · simp only [switchedSection, ite_eq_right hp, tagEvent, measure_empty, enorm_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0), lintegral_zero]

private theorem section_memLp (j : ℕ) (hj : B.clock.s.floor ≤ j) (v : x.H.E) :
    MemLp (switchedSection B.clock B.Y.Z j (line B j hj v)) 2 (sectionMeasure B.clock.s j) := by
  let _ : IsFiniteMeasure (B.Y.μ 0 v) := (B.Y.actualLaw 0 v).1
  apply (memLp_two_iff (switched_measurable B j (line_spec B j hj v).1)).mpr
  rw [lintegral_switched B j hj v]
  exact measure_lt_top _ _

private def value (j : ℕ) (hj : B.clock.s.floor ≤ j) (v : x.H.E) :
    Lp x.H.E 2 (sectionMeasure B.clock.s j) :=
  (section_memLp B j hj v).toLp _

private theorem value_ae (j : ℕ) (hj : B.clock.s.floor ≤ j) (v : x.H.E) :
    value B j hj v =ᵐ[sectionMeasure B.clock.s j]
      switchedSection B.clock B.Y.Z j (line B j hj v) :=
  (section_memLp B j hj v).coeFn_toLp


private theorem line_test_integrable {y : ℝ → x.H.E} (hy : MemLp y 2 volume)
    (u : x.H.E) (a : B.clock.line.H.E) :
    Integrable (fun t => conj (B.clock.line.Y a t) * ⟪u,y t⟫_ℂ) := by
  have hY : MemLp (fun t => conj (B.clock.line.Y a t)) 2 volume := by
    simpa only [RCLike.inner_apply, one_mul] using
      ((B.clock.line.inner a a).1.inner_const (𝕜 := ℂ) (1 : ℂ))
  exact hY.integrable_mul (hy.const_inner u)

private theorem line_add {j : ℕ} {v v' : x.H.E} {y y' : ℝ → x.H.E}
    (hy : LineFibre B.clock j (blockVector B.clock j v) y)
    (hy' : LineFibre B.clock j (blockVector B.clock j v') y') :
    LineFibre B.clock j (blockVector B.clock j (v + v')) (fun t => y t + y' t) := by
  refine ⟨hy.1.add hy'.1, ?_⟩
  intro u a
  rw [show blockVector B.clock j (v + v') = blockVector B.clock j v + blockVector B.clock j v'
    by simp only [blockVector, map_add], inner_add_right, hy.2, hy'.2,
    ← integral_add (line_test_integrable B hy.1 u a) (line_test_integrable B hy'.1 u a)]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by simp only [inner_add_right, mul_add]

private theorem line_smul {j : ℕ} {v : x.H.E} {y : ℝ → x.H.E}
    (hy : LineFibre B.clock j (blockVector B.clock j v) y) (d : ℂ) :
    LineFibre B.clock j (blockVector B.clock j (d • v)) (fun t => d • y t) := by
  refine ⟨hy.1.const_smul d, ?_⟩
  intro u a
  rw [show blockVector B.clock j (d • v) = d • blockVector B.clock j v by
    simp only [blockVector, map_smul], inner_smul_right, hy.2, ← smul_eq_mul, ← integral_smul]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by simp only [inner_smul_right, smul_eq_mul]; ring

private def valueLinear (j : ℕ) (hj : B.clock.s.floor ≤ j) :
    x.H.E →ₗ[ℂ] Lp x.H.E 2 (sectionMeasure B.clock.s j) where
  toFun := value B j hj
  map_add' v v' := by
    have he := lineFibre_unique B.clock j (line_spec B j hj (v+v'))
      (line_add B (line_spec B j hj v) (line_spec B j hj v'))
    apply Lp.ext
    filter_upwards [value_ae B j hj (v+v'), value_ae B j hj v, value_ae B j hj v',
      Lp.coeFn_add (value B j hj v) (value B j hj v'), switched_congr B j he] with a h hv hv' hsum hs
    rw [h, hsum, Pi.add_apply, hv, hv', hs]
    dsimp only [switchedSection]
    split_ifs <;> simp only [analysed, map_add, smul_add, add_zero]
  map_smul' d v := by
    have he := lineFibre_unique B.clock j (line_spec B j hj (d • v))
      (line_smul B (line_spec B j hj v) d)
    apply Lp.ext
    filter_upwards [value_ae B j hj (d • v), value_ae B j hj v,
      Lp.coeFn_smul d (value B j hj v), switched_congr B j he] with a h hv hsmul hs
    rw [RingHom.id_apply, h, hsmul, Pi.smul_apply, hv, hs]
    dsimp only [switchedSection]
    split_ifs <;> simp only [analysed, map_smul, smul_comm (Real.sqrt _), smul_zero]

private theorem value_norm_sq (j : ℕ) (hj : B.clock.s.floor ≤ j) (v : x.H.E) :
    ‖value B j hj v‖ ^ 2 = (B.Y.μ 0 v).real {l | l.1 = j} := by
  have he : ENNReal.ofReal (‖value B j hj v‖ ^ 2) = B.Y.μ 0 v {l | l.1 = j} := calc
    _ = ‖value B j hj v‖ₑ ^ (2 : ℕ) := by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ = ∫⁻ a, ‖switchedSection B.clock B.Y.Z j (line B j hj v) a‖ₑ ^ (2 : ℕ)
        ∂sectionMeasure B.clock.s j := by
      rw [enorm_sq_eq_lintegral]
      apply lintegral_congr_ae
      filter_upwards [value_ae B j hj v] with a ha
      rw [ha]
    _ = _ := lintegral_switched B j hj v
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _), measureReal_def] using congrArg ENNReal.toReal he

/-- The exact switched read is a contraction. The canonical read law is
required above the schedule floor, and the map is zero below it. -/
def read (j : ℕ) : x.H.E →L[ℂ] Lp x.H.E 2 (sectionMeasure B.clock.s j) :=
  if hj : B.clock.s.floor ≤ j then
    (valueLinear B j hj).mkContinuous 1 fun v => by
      rw [one_mul]
      change ‖value B j hj v‖ ≤ ‖v‖
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [value_norm_sq]
      let _ : IsFiniteMeasure (B.Y.μ 0 v) := (B.Y.actualLaw 0 v).1
      exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))).trans
        (B.Y.actualLaw 0 v).2.1
  else 0

/-- The exact fibre read required by `CompactSections.of_read`. -/
theorem read_exact (j : ℕ) (hj : B.clock.s.floor ≤ j) (v : x.H.E) :
    ∃ y : ℝ → x.H.E, LineFibre B.clock j (blockVector B.clock j v) y ∧
      read B j v =ᵐ[sectionMeasure B.clock.s j] switchedSection B.clock B.Y.Z j y := by
  rw [read, dite_eq_left hj]
  exact ⟨line B j hj v, line_spec B j hj v, value_ae B j hj v⟩

/-- The squared norm is the actual mass of the full dyad at the reference date. -/
theorem read_norm_sq (j : ℕ) (hj : B.clock.s.floor ≤ j) (v : x.H.E) :
    ‖read B j v‖ ^ 2 = (B.Y.μ 0 v).real {l | l.1 = j} := by
  rw [read, dite_eq_left hj]
  exact value_norm_sq B j hj v

end QG.Scalar.Binding.SavedSectionRead
