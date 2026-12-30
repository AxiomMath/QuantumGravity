import QG.Scalar.BlackHoles.Binding.Occupation.NativeFront
import QG.Scalar.BlackHoles.Binding.Occupation.NativeHats

/-! A common native carrier with the exact dyadic mass aperture, including
the original entered laws, the added directions and the reversed labels. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Recognition
open QG.ScalarModel.BH hiding LineFibre analyse analysed bandProject blockVector
open QG.Canonical.BH (analysed bandProject)
open QG.Canonical.Aperture (massRange)
open QG.Canonical.ReleasedColumn (atAge)
open QG.Scalar.Microscopic.ClockAnalysisDilation (Keys tent_zero_of_abs_ge)
open QG.Scalar.Barriers (incidentFrontMeasure)
open scoped Classical

namespace QG.Scalar.Binding.NativeWindow

open private band_law_support from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockAnalysisDilation
open private measurable_frontRedated measurable_frontReverse from
  QG.Scalar.BlackHoles.Barriers.Apertures.IncidentFrontMeasure

private theorem spacing (s : Schedule) {j : ℕ} (hj : 10 ≤ j) :
    (5/4 : ℝ) * BH.weight s j ≤ r j / 20 := by
  have hr : 1024 ≤ r j := by
    unfold r
    simpa only [show (2 : ℝ)^10 = 1024 by norm_num] using
      pow_le_pow_right₀ (show 1 ≤ (2 : ℝ) by norm_num) hj
  have hn : 0 ≤ r j := by linarith
  have hw : BH.weight s j ≤ Real.sqrt (r j) := by
    unfold BH.weight gain
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn, Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    push_cast
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) (s.m j)]
  have hroot : 25 ≤ Real.sqrt (r j) := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hn]
    linarith
  nlinarith only [hw, mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg (r j)), Real.sq_sqrt hn]

theorem tent_zero (s : Schedule) {j : ℕ} (hj : 10 ≤ j) {b e : ℝ}
    (hb : b ∉ massRange j) (he : e ∈ Icc (r j/2) (2*r j)) :
    tent ((e - b) / BH.weight s j) = 0 := by
  have hw : 0 < BH.weight s j := by unfold BH.weight gain r; positivity
  have ht := spacing s hj
  apply tent_zero_of_abs_ge
  rw [abs_div, abs_of_pos hw, le_div_iff₀ hw]
  by_contra! h
  obtain ⟨h₁, h₂⟩ := abs_lt.mp h
  apply hb
  constructor <;> linarith only [he.1, he.2, ht, h₁, h₂]

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
    {F : Barrier} (B : Canonical.BH.System w f J F)

/-- The actual two-resolution row vanishes for every input whenever
the mass centre lies outside the aperture on a high dyad. -/
theorem analysed_zero {j : ℕ} (hj : 10 ≤ j) {b : ℝ} (hb : b ∉ massRange j)
    (z : ℝ) (y : ℝ → x.H.E) (u : ℝ) :
    analysed B.clock B.Y.Z j b z y u = 0 := by
  let C := B.clock.data.C
  let A := C.bounded (fun e => (tent ((e-b)/BH.weight B.clock.s j) : ℂ))
  have hz (v : x.H.E) : A (bandProject B.clock.data j v) = 0 := by
    have h := boundedCongr C (v := bandProject B.clock.data j v)
      (NativeHats.tent_affine_boundedBorel b (BH.weight B.clock.s j)) (indBB MeasurableSet.empty)
    rw [boundedInd C MeasurableSet.empty] at h
    refine (h ?_).trans ((lawZero C MeasurableSet.empty _).mp measure_empty)
    filter_upwards [band_law_support B j v] with e he
    simp only [tent_zero B.clock.s hj hb he, Complex.ofReal_zero, ind, indicator_empty]
  simp only [analysed, Canonical.BH.analyse, mul_apply_eq_comp,
    show ∀ v, B.clock.data.C.bounded (fun e => (tent ((e-b)/BH.weight B.clock.s j) : ℂ))
      (bandProject B.clock.data j v) = 0 from hz, map_zero, smul_zero]

/-- Keep the low finitely many dyads in full. -/
def window : Set Tag := {l | 10 ≤ l.1 → BH.total l ∈ massRange l.1}

theorem window_measurable : MeasurableSet window := by
  have h : window = ⋂ j : ℕ, {l : Tag | l.1 = j ∧ 10 ≤ j}ᶜ ∪
      {l | BH.total l ∈ massRange j} := by
    ext l
    simp only [window, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
    constructor
    · rintro hl j
      by_cases hj : l.1 = j ∧ 10 ≤ j
      · exact Or.inr (by rw [← hj.1]; exact hl (hj.1.symm ▸ hj.2))
      · exact Or.inl hj
    · intro hl h
      exact (hl l.1).resolve_left fun hn => hn ⟨rfl,h⟩
  rw [h]
  apply MeasurableSet.iInter
  intro j
  have hmass : MeasurableSet (massRange j) := measurableSet_Icc
  have hconst : MeasurableSet (fun _ : Tag => 10 ≤ j) := measurableSet_le measurable_const measurable_const
  have hkey : MeasurableSet {l : Tag | l.1 = j} := measurable_fst (measurableSet_singleton j)
  exact (hkey.inter hconst).compl.union ((measurable_fst.comp measurable_snd) hmass)

private theorem key_window (t : ℝ) (v : x.H.E) (j : ℕ) (k : Keys B j) :
    ∀ᵐ l ∂B.Y.μ t v, l.1 = j → BH.total l = k.val.1 → l.2.2.1 = k.val.2 → l ∈ window := by
  have law := B.Y.actualLaw t v
  by_cases hj : B.clock.s.floor ≤ j ∧ 10 ≤ j
  · by_cases hb : k.val.1 ∈ massRange j
    · exact ae_of_all _ fun l he hk _ _ => by rw [he, hk]; exact hb
    let _ := law.1
    obtain ⟨y, _, hy⟩ := law.2.2.2 j hj.1
    have ht := hy k.val.1 k.property.1 k.property.2.1 k.val.2 k.property.2.2 univ MeasurableSet.univ
    simp only [analysed_zero B hj.2 hb, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      integral_zero] at ht
    have hν : B.Y.μ t v {l | l.1 = j ∧ BH.total l = k.val.1 ∧ l.2.2.1 = k.val.2 ∧ shift l ∈ univ} = 0 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real, ht, ENNReal.ofReal_zero]
    apply ae_iff.mpr
    refine measure_mono_null ?_ hν
    intro l hl
    change ¬ (l.1 = j → BH.total l = k.val.1 → l.2.2.1 = k.val.2 → l ∈ window) at hl
    push Not at hl
    exact ⟨hl.1, hl.2.1, hl.2.2.1, mem_univ _⟩
  · filter_upwards [law.2.2.1] with l hl he _ _ h10
    subst j
    exact (hj ⟨hl.1,h10⟩).elim

theorem actual (t : ℝ) (v : x.H.E) : ∀ᵐ l ∂B.Y.μ t v, l ∈ window := by
  have h := ae_all_iff.mpr fun j => ae_all_iff.mpr (key_window B t v j)
  filter_upwards [h, (B.Y.actualLaw t v).2.2.1] with l hl hg
  exact hl l.1 ⟨(BH.total l,l.2.2.1),hg.2⟩ rfl rfl rfl

variable {B} (a : Canonical.BH.Inputs B)

theorem entered (v : x.H.E) : ∀ᵐ q ∂a.read.L.law (a.read.enter v), q.1 ∈ window := by
  have h : ∀ᵐ l ∂(B.Y.μ 0 v).restrict {l | selected l}, l ∈ window :=
    (actual B 0 v).filter_mono (ae_mono Measure.restrict_le_self)
  rw [← a.read.marginal 0 v] at h
  have h' := (ae_map_iff measurable_fst.aemeasurable window_measurable).mp h
  exact (ae_map_iff (measurable_frontRedated 0).aemeasurable
    (measurable_fst window_measurable)).mp h'

variable (μ : Measure Front.Fine)

/-- The common native reference, restricted before adding the free
completion. Its original summand retains every entered vector. -/
def anchor : Measure Front.Fine :=
  (NativeFront.carrier B (incidentFrontMeasure a + μ)).restrict (Prod.fst ⁻¹' window)

instance anchor_finite [IsFiniteMeasure μ] : IsFiniteMeasure (anchor a μ) := by
  unfold anchor
  infer_instance

theorem reverse : MeasurePreserving Front.reverse (anchor a μ) (anchor a μ) :=
  (NativeFront.carrier_reverse B (incidentFrontMeasure a + μ)).restrict_preimage
    (measurable_fst window_measurable)

theorem dominated : anchor a μ ≪ NativeFront.carrier B (incidentFrontMeasure a + μ) :=
  Measure.absolutelyContinuous_of_le Measure.restrict_le_self

theorem entered_dominated (v : x.H.E) : a.read.L.law (a.read.enter v) ≪ anchor a μ := by
  have h := (NativeFront.carrier_entered a μ v).restrict (Prod.fst ⁻¹' window)
  rw [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ q ∂a.read.L.law (a.read.enter v),
    q ∈ Prod.fst ⁻¹' window from entered a v)] at h
  exact h

/-- The same anchor supplies validity and both mass guards uniformly
at every high labelled centre. -/
theorem guard (common : ∀ R, (a.released.placement R).labelMeasure =
      (a.released.placement (r 0)).labelMeasure)
    (h : (a.released.placement (r 0)).labelMeasure ≪ anchor a μ)
    (j : ℕ) (hj : B.clock.s.floor ≤ j) (h10 : 10 ≤ j) :
    ∀ᵐ q ∂(a.released.placement (r j)).labelMeasure, q.1.1 = j → ∀ X,
      let l := atAge q 0 0 X
      Canonical.BH.valid B.clock.s l ∧ BH.total l ∈ Icc (r j / 4) (4 * r j) ∧
        M l ∈ Icc (r j / 4) (4 * r j) := by
  rw [common]
  have hn := (NativeFront.carrier_native B (incidentFrontMeasure a + μ)).filter_mono
    (h.trans (dominated a μ)).ae_le
  have hw : ∀ᵐ q ∂anchor a μ, q.1 ∈ window := ae_restrict_mem (measurable_fst window_measurable)
  filter_upwards [hn, hw.filter_mono h.ae_le] with q hq hw he X
  obtain ⟨_, _, n, hn, hcap⟩ := hq
  subst j
  have hm := hw h10
  dsimp only at hn hcap
  have hpos : 0 ≤ q.1.2.2.1 := by
    rw [hn]
    exact mul_nonneg (Nat.cast_nonneg _) (B.clock.scales.2.2 _).1.le
  have hr : 0 < r q.1.1 := by unfold r; positivity
  have blo : 0.45 * r q.1.1 ≤ BH.total q.1 := hm.1
  have bhi : BH.total q.1 ≤ 2.1 * r q.1.1 := hm.2
  have hlo : (7/8 : ℝ) ≤ 1 - BH.prompt q.1 := by
    linarith only [show BH.prompt q.1 ≤ 1/16 from min_le_right _ _]
  have hhi : 1 - BH.prompt q.1 ≤ 1 := sub_le_self _ (le_min hpos (by norm_num))
  have ht : 0 ≤ BH.total q.1 := by linarith only [blo,hr]
  refine ⟨⟨hj,hm,hpos,hcap⟩, ⟨?_,?_⟩, ?_, ?_⟩
  · exact (show r q.1.1 / 4 ≤ BH.total q.1 by linarith)
  · exact (show BH.total q.1 ≤ 4 * r q.1.1 by linarith)
  · change r q.1.1 / 4 ≤ BH.total q.1 * (1 - BH.prompt q.1)
    linarith only [mul_le_mul_of_nonneg_left hlo ht,blo,hr]
  · change BH.total q.1 * (1 - BH.prompt q.1) ≤ 4 * r q.1.1
    linarith only [mul_le_mul_of_nonneg_left hhi ht,bhi,hr]

end QG.Scalar.Binding.NativeWindow
