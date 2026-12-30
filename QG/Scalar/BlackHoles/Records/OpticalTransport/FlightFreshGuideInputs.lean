import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightFreshGuideSchedule
import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightFreshGuideRetime
import QG.Scalar.BlackHoles.Records.OpticalTransport.Detuned
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! The positive guide inputs give square-integrable packets on the actual lines. -/

noncomputable section

open Set MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape
open QG.Canonical.OldExchange

private theorem count_restrict_line {I : Set ℕ} {j : ℕ} (hj : j ∈ I) :
    ((Measure.count : Measure ℕ).restrict I).restrict {j} = Measure.dirac j := by
  rw [Measure.restrict_restrict (measurableSet_singleton _),
    Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hj)]
  ext S hs
  by_cases h : j ∈ S
  · rw [Measure.restrict_apply hs, Measure.dirac_apply' _ hs,
      Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr h)]
    simp [h]
  · rw [Measure.restrict_apply hs, Measure.dirac_apply' _ hs, Set.inter_singleton_eq_empty.mpr h]
    simp [h]

private theorem insertLine_indicator (j : ℕ) (f : Wave) :
    insertLine j f = ({j} ×ˢ (univ : Set ℝ)).indicator (f ∘ Prod.snd) := by
  ext p
  simp only [insertLine, Function.comp_apply, indicator_apply, mem_prod, mem_singleton_iff,
    mem_univ, and_true]

theorem insertLine_measurable (j : ℕ) {f : Wave} (hf : Measurable f) :
    Measurable (insertLine j f) := by
  rw [insertLine_indicator]
  exact (hf.comp measurable_snd).indicator ((measurableSet_singleton _).prod MeasurableSet.univ)

theorem insertLine_memLp {I : Set ℕ} {j : ℕ} (hj : j ∈ I) {f : Wave} (hf : MemLp f 2 volume) :
    MemLp (insertLine j f) 2 (modes I) := by
  rw [insertLine_indicator, memLp_indicator_iff_restrict
    (((measurableSet_singleton j).prod MeasurableSet.univ).nullMeasurableSet),
    modes, ← Measure.restrict_prod_eq_prod_univ, count_restrict_line hj]
  exact hf.comp_snd (Measure.dirac j)

theorem insertLine_pair_ne (I : Set ℕ) {j k : ℕ} (hjk : j ≠ k) (f g : Wave) :
    pair I (insertLine j f) (insertLine k g) = 0 := by
  apply integral_eq_zero_of_ae
  refine ae_of_all _ fun p => ?_
  by_cases hp : p.1 = j
  · simp [insertLine, hp, hjk]
  · simp [insertLine, hp]

theorem insertLine_pair_of_positiveBand {I : Set ℕ} {j : ℕ} (hj : j ∈ I) {f g : Wave}
    (hf : positiveBand f) (hg : positiveBand g) :
    pair I (insertLine j f) (insertLine j g) = waveGram f g := by
  have he : (fun p : QG.Canonical.OldExchange.Mode => conj (insertLine j f p) * insertLine j g p) =
      ({j} ×ˢ (univ : Set ℝ)).indicator (fun p => conj (f p.2) * g p.2) := by
    ext p
    by_cases hp : p.1 = j <;> simp [insertLine, hp]
  have hm : Measurable (fun p : QG.Canonical.OldExchange.Mode => conj (f p.2) * g p.2) :=
    (Complex.continuous_conj.measurable.comp ((hf.1 0).continuous.measurable.comp measurable_snd)).mul
      ((hg.1 0).continuous.measurable.comp measurable_snd)
  unfold pair waveGram
  rw [he, integral_indicator ((measurableSet_singleton _).prod MeasurableSet.univ),
    modes, ← Measure.restrict_prod_eq_prod_univ, count_restrict_line hj, Measure.dirac_prod,
    integral_map measurable_prodMk_left.aemeasurable hm.aestronglyMeasurable]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro k hk
  have hf0 : f k = 0 := by
    by_contra hn
    exact hk (hf.2.2 (subset_tsupport _ hn))
  simp [hf0]

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t}
variable {E : Base x d R} {P : Tape} {D₀ : Receiver t L P}
variable {Y : Engine E} {U : Lines Y D₀}
variable {oldModes : Amp → Unitary U.guides U.guides} {oldCount : Spectrum U.guides}

private theorem positiveGuide_memLp {f : Wave} (hf : positiveBand f) : MemLp f 2 volume :=
  (hf.1 0).continuous.memLp_of_hasCompactSupport hf.2.1

theorem freshGuidePacket_measurable (A : Guides U oldModes oldCount) (active tail : t.Port → Wave)
    (ha : ∀ u, positiveBand (active u)) (ht : ∀ u, positiveBand (tail u))
    (w : FlightGuideWord t) (i : Fin w.totalDegree) :
    Measurable (freshGuidePacket A active tail w i) := by
  dsimp only [freshGuidePacket]
  split
  · exact insertLine_measurable _ ((ha _).1 0).continuous.measurable
  · exact insertLine_measurable _ ((ht _).1 0).continuous.measurable

theorem freshGuidePacket_memLp (A : Guides U oldModes oldCount) (active tail : t.Port → Wave)
    (ha : ∀ u, positiveBand (active u)) (ht : ∀ u, positiveBand (tail u))
    (w : FlightGuideWord t) (i : Fin w.totalDegree) :
    MemLp (freshGuidePacket A active tail w i) 2 (modes (range A.freshLine)) := by
  dsimp only [freshGuidePacket]
  split
  · exact insertLine_memLp (mem_range_self _) (positiveGuide_memLp (ha _))
  · exact insertLine_memLp (mem_range_self _) (positiveGuide_memLp (ht _))

/-- Positive compactly supported active and tail packets give the original
date-indexed guide rows without separate product-measure hypotheses. -/
def flightPositiveGuideRows {α : Type} (A : Guides U oldModes oldCount) (active tail : α → t.Port → Wave)
    (ha : ∀ q u, positiveBand (active q u)) (ht : ∀ q u, positiveBand (tail q u)) :
    α → (w : FlightGuideWord t) → FlightFreshGuideWave A w :=
  flightFreshGuideRows A active tail
    (fun q => freshGuidePacket_measurable A (active q) (tail q) (ha q) (ht q))
    (fun q => freshGuidePacket_memLp A (active q) (tail q) (ha q) (ht q))

theorem detuned_retime_fresh_all (L : Route t) (hR : 0 < R)
    (hgap : 1 < guideWidth d R * gap d R) (u : t.Port) (q s k : ℝ) (n : ℕ) :
    detuned L u (q + s) n k =
      cis (s * price t u) * (forward 1 s |k| * detuned L u q n k) := by
  by_cases hk : 0 ≤ k
  · exact detuned_retime_fresh L u q s k n hk
  · have hz (q' : ℝ) : detuned L u q' n k = 0 := by
      by_contra hne
      have hpos := (detuned_positiveBand L hR hgap u q' n).2.2 (subset_tsupport _ hne)
      exact hk hpos.le
    rw [hz, hz, mul_zero, mul_zero]

end QG.Scalar.Records
