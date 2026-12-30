import QG.Scalar.BlackHoles.Barriers.Apertures.IncidentReturnFubini

/-! The original front spectrum admits a finite common measure for its
entered vectors, supported on the mass and fraction rows. -/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open scoped Classical

namespace QG.Scalar.Barriers

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
variable {F : Barrier} {B : QG.Canonical.BH.System w f J F} (a : QG.Canonical.BH.Inputs B)

def incidentFrontPartitionSet (s : Schedule) : Set Tag :=
  (fun l => (total l, l.2.2.1)) ⁻¹' range (incidentPartitionRow s)

private theorem measurableSet_incidentFrontPartitionSet (s : Schedule) :
    MeasurableSet (incidentFrontPartitionSet s) :=
  ((measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    (countable_range _).measurableSet

private theorem clockLaw_ae_incidentFrontPartitionSet (t : ℝ) (v : x.H.E) :
    ∀ᵐ l ∂B.Y.μ t v, l ∈ incidentFrontPartitionSet B.clock.s := by
  filter_upwards [(B.Y.actualLaw t v).2.2.1] with l hl
  obtain ⟨_, _, ⟨k, hk⟩, n, hn, hCap⟩ := hl
  refine ⟨(l.1, k, n), Prod.ext hk.symm ?_⟩
  have hNonneg : 0 ≤ (n : ℝ) * B.clock.s.ζ l.1 :=
    mul_nonneg (Nat.cast_nonneg n) (B.clock.scales.2.2 l.1).1.le
  change min (max (((n : ℤ) : ℝ) * B.clock.s.ζ l.1) 0) (1/8) = l.2.2.1
  rw [Int.cast_natCast, max_eq_left hNonneg, ← hn, min_eq_left hCap]

private theorem measurable_frontRedated (t : ℝ) : Measurable (Front.redated t) := by
  unfold Front.redated BH.total shift centre
  fun_prop

/-- Redating the canonical front law preserves its true mass and fraction
rows. The spectral law on the original unshifted label already has this
support for every entered vector. -/
theorem incidentFrontLaw_ae_partitionRows (v : x.H.E) :
    ∀ᵐ q ∂a.read.L.law (a.read.enter v), q.1 ∈ incidentFrontPartitionSet B.clock.s := by
  have hs := measurableSet_incidentFrontPartitionSet B.clock.s
  have h : ∀ᵐ l ∂(B.Y.μ 0 v).restrict {l | selected l},
      l ∈ incidentFrontPartitionSet B.clock.s :=
    (clockLaw_ae_incidentFrontPartitionSet (B := B) 0 v).filter_mono
    (ae_mono Measure.restrict_le_self)
  rw [← a.read.marginal 0 v] at h
  have h' := (ae_map_iff measurable_fst.aemeasurable hs).mp h
  have h'' := (ae_map_iff (measurable_frontRedated 0).aemeasurable
    (measurable_fst hs)).mp h'
  exact h''.mono fun _ hq => hq

/-- There is one finite reference measure for all entered front vectors.
It is carried by the actual countable mass and fraction rows. -/
theorem exists_incidentFront_measure :
    ∃ μ : Measure Front.Fine, IsFiniteMeasure μ ∧
      (∀ v : x.H.E, a.read.L.law (a.read.enter v) ≪ μ) ∧
      ∀ᵐ q ∂μ, q.1 ∈ incidentFrontPartitionSet B.clock.s := by
  let m (n : ℕ) := a.read.L.law (a.read.enter (denseSeq x.H.E n))
  let _ (n : ℕ) : IsFiniteMeasure (m n) := a.read.L.finite _
  let ρ := Measure.sum m
  obtain ⟨μ, hμ, hρμ, hμρ⟩ := exists_isFiniteMeasure_absolutelyContinuous ρ
  refine ⟨μ, hμ, ?_, ?_⟩
  · intro v
    refine Measure.AbsolutelyContinuous.mk fun S hS hNull => ?_
    have hTerms : ∀ n, m n S = 0 := by
      have hSum : ρ S = 0 := hρμ hNull
      rwa [Measure.sum_apply_of_countable, ENNReal.tsum_eq_zero] at hSum
    have hDense : ∀ n, a.read.L.P S (a.read.enter (denseSeq x.H.E n)) = 0 := by
      intro n
      have h := a.read.L.mass (a.read.enter (denseSeq x.H.E n)) S hS
      change (m n).real S = _ at h
      rw [Measure.real, hTerms n, ENNReal.toReal_zero] at h
      simpa using h.symm
    have hAll : (fun z => a.read.L.P S (a.read.enter z)) = fun _ => 0 :=
      (denseRange_denseSeq x.H.E).equalizer
        ((a.read.L.P S).continuous.comp a.read.enter.continuous) continuous_const (funext hDense)
    let _ := a.read.L.finite (a.read.enter v)
    have hZero : (a.read.L.law (a.read.enter v)).real S = 0 := by
      simpa [congrFun hAll v] using a.read.L.mass (a.read.enter v) S hS
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ S), ← Measure.real, hZero, ENNReal.ofReal_zero]
  · apply ae_iff.mpr
    apply hμρ
    rw [Measure.sum_apply_of_countable, ENNReal.tsum_eq_zero]
    exact fun n => ae_iff.mp (incidentFrontLaw_ae_partitionRows a (denseSeq x.H.E n))

private theorem measurable_frontReverse : Measurable (Front.reverse : Front.Fine → Front.Fine) := by
  unfold Front.reverse
  fun_prop

private def incidentFrontBase : Measure Front.Fine :=
  (exists_incidentFront_measure a).choose

/-- The finite carrier is fixed before the radii and times are chosen.
Adding its reversed measure preserves all entered laws and the row support. -/
def incidentFrontMeasure : Measure Front.Fine :=
  incidentFrontBase a + (incidentFrontBase a).map Front.reverse

instance incidentFrontMeasure_isFinite : IsFiniteMeasure (incidentFrontMeasure a) := by
  let _ : IsFiniteMeasure (incidentFrontBase a) := (exists_incidentFront_measure a).choose_spec.1
  unfold incidentFrontMeasure
  infer_instance

theorem incidentFrontLaw_absolutelyContinuous (v : x.H.E) :
    a.read.L.law (a.read.enter v) ≪ incidentFrontMeasure a :=
  ((exists_incidentFront_measure a).choose_spec.2.1 v).trans
    (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl))

theorem incidentFrontMeasure_ae_partitionRows :
    ∀ᵐ q ∂incidentFrontMeasure a, q.1 ∈ incidentFrontPartitionSet B.clock.s := by
  have h : ∀ᵐ q ∂incidentFrontBase a, q.1 ∈ incidentFrontPartitionSet B.clock.s :=
    (exists_incidentFront_measure a).choose_spec.2.2
  apply ae_add_measure_iff.mpr
  refine ⟨h, (ae_map_iff measurable_frontReverse.aemeasurable
    (measurable_fst (measurableSet_incidentFrontPartitionSet B.clock.s))).mpr ?_⟩
  exact h

theorem incidentFrontMeasure_reverse :
    MeasurePreserving Front.reverse (incidentFrontMeasure a) (incidentFrontMeasure a) := by
  refine ⟨measurable_frontReverse, ?_⟩
  unfold incidentFrontMeasure
  rw [Measure.map_add _ _ measurable_frontReverse,
    Measure.map_map measurable_frontReverse measurable_frontReverse]
  have hInvolution : Front.reverse ∘ Front.reverse = id := by
    funext z
    simp [Function.comp_apply, Front.reverse]
  rw [hInvolution, Measure.map_id, add_comm]

open QG.Canonical.IncidentCalibration QG.Canonical.IncidentCalibration.TerminalDecoder

/-- The physical power-law return estimate for placements on the common
front carrier. The chart and transfer remain those of the supplied decoder. -/
theorem returnChart_recovers_of_frontMeasure {T : TerminalDecoder a} {R t : ℝ}
    (C : T.ReturnChart R t) (hR : 0 < R) (hLarge : 5 ≤ R) (v : x.H.E) (hv : ‖v‖ ≤ 1)
    (m : ℕ) (hCarrier : (a.released.placement R).labelMeasure = incidentFrontMeasure a)
    (hMeasure : ∀ j, (a.released.placement R).labelMeasure = (a.released.placement (r j)).labelMeasure)
    (hTransfer : a.released.transfers R hR t v (4*(m+2))) : C.recovers hR v m := by
  let _ : IsFiniteMeasure (a.released.placement R).labelMeasure :=
    hCarrier.symm ▸ incidentFrontMeasure_isFinite a
  have hSupport : ∀ᵐ q ∂(a.released.placement R).labelMeasure,
      q.1 ∈ incidentFrontPartitionSet B.clock.s := hCarrier.symm ▸ incidentFrontMeasure_ae_partitionRows a
  exact returnChart_recovers_of_countable_rows C hR hLarge v hv m (incidentPartitionRow B.clock.s)
    hMeasure (incidentReturn_rows_of_raw_partition hSupport) hTransfer

end QG.Scalar.Barriers
