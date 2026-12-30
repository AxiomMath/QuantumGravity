import QG.Scalar.BlackHoles.Barriers.Apertures.ActualIncidentRecovery
import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockFibreActions

/-! Native dyad support on the original and completed incident labels. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.IncidentCalibration QG.Canonical.IncidentCalibration.TerminalDecoder
open QG.Canonical.ReleasedColumn (ReleaseIndex)
open QG.Scalar.Barriers QG.Scalar.Microscopic.ReleasedClockResolution
open private clockKeys clockKeys_countable from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockLabelLaw
open private measurable_frontRedated measurable_frontReverse from
  QG.Scalar.BlackHoles.Barriers.Apertures.IncidentFrontMeasure
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.NativeFront

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F} {a : QG.Canonical.BH.Inputs B}

/-- Both entries are registered on the dyad printed on the tag. The
permanent flag and the incident vacuum test play no role in this cut. -/
def tags (B : QG.Canonical.BH.System w f J F) : Set Tag :=
  {l | (BH.total l, l.2.2.1) ∈ clockKeys B l.1}

theorem tags_measurable (B : QG.Canonical.BH.System w f J F) : MeasurableSet (tags B) := by
  let key : Tag → ℝ × ℝ := fun l => (BH.total l, l.2.2.1)
  have hm : Measurable key := by unfold key BH.total; fun_prop
  have h : tags B = ⋃ j : ℕ, {l : Tag | l.1 = j} ∩ key ⁻¹' clockKeys B j := by
    ext l
    simp only [tags, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage]
    exact ⟨fun h => ⟨l.1, rfl, h⟩, by rintro ⟨_, rfl, h⟩; exact h⟩
  rw [h]
  exact MeasurableSet.iUnion fun j =>
    (measurable_fst (measurableSet_singleton j)).inter (hm (clockKeys_countable B j).measurableSet)

theorem tags_subset_partition (B : QG.Canonical.BH.System w f J F) :
    tags B ⊆ incidentFrontPartitionSet B.clock.s := by
  rintro l ⟨_, ⟨k,hk⟩, n, hn, hcap⟩
  refine ⟨(l.1,k,n), Prod.ext hk.symm ?_⟩
  have hpos : 0 ≤ (n : ℝ) * B.clock.s.ζ l.1 :=
    mul_nonneg (Nat.cast_nonneg n) (B.clock.scales.2.2 l.1).1.le
  change min (max (((n : ℤ) : ℝ) * B.clock.s.ζ l.1) 0) (1/8) = l.2.2.1
  rw [Int.cast_natCast, max_eq_left hpos, ← hn, min_eq_left hcap]

theorem actual (B : QG.Canonical.BH.System w f J F) (t : ℝ) (v : x.H.E) :
    ∀ᵐ l ∂B.Y.μ t v, l ∈ tags B :=
  (B.Y.actualLaw t v).2.2.1.mono fun _ hl => hl.2

/-- The marginal of the full fine-label law selects the incident-vacuum
branch. Redating preserves the dyad together with mass and fraction. -/
theorem entered {e : ℝ} {ρ : Measure Mat3} {C : Front.Centre}
    (read : QG.Canonical.BH.Front.Read B e ρ C) (v : x.H.E) :
    ∀ᵐ q ∂read.L.law (read.enter v), q.1 ∈ tags B := by
  have h : ∀ᵐ l ∂(B.Y.μ 0 v).restrict {l | selected l}, l ∈ tags B :=
    (actual B 0 v).filter_mono (ae_mono Measure.restrict_le_self)
  rw [← read.marginal 0 v] at h
  have h' := (ae_map_iff measurable_fst.aemeasurable (tags_measurable B)).mp h
  exact (ae_map_iff (measurable_frontRedated 0).aemeasurable
    (measurable_fst (tags_measurable B))).mp h'

/-- Restrict the fine labels *before* completing the positive space.
The base measure can include the entire spatial multiplicity on both
flags, including additional directions. The cut is independent of
radius, age, centre and the relative variables. -/
def carrier (B : QG.Canonical.BH.System w f J F) (μ : Measure Front.Fine) : Measure Front.Fine :=
  (μ + μ.map Front.reverse).restrict (Prod.fst ⁻¹' tags B)

instance carrier_finite (B : QG.Canonical.BH.System w f J F) (μ : Measure Front.Fine)
    [IsFiniteMeasure μ] : IsFiniteMeasure (carrier B μ) := by
  unfold carrier
  infer_instance

theorem carrier_native (B : QG.Canonical.BH.System w f J F) (μ : Measure Front.Fine) :
    ∀ᵐ q ∂carrier B μ, q.1 ∈ tags B :=
  ae_restrict_mem (measurable_fst (tags_measurable B))

theorem carrier_reverse (B : QG.Canonical.BH.System w f J F) (μ : Measure Front.Fine) :
    MeasurePreserving Front.reverse (carrier B μ) (carrier B μ) := by
  let ν := μ + μ.map Front.reverse
  have rev : MeasurePreserving Front.reverse ν ν := by
    refine ⟨measurable_frontReverse, ?_⟩
    unfold ν
    rw [Measure.map_add _ _ measurable_frontReverse,
      Measure.map_map measurable_frontReverse measurable_frontReverse]
    have h : Front.reverse ∘ Front.reverse = id := by
      funext q
      simp [Function.comp_apply, Front.reverse]
    rw [h, Measure.map_id, add_comm]
  exact rev.restrict_preimage (measurable_fst (tags_measurable B))

theorem carrier_dominates {μ ν : Measure Front.Fine} (h : ν ≪ μ)
    (hk : ∀ᵐ q ∂ν, q.1 ∈ tags B) : ν ≪ carrier B μ := by
  have hμ : μ ≤ μ + μ.map Front.reverse := Measure.le_add_right le_rfl
  have h' := (h.trans (Measure.absolutelyContinuous_of_le hμ)).restrict (Prod.fst ⁻¹' tags B)
  rw [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ q ∂ν, q ∈ Prod.fst ⁻¹' tags B from hk)] at h'
  exact h'

/-- Put the entered front and a common ambient spatial measure on the same native carrier.
This keeps all entered laws for every field vector. -/
theorem carrier_entered (a : QG.Canonical.BH.Inputs B) (μ : Measure Front.Fine) (v : x.H.E) :
    a.read.L.law (a.read.enter v) ≪ carrier B (incidentFrontMeasure a + μ) :=
  carrier_dominates ((incidentFrontLaw_absolutelyContinuous a v).trans
    (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl))) (entered a.read v)

/-- The terminal original read has no mass off the physical grid even
when the underlying measure is enlarged. Both fibre outcomes and the
empty-complement fallback are retained in this assertion. -/
theorem terminal {T : TerminalDecoder a} {R t : ℝ} (C : T.ReturnChart R t) (v : x.H.E) :
    ∀ᵐ p ∂sectionMeasure a R, p.1.1 ∉ tags B → C.pre (T.decode R t v) p = 0 := by
  let D := (tags B)ᶜ
  let y := T.decode R t v
  have hD : MeasurableSet D := (tags_measurable B).compl
  have hNull : (T.labels.law (T.original y)) D = 0 := by
    rw [← T.weights R t v]
    exact ae_iff.mp (actual B t v)
  have hProj : T.labels.P D (T.original y) = 0 := by
    have hm := T.labels.mass (T.original y) D hD
    rw [Measure.real, hNull, ENNReal.toReal_zero] at hm
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hm.symm)
  have hFlags := C.flags D hD y
  rw [hProj, map_zero] at hFlags
  filter_upwards [hFlags, Lp.coeFn_zero x.H.E 2 (sectionMeasure a R)] with p hp hz hbad
  have hTrue : flagged (labelAt t p) true ∈ D := hbad
  have hFalse : flagged (labelAt t p) false ∈ D := hbad
  have hFibre : fibreTest a (labelAt t p) D = 1 := by
    simp only [fibreTest, hTrue, hFalse, ite_true, classified]
    split <;> simp
  rw [hFibre] at hp
  exact hp.symm.trans hz

/-- Same-dyad vanishing on every original joined input, before any
choice of the added positive carrier. -/
theorem original (S : OnInputs a) {j : ℕ} (hj : B.clock.s.floor ≤ j) (v : (B.clock.H j).E) :
    ∀ᵐ p : ReleaseIndex ∂sectionMeasure a (r j), p.1.1.1 = j →
      (BH.total p.1.1, p.1.1.2.2.1) ∉ clockKeys B j →
      lateRead a hj (QG.Canonical.ClockEntry.originalJoined B.clock j v) p = 0 := by
  let y := (f.regular.trans f.particle) (B.clock.put j v)
  let C := S.chart (r j) 0
  have hy : QG.Canonical.BH.blockVector B.clock j y = v := by
    rw [QG.Canonical.BH.blockVector, show (f.regular.trans f.particle).symm y =
      B.clock.put j v from (f.regular.trans f.particle).symm_apply_apply _, QG.Recognition.adjointIso]
  filter_upwards [terminal C y, C.resolution y,
    ReachedPositiveAnalysis.positive_cut a j hj (QG.Canonical.ClockEntry.originalJoined B.clock j v)]
    with p hzero hres hcut hd hbad
  have hoff : p.1.1 ∉ tags B := by
    change (BH.total p.1.1, p.1.1.2.2.1) ∉ clockKeys B p.1.1.1
    rwa [hd]
  subst j
  simp only [dite_eq_left hj, hy] at hres
  exact hcut.trans (hres.symm.trans (hzero hoff))

/-- The full spatial identification of each physical row respects the
same cut, including the separate fallback flag. -/
theorem spatial (S : OnInputs a) (R : ℝ) {j : ℕ} (hj : B.clock.s.floor ≤ j)
    {b z : ℝ} (hb : b ∈ QG.Canonical.Aperture.massRange j)
    (hm : ∃ k : ℤ, b = k * weight B.clock.s j ∧ 0 < b)
    (hz : ∃ n : ℕ, z = n * B.clock.s.ζ j ∧ z ≤ 1/8)
    {v : x.H.E} (hv : ⟪x.o,v⟫_ℂ = 0) :
    ∀ᵐ p ∂(a.released.placement R).labelMeasure.prod (volume : Measure Space3),
      a.released.spatial.full j b z v p ≠ 0 → p.1.1 ∈ tags B := by
  filter_upwards [(S.spatialFlags.resolves R j hj b z hb hm hz v hv).2.1] with p hp hne
  obtain ⟨hd, hb', hz', _⟩ := hp hne
  change (BH.total p.1.1, p.1.1.2.2.1) ∈ clockKeys B p.1.1.1
  rw [hd, hb', hz']
  obtain ⟨k, hk, hpos⟩ := hm
  exact ⟨hpos, ⟨k,hk⟩, hz⟩

/-- A single placement at the anchor is sufficient for all dates and
radii. Absolute continuity also allows an equivalent change of density. -/
theorem raw (S : OnInputs a) {μ : Measure Front.Fine}
    (h : (a.released.placement (r 0)).labelMeasure ≪ carrier B μ) (R : ℝ) :
    ∀ᵐ q ∂(a.released.placement R).labelMeasure, q.1 ∈ tags B := by
  rw [S.commonMeasure R 0]
  exact (carrier_native B μ).filter_mono h.ae_le

/-- The full native support, with the added positive space and its unrestricted
multiplicities on every admitted dyad. -/
theorem nativeKeySupport (S : OnInputs a) {μ : Measure Front.Fine}
    (h : (a.released.placement (r 0)).labelMeasure ≪ carrier B μ)
    {j : ℕ} (hj : B.clock.s.floor ≤ j) : NativeKeySupport a hj := by
  apply nativeKeySupport_of_raw
  filter_upwards [raw S h (r j)] with q hq hd
  rw [← hd]
  exact hq

/-- The literal transfer input on the same carrier, without restrictions on the input
vector, observation time or launch. -/
theorem transfer (S : OnInputs a) {μ : Measure Front.Fine}
    (h : (a.released.placement (r 0)).labelMeasure ≪ carrier B μ)
    (R t : ℝ) (v : x.H.E) : incidentInputPartitionSupport a R t v := by
  have hRows := incidentReturn_rows_of_raw_partition (a := a) (R := R) (t := t)
    ((raw S h R).mono fun _ hq => tags_subset_partition B hq)
  filter_upwards [hRows] with p hp hOff
  exact incidentTransferInput_zero_off_admission v (fun hAdmit => hOff (hp hAdmit))

theorem occupied (S : OnInputs a) {μ : Measure Front.Fine}
    (h : (a.released.placement (r 0)).labelMeasure ≪ carrier B μ)
    (A : QG.Canonical.BH.Occupation B) : OccupiedInputPartitionColumns a A :=
  fun i _ _ => Eventually.of_forall fun R hR t _ k =>
    transfer S h R t ((A.cols i R hR).atTime t (ket k))

end QG.Scalar.Binding.NativeFront
