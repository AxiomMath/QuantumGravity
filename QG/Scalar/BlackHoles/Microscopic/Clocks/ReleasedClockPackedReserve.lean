import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockPackedKeyAge
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Pointwise reserve testing in the exact positive coefficient chart. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Classical ENNReal InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition
open QG.Canonical.ReleasedColumn (completedMomentum)
open QG.Canonical.IncidentCalibration (aboveDelay)
open QG.Canonical.IncidentCalibration.TerminalDecoder (sectionMeasure)

namespace QG.Scalar.Microscopic.ReleasedClockResolution

open ClockAnalysisDilation (Keys label)
open private keyCells_disjoint from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockPhysicalLaw

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {a : QG.Canonical.BH.Inputs B}
  {j : ℕ} {hj : B.clock.s.floor ≤ j}
  [SFinite (a.released.placement (r j)).labelMeasure]

private theorem cut_packedReleased (code : NativeCode a j) (hKeys : NativeKeySupport a hj)
    (g : LateRange a hj) {U : Set ClockAnalysisDilation.ClockLabel} (hU : MeasurableSet U) :
    positiveKeyAgeCut hU (packedReleased code hKeys g) =
      packedReleased code hKeys (lateMask hU g) := by
  apply Subtype.ext
  exact (packedCoefficients_mask code g hU).symm

private theorem cut_inner_keyAge (g b : PackedPositive B j) (k : Keys B j)
    {E : Set ℝ} (hE : MeasurableSet E) :
    ⟪positiveKeyAgeCut ((measurable_snd hE).inter (keyCell_measurable k)) g, b⟫_ℂ =
      ∫ u in E, ⟪packedPositiveKeyAgeCoordinates g k u,
        packedPositiveKeyAgeCoordinates b k u⟫_ℂ ∂lateAgeMeasure B j := by
  let U := Prod.snd ⁻¹' E ∩ keyCell B j k
  have hU : MeasurableSet U := (measurable_snd hE).inter (keyCell_measurable k)
  rw [← packedPositiveKeyAgeCoordinates.inner_map_map, lp.inner_eq_tsum, tsum_eq_single k]
  · rw [L2.inner_def, ← integral_indicator hE]
    apply integral_congr_ae
    filter_upwards [packedPositiveKeyAgeCut_ae hU g k] with u hu
    change packedPositiveKeyAgeCoordinates (positiveKeyAgeCut hU g) k u = _ at hu
    rw [hu]
    have hk : label B j k u ∈ keyCell B j k := rfl
    have hm : label B j k u ∈ U ↔ u ∈ E := ⟨fun h => h.1, fun h => ⟨h,hk⟩⟩
    by_cases he : u ∈ E
    · rw [ite_eq_left (hm.mpr he), indicator_of_mem he]
    · rw [ite_eq_right (fun h => he (hm.mp h)), indicator_of_notMem he]
      simp
  · intro l hl
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [packedPositiveKeyAgeCut_ae hU g l] with u hu
    have hn : label B j l u ∉ U := fun h =>
      (Set.disjoint_left.mp (keyCells_disjoint (B := B) (j := j) hl)) (show
        label B j l u ∈ keyCell B j l from rfl) h.2
    change ⟪packedPositiveKeyAgeCoordinates (positiveKeyAgeCut hU g) l u, _⟫_ℂ = 0
    rw [hu, ite_eq_right hn]
    simp

/-- The packed reserve annihilates the original code of each whole
released native section almost everywhere at the corresponding key.
The exceptional set is allowed to depend on the tested native vector. -/
theorem packedPositiveReserve_iff_nativeSection (code : NativeCode a j)
    (hKeys : NativeKeySupport a hj) (b : PackedPositive B j) :
    b.val ∈ packedPositiveReserve code hKeys ↔
      ∀ (g : LateRange a hj) (k : Keys B j), ∀ᵐ u ∂lateAgeMeasure B j,
        ⟪code k (nativeSection k g.val u), packedPositiveKeyAgeCoordinates b k u⟫_ℂ = 0 := by
  constructor
  · intro hb g k
    let q := packedReleased code hKeys g
    let ψ := fun u : ℝ => ⟪packedPositiveKeyAgeCoordinates q k u,
      packedPositiveKeyAgeCoordinates b k u⟫_ℂ
    have hi : Integrable ψ (lateAgeMeasure B j) := L2.integrable_inner _ _
    have hz : ψ =ᵐ[lateAgeMeasure B j] 0 := by
      apply hi.ae_eq_zero_of_forall_setIntegral_eq_zero
      intro E hE _
      rw [← cut_inner_keyAge q b k hE, cut_packedReleased]
      change ⟪(packedReleased code hKeys (lateMask _ g)).val, b.val⟫_ℂ = 0
      exact (Submodule.mem_orthogonal _ _).mp hb.2 _ ⟨lateMask _ g,rfl⟩
    filter_upwards [hz, packedReleased_keyAge_ae code hKeys g k] with u hu hread
    change ⟪packedPositiveKeyAgeCoordinates q k u, _⟫_ℂ = 0 at hu
    change packedPositiveKeyAgeCoordinates q k u = _ at hread
    rwa [← hread]
  · intro h
    refine ⟨b.property, (Submodule.mem_orthogonal _ _).mpr ?_⟩
    rintro _ ⟨g,rfl⟩
    change ⟪packedReleased code hKeys g, b⟫_ℂ = 0
    rw [← packedPositiveKeyAgeCoordinates.inner_map_map, lp.inner_eq_tsum]
    suffices hb : ∀ k : Keys B j,
        ⟪packedPositiveKeyAgeCoordinates (packedReleased code hKeys g) k,
          packedPositiveKeyAgeCoordinates b k⟫_ℂ = 0 from by simp only [hb, tsum_zero]
    intro k
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [h g k, packedReleased_keyAge_ae code hKeys g k] with u hz hread
    change ⟪packedPositiveKeyAgeCoordinates (packedReleased code hKeys g) k u, _⟫_ℂ = 0
    rwa [hread]

/-- The exact tests can be stated using the original completed momentum range and its
line-age cutoff on the native product measure. -/
theorem packedPositiveReserve_iff_completedSection (code : NativeCode a j)
    (hKeys : NativeKeySupport a hj) (b : PackedPositive B j) :
    b.val ∈ packedPositiveReserve code hKeys ↔
      ∀ g : Native a j,
        completedMomentum (a.released.placement (r j)).labelMeasure j g →
        (∀ᵐ p ∂sectionMeasure a (r j), p.2.1 ∉ aboveDelay B.clock.s j → g p = 0) →
        ∀ k : Keys B j, ∀ᵐ u ∂lateAgeMeasure B j,
          ⟪code k (nativeSection k g u), packedPositiveKeyAgeCoordinates b k u⟫_ℂ = 0 := by
  rw [packedPositiveReserve_iff_nativeSection]
  constructor
  · intro h g hm ha k
    exact h ⟨g, (lateRange_iff_completedCut g).mpr ⟨hm,ha⟩⟩ k
  · intro h g k
    have hg := (lateRange_iff_completedCut g.val).mp g.property
    exact h g.val hg.1 hg.2 k

private theorem nativeLate_separable : TopologicalSpace.SeparableSpace (LateRange a hj) := by
  let _ : MeasurableSpace.CountablyGenerated Front.Fine := by
    let _ : MeasurableSpace.CountablyGenerated (ℕ → ℂ) := inferInstance
    let _ : MeasurableSpace.CountablyGenerated (Bool × (ℕ → ℂ)) :=
      MeasurableSpace.instCountablyGeneratedProd
    exact MeasurableSpace.instCountablyGeneratedProd
  let _ : MeasurableSpace.CountablyGenerated (ℝ × Space3) :=
    MeasurableSpace.instCountablyGeneratedProd
  let _ : MeasurableSpace.CountablyGenerated (Front.Fine × (ℝ × Space3)) :=
    MeasurableSpace.instCountablyGeneratedProd
  let _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  let _ : MeasurableSpace x.H.E := borel _
  let _ : BorelSpace x.H.E := ⟨rfl⟩
  let _ : SecondCountableTopology (Native a j) := by
    unfold Native
    infer_instance
  infer_instance

/-- An original native test sequence dense in the full cutoff range. -/
def nativeLateTestSequence (a : QG.Canonical.BH.Inputs B) (hj : B.clock.s.floor ≤ j)
    [SFinite (a.released.placement (r j)).labelMeasure] : ℕ → LateRange a hj := by
  let _ := nativeLate_separable (a := a) (hj := hj)
  exact TopologicalSpace.denseSeq _

theorem nativeLateTestSequence_dense :
    DenseRange (nativeLateTestSequence a hj) := by
  let _ := nativeLate_separable (a := a) (hj := hj)
  exact TopologicalSpace.denseRange_denseSeq _

/-- The orthogonal fibre determined by a countable dense family of
native sections. The fibre may vary with the age parameter. -/
def packedReserveSectionFibre (code : NativeCode a j) (g : ℕ → LateRange a hj)
    (k : Keys B j) (u : ℝ) : Submodule ℂ x.H.E :=
  (Submodule.span ℂ (Set.range fun n => code k (nativeSection k (g n).val u)))ᗮ

/-- For any dense native test sequence, almost every age at each key
has a single orthogonality condition on the whole span of the tests. -/
theorem packedPositiveReserve_iff_sectionFibre (code : NativeCode a j)
    (hKeys : NativeKeySupport a hj) (g : ℕ → LateRange a hj) (hg : DenseRange g)
    (b : PackedPositive B j) :
    b.val ∈ packedPositiveReserve code hKeys ↔
      ∀ k : Keys B j, ∀ᵐ u ∂lateAgeMeasure B j,
        packedPositiveKeyAgeCoordinates b k u ∈ packedReserveSectionFibre code g k u := by
  constructor
  · intro hb k
    have h := (packedPositiveReserve_iff_nativeSection code hKeys b).mp hb
    filter_upwards [ae_all_iff.mpr (fun n => h (g n) k)] with u hu
    let z := packedPositiveKeyAgeCoordinates b k u
    have hs : Submodule.span ℂ (Set.range fun n => code k (nativeSection k (g n).val u)) ≤
        (ℂ ∙ z)ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨n,rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hu n)
    exact Submodule.orthogonal_le hs
      (Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self z))
  · intro h
    refine ⟨b.property, (Submodule.mem_orthogonal _ _).mpr ?_⟩
    rintro _ ⟨v,rfl⟩
    have hclosed : IsClosed {v : LateRange a hj |
        ⟪measuredEmbedding code hKeys v, b.val⟫_ℂ = 0} :=
      isClosed_eq ((measuredEmbedding code hKeys).continuous.inner continuous_const) continuous_const
    refine hg.induction_on v hclosed (fun n => ?_)
    change ⟪packedReleased code hKeys (g n), b⟫_ℂ = 0
    rw [← packedPositiveKeyAgeCoordinates.inner_map_map, lp.inner_eq_tsum]
    suffices hb : ∀ k : Keys B j,
        ⟪packedPositiveKeyAgeCoordinates (packedReleased code hKeys (g n)) k,
          packedPositiveKeyAgeCoordinates b k⟫_ℂ = 0 from by simp only [hb, tsum_zero]
    intro k
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [h k, packedReleased_keyAge_ae code hKeys (g n) k] with u hu hread
    change ⟪packedPositiveKeyAgeCoordinates (packedReleased code hKeys (g n)) k u, _⟫_ℂ = 0
    rw [hread]
    let c := fun m : ℕ => code k (nativeSection k (g m).val u)
    have hc : c n ∈ Submodule.span ℂ (Set.range c) :=
      Submodule.subset_span (Set.mem_range_self n)
    exact Submodule.inner_right_of_mem_orthogonal hc hu

/-- The induced cut on an actual reserve reads the installed joint event
in its original key and age. -/
theorem packedReserveKeyAgeCoordinates_cut_ae (code : NativeCode a j)
    (hKeys : NativeKeySupport a hj) {U : Set ClockAnalysisDilation.ClockLabel} (hU : MeasurableSet U)
    (b : packedPositiveReserve code hKeys) (k : Keys B j) :
    packedPositiveKeyAgeCoordinates
      ⟨(packedReserveKeyAgeCut code hKeys hU b).val,
        (packedReserveKeyAgeCut code hKeys hU b).property.1⟩ k =ᵐ[lateAgeMeasure B j]
      fun u => if label B j k u ∈ U then packedPositiveKeyAgeCoordinates ⟨b.val,b.property.1⟩ k u else 0 :=
  packedPositiveKeyAgeCut_ae hU ⟨b.val,b.property.1⟩ k

end QG.Scalar.Microscopic.ReleasedClockResolution
