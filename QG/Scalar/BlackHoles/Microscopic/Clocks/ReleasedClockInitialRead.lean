import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockPositiveExtension

/-! The original-band initial read is wholly in the native released
range. Its comparison with the prescribed analysis uses the same code
and is independent of the positive reserve fill. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped Classical
open QG.ScalarModel QG.ScalarModel.Null QG.Recognition
open QG.ScalarModel.BH hiding LineFibre blockVector
open QG.Canonical.BH (LineFibre blockVector)
open QG.Canonical.IncidentCalibration.TerminalDecoder (sectionMeasure)

namespace QG.Scalar.Microscopic.ReleasedClockResolution

open ClockAnalysisDilation (coefficientMeasure positiveRead)
open private cut cutProject cut_commutes_left leftMul from QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis
open private clockBandProject from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockHalves
open private lateIso from QG.Scalar.BlackHoles.Microscopic.Clocks.LateProjection
open private ageBranch from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockAnalysisDilation
open private branchEmbedding from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockFibrePlacement
open private analysed_lineFibre_congr from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockLabelLaw

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {j : ℕ} {hj : B.clock.s.floor ≤ j}

private abbrev O (B : QG.Canonical.BH.System w f J F) (j : ℕ) :=
  QG.Canonical.ClockEntry.originalJoined B.clock j

private theorem negative_original :
    (B.clockEntry.reversal j hj).negativeJoined * O B j = 0 := by
  let K := B.clockEntry.reversal j hj
  let E := QG.Canonical.BH.bandProject B.clock.data j
  have he : K.negative * E = 0 := by
    have h := congrArg (fun A : Op x.H => star A) K.negativeOriginal
    rw [star_mul, K.negativeProjection.1.star_eq,
      (clockBandProject B.clock.data j).1.star_eq, star_zero] at h
    exact h
  change (B.clock.join j).left.pull K.negative * (B.clock.join j).left.pull E = 0
  rw [← leftMul, he, map_zero]

private theorem releasedSource_initial (v : (B.clock.H j).E) :
    releasedSource hj (O B j v) = cut (B := B) j (O B j v) := by
  let K := B.clockEntry.reversal j hj
  let D := cut (B := B) j
  have hComm : D * K.negativeJoined = K.negativeJoined * D :=
    (cut_commutes_left (B := B) j K.negative).eq
  change (1 - K.negativeJoined) (D (O B j v)) = _
  rw [sub_apply, one_apply_eq_self]
  have h : K.negativeJoined (D (O B j v)) = 0 := by
    rw [show K.negativeJoined (D (O B j v)) = D (K.negativeJoined (O B j v)) from
      DFunLike.congr_fun hComm.symm _,
      show K.negativeJoined (O B j v) = 0 from DFunLike.congr_fun (negative_original (hj := hj)) v,
      map_zero]
  rw [h, sub_zero]

/-- Read the original joined band with the actual released read and its cutoff, in the full
native coefficient range. -/
def initialNativeRead (a : QG.Canonical.BH.Inputs B) (hj : B.clock.s.floor ≤ j)
    (v : x.H.E) : LateRange a hj :=
  ⟨lateRead a hj (O B j (blockVector B.clock j v)), _, rfl⟩

/-- The adjoint of the native read returns exactly the initial
physical projection on the specified late input. -/
theorem physicalReleased_initialNativeRead (v : x.H.E) :
    physicalReleased (initialNativeRead a hj v) =
      initialLateProjection B j (ScalarModel.BH.IdleLaw.lateInput f v) := by
  unfold physicalReleased
  change lateIso B.clock j (((lateRead a hj).adjoint ∘L lateRead a hj)
    (O B j (blockVector B.clock j v))) = _
  rw [lateRead_adjoint_read, releasedSource_initial, initialLateProjection_source B hj]
  rfl

/-- All original-band initial fields lie in the actual physical
native released range. -/
theorem initialLateProjection_mem_nativeRelease (v : x.H.E) :
    initialLateProjection B j (ScalarModel.BH.IdleLaw.lateInput f v) ∈
      (nativePhysicalEmbedding (a := a) (hj := hj)).toLinearMap.range :=
  ⟨initialNativeRead a hj v, physicalReleased_initialNativeRead v⟩

/-- The native coefficient on the initial field is the original-band coefficient restricted
by the actual cutoff. -/
theorem initialNativeRead_eq (v : x.H.E) :
    (initialNativeRead a hj v).val = (a.released.completed j hj).coefficient
      (O B j (cut (B := B) j (blockVector B.clock j v))) := by
  change (a.released.completed j hj).coefficient (cut (B := B) j (O B j (blockVector B.clock j v))) = _
  exact congrArg (a.released.completed j hj).coefficient
    (DFunLike.congr_fun (cut_commutes_left (B := B) j
      (QG.Canonical.BH.bandProject B.clock.data j)).eq (blockVector B.clock j v))

variable [SFinite (a.released.placement (r j)).labelMeasure]

/-- The prescribed initial analysis agrees with the fixed native code
on its actual released read, in the existing coefficient measure. -/
def OriginalNativeReadComparison (code : NativeCode a j) : Prop :=
  ∀ v : x.H.E, ∃ y : ℝ → x.H.E,
    LineFibre B.clock j (blockVector B.clock j v) y ∧
    packedCoefficients code (initialNativeRead a hj v) =ᵐ[coefficientMeasure B j] positiveRead B j y

/-- The positive inverse at the initial physical projection is
independent of the choice of unitary on the reserve. -/
theorem positiveExtension_initialRead (code : NativeCode a j) (hKeys : NativeKeySupport a hj)
    (U : PositiveReserveFill code hKeys) (v : x.H.E) (z : PhysicalPositive B j)
    (hz : z.val = initialLateProjection B j (ScalarModel.BH.IdleLaw.lateInput f v)) :
    ((positiveExtension code hKeys U).symm z).val = packedCoefficients code (initialNativeRead a hj v) := by
  have h : z = physicalReleasedPositive (initialNativeRead a hj v) :=
    Subtype.ext (hz.trans (physicalReleased_initialNativeRead v).symm)
  rw [h, positiveExtension_symm_released]
  rfl

/-- The original positive compatibility holds exactly when the actual
initial released read packs to the prescribed original analysis. -/
theorem originalPositiveCompatibility_iff_nativeRead (code : NativeCode a j)
    (hKeys : NativeKeySupport a hj) (U : PositiveReserveFill code hKeys) :
    OriginalPositiveCompatibility (positiveExtension code hKeys U) ↔
      OriginalNativeReadComparison (hj := hj) code := by
  constructor
  · intro h v
    obtain ⟨y, hy, hread⟩ := h v
    let z := physicalReleasedPositive (initialNativeRead a hj v)
    have hz : z.val = _ := physicalReleased_initialNativeRead v
    exact ⟨y, hy, (positiveExtension_initialRead code hKeys U v z hz) ▸ hread z hz⟩
  · intro h v
    obtain ⟨y, hy, hread⟩ := h v
    refine ⟨y, hy, fun z hz => ?_⟩
    rw [positiveExtension_initialRead code hKeys U v z hz]
    exact hread

private theorem packed_initialRead_iff_fibres (code : NativeCode a j)
    (v : x.H.E) (y : ℝ → x.H.E) :
    packedCoefficients code (initialNativeRead a hj v) =ᵐ[coefficientMeasure B j] positiveRead B j y ↔
    ∀ k : ClockAnalysisDilation.Keys B j, ∀ᵐ u ∂lateAgeMeasure B j,
      code k (nativeSection k (initialNativeRead a hj v).val u) =
        QG.Canonical.BH.analysed B.clock B.Y.Z j k.val.1 k.val.2 y u := by
  let packed : ClockAnalysisDilation.Coordinates B j → x.H.E :=
    packedCoefficients code (initialNativeRead a hj v)
  change (∀ᵐ z ∂(Measure.sum fun sk : Bool × ClockAnalysisDilation.Keys B j =>
    (lateAgeMeasure B j).map (ageBranch B j sk)), packed z = positiveRead B j y z) ↔ _
  rw [Measure.ae_sum_iff]
  constructor
  · intro h k
    have hTrue := (branchEmbedding (true,k)).ae_map_iff.mp (h (true,k))
    filter_upwards [hTrue, packedCoefficients_ae_branch code (initialNativeRead a hj v) true k] with u hu hpack
    change packed (ageBranch B j (true,k) u) = _ at hpack
    simpa [positiveRead, ageBranch] using hpack.symm.trans hu
  · intro h sk
    rcases sk with ⟨side,k⟩
    apply (branchEmbedding (side,k)).ae_map_iff.mpr
    filter_upwards [h k, packedCoefficients_ae_branch code (initialNativeRead a hj v) side k] with u hu hpack
    change packed (ageBranch B j (side,k) u) = _ at hpack
    refine hpack.trans ?_
    cases side
    · rfl
    · simpa [positiveRead, ageBranch] using hu

/-- The remaining comparison is precisely the action of the fixed code
on each initial native slice, for every original line representative. -/
theorem originalNativeReadComparison_iff_fibres (code : NativeCode a j) :
    OriginalNativeReadComparison (hj := hj) code ↔
      ∀ (v : x.H.E) (y : ℝ → x.H.E), LineFibre B.clock j (blockVector B.clock j v) y →
        ∀ k : ClockAnalysisDilation.Keys B j, ∀ᵐ u ∂lateAgeMeasure B j,
          code k (nativeSection k (initialNativeRead a hj v).val u) =
            QG.Canonical.BH.analysed B.clock B.Y.Z j k.val.1 k.val.2 y u := by
  constructor
  · intro h v y hy k
    obtain ⟨y', hy', hread⟩ := h v
    have he := analysed_lineFibre_congr B (j := j) (QG.Scalar.Binding.lineFibre_unique B.clock j hy' hy)
      k.val.1 k.val.2
    have hf := (packed_initialRead_iff_fibres code v y').mp hread k
    filter_upwards [hf, he.filter_mono (ae_mono Measure.restrict_le_self)] with u hu ht
    exact hu.trans ht
  · intro h v
    obtain ⟨y, hy⟩ := (a.released.completed j hj).line (blockVector B.clock j v)
    exact ⟨y, hy, (packed_initialRead_iff_fibres code v y).mpr (h v y hy)⟩

end QG.Scalar.Microscopic.ReleasedClockResolution
