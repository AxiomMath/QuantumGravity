import QG.Scalar.Integration.ClockCoordinates.RegisteredLineAgeLaws
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineNativeMasks

/-! The positive read on the original clock, before choosing any emission
copies. Its adjoint inverts the read on the entire late momentum space. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped SchwartzMap

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson Recognition
open Canonical.ReleasedColumn (ReleaseIndex completedMomentum)
open QG.Scalar.Microscopic.ClockAnalysisDilation (ClockLabel)
open QG.Scalar.Microscopic.PhysicalPolygonRowClosure (mask mask_ae)
open QG.Scalar.Microscopic.ReleasedClockResolution (nativeLabel_measurable)
open private left_pull_isStarProjection from QG.Scalar.BlackHoles.Binding.Occupation.ReachedVacancySplit
open private linePartial_output from QG.Scalar.Integration.ClockLines.RegisteredLineAdditionalAction

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option quotPrecheck false

variable {Z : RegisteredClockBlocks} {j : ℕ} {c : Constants}
    {P : LineFlights (elementaryInputs c).witness Z.s}
    {μ : Measure Front.Fine} [IsFiniteMeasure μ]
    (A : Z.LineSource P μ j) (g : 𝓢(ℝ, ℝ)) (hg : (∫ z : ℝ, (g z)^2) = 1) (b : ℝ)
    (V : FactorMap (elementaryBoundary c))

local notation "X" => (elementaryInputs c).witness
local notation "T" => (A.data g hg b).coefficient
local notation "C" => Z.halfCut true j
local notation "W" => (Z.entry V.map j).toContinuousLinearMap
local notation "release" => μ.prod (volume : Measure (ℝ × Space3))

/-- The coefficient of the positive half after the inverse placement. -/
def LineSource.positiveRead : completedHilbert.E →L[ℂ] Lp completedHilbert.E 2 release :=
  (T).comp ((C).comp (W).adjoint)

local notation "F" => A.positiveRead g hg b V

theorem LineSource.positiveRead_ae (v : completedHilbert.E) :
    ∀ᵐ p : ReleaseIndex ∂release, F v p =
      if 3 * Δ Z.s j < clockSpeed Z.s j * p.2.1 then T ((W).adjoint v) p else 0 :=
  Z.lineCoefficient_position j μ T A.fibre (A.pair g hg b)
    _ measurableSet_Ioi ((W).adjoint v)

theorem LineSource.positiveRead_supported (hj : Z.s.floor ≤ j) (z : Lp completedHilbert.E 2 release) :
    Z.half V.map true j ((F).adjoint z) = (F).adjoint z := by
  have hC := Z.halfCut_project true j
  unfold RegisteredClockBlocks.half
  rw [ite_eq_left hj, LineSource.positiveRead, adjoint_comp, adjoint_comp,
    adjoint_adjoint, hC.isSelfAdjoint.adjoint_eq]
  let w := (T).adjoint z
  change W (C ((W).adjoint (W (C w)))) = W (C w)
  rw [show ∀ u, (W).adjoint (W u) = u from adjointIso (Z.entry V.map j)]
  exact congrArg W (DFunLike.congr_fun hC.isIdempotentElem.eq w)

variable (full : Set.range (A.data g hg b).coefficient =
    {v | completedMomentum (x := (elementaryInputs c).witness) μ j v})

include full in
theorem LineSource.positiveRead_momentum (v : completedHilbert.E) :
    completedMomentum (x := X) μ j (F v) :=
  (Set.ext_iff.mp full _).mp ⟨C ((W).adjoint v), rfl⟩

include full in
/-- No choice of an inverse vector depends on the label event. The same
adjoint recovers every momentum coefficient supported after the delay. -/
theorem LineSource.positiveRead_rightInverse (z : Lp completedHilbert.E 2 release)
    (hz : completedMomentum (x := X) μ j z)
    (late : ∀ᵐ p : ReleaseIndex ∂release, ¬ 3 * Δ Z.s j < clockSpeed Z.s j * p.2.1 → z p = 0) :
    F ((F).adjoint z) = z := by
  have hC := Z.halfCut_project true j
  have hN := left_pull_isStarProjection (Z.join j) A.gram.negative
  have hT : T ((T).adjoint z) = z :=
    linePartial_output T hN.one_sub (A.norm g hg b) ((Set.ext_iff.mp full z).mpr hz)
  have hW : (W).adjoint ((F).adjoint z) = C ((T).adjoint z) := by
    rw [LineSource.positiveRead, adjoint_comp, adjoint_comp, adjoint_adjoint,
      hC.isSelfAdjoint.adjoint_eq]
    exact adjointIso (Z.entry V.map j) _
  change T (C ((W).adjoint ((F).adjoint z))) = z
  rw [hW, show ∀ u, C (C u) = C u from fun u => DFunLike.congr_fun hC.isIdempotentElem.eq u]
  apply Lp.ext
  filter_upwards [Z.lineCoefficient_position j μ T A.fibre (A.pair g hg b)
    (Ioi (3 * Δ Z.s j)) measurableSet_Ioi ((T).adjoint z), late] with p hp hl
  rw [hT, mem_Ioi] at hp
  exact hp.trans (ite_eq_left_iff.mpr fun h => (hl h).symm)

include full in
theorem LineSource.positiveRead_mask (U : Set ClockLabel) (hU : MeasurableSet U)
    (v : completedHilbert.E) :
    let w := mask (nativeLabel_measurable hU) (F v)
    F ((F).adjoint w) = w := by
  apply A.positiveRead_rightInverse g hg b V full
  · exact lineNativeMask_momentum c μ j _ (A.positiveRead_momentum g hg b V full v) hU
  filter_upwards [mask_ae (nativeLabel_measurable hU) (F v),
    A.positiveRead_ae g hg b V v] with p hm hp h
  rw [hm]
  exact Set.indicator_apply_eq_zero.mpr fun _ => hp.trans (ite_eq_right h)

end QG.Scalar.Integration.RegisteredClockBlocks
