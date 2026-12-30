import QG.Scalar.Integration.ClockCoordinates.RegisteredLineNativeMasks

/-! Native label events compressed by the placed coefficient map. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.Witness QG.Boson
open scoped ENNReal

namespace QG.Scalar.Integration.RegisteredClockBlocks

open Canonical.ReleasedColumn (completedMomentum)
open QG.Scalar.Microscopic.ClockAnalysisDilation (ClockLabel coefficientSpectral)
open QG.Scalar.Microscopic.PhysicalPolygonRowClosure (mask mask_ae mask_eq_zero_iff mask_mask)
open QG.Scalar.Microscopic.ReleasedClockResolution (nativeLabel nativeLabel_measurable)

set_option autoImplicit false
set_option maxHeartbeats 500000

local notation "release[" μ "]" => Measure.prod μ (volume : Measure (ℝ × Space3))
local notation "V[" μ "]" => Lp completedHilbert.E 2 release[μ]

/-- Compress a native label mask along the placed coefficient and its adjoint. -/
def lineMaskEvent {μ : Measure Front.Fine} [IsFiniteMeasure μ]
    (F : completedHilbert.E →L[ℂ] V[μ]) (U : Set ClockLabel) (hU : MeasurableSet U) :
    Op completedHilbert :=
  F.adjoint.comp ((mask (nativeLabel_measurable hU)).comp F)

/-- If the adjoint recovers every masked coefficient, the compressed events
are self-adjoint, multiplicative, strongly additive, and supported on the
dyad of the input momentum cut. -/
theorem lineMaskEvent_laws (c : Constants) (μ : Measure Front.Fine) [IsFiniteMeasure μ]
    (j : ℕ) (F : completedHilbert.E →L[ℂ] V[μ])
    (hs : ∀ v, completedMomentum (x := (elementaryInputs c).witness) μ j (F v))
    (hFF : ∀ U (hU : MeasurableSet U) v,
      let w := mask (nativeLabel_measurable hU) (F v)
      F (F.adjoint w) = w) :
    (∀ U hU, IsSelfAdjoint (lineMaskEvent F U hU)) ∧
    (∀ U W (hU : MeasurableSet U) (hW : MeasurableSet W),
      lineMaskEvent F (U ∩ W) (hU.inter hW) = lineMaskEvent F U hU * lineMaskEvent F W hW) ∧
    (∀ (D : ℕ → Set ClockLabel) (hD : ∀ n, MeasurableSet (D n)),
      Pairwise (fun n m => Disjoint (D n) (D m)) → ∀ v,
        HasSum (fun n => lineMaskEvent F (D n) (hD n) v)
          (lineMaskEvent F (⋃ n, D n) (MeasurableSet.iUnion hD) v)) ∧
    lineMaskEvent F {y | y.1.1 ≠ j}
      (measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_const).compl = 0 := by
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
  let _ : MeasurableSpace completedHilbert.E := borel _
  let _ : BorelSpace completedHilbert.E := ⟨rfl⟩
  let _ : SFinite release[μ] := Measure.prod.instSFinite
  let _ : IsSeparable release[μ] := inferInstance
  let K : Hilbert := { E := V[μ] }
  obtain ⟨S, hRead, _⟩ := coefficientSpectral (H := completedHilbert) (K := K)
    (LinearIsometryEquiv.refl ℂ K.E) nativeLabel nativeLabel_measurable
  have hMask (U : Set ClockLabel) (hU : MeasurableSet U) :
      S.P U = mask (nativeLabel_measurable hU) := by
    apply ContinuousLinearMap.ext
    intro g
    exact Lp.ext ((hRead U hU g).trans (mask_ae (nativeLabel_measurable hU) g).symm)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U hU
    apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
    rw [lineMaskEvent, ← hMask U hU, adjoint_comp, adjoint_comp, adjoint_adjoint,
      (S.symm U hU).adjoint_eq, comp_assoc]
  · intro U W hU hW
    apply ContinuousLinearMap.ext
    intro v
    change F.adjoint (mask (nativeLabel_measurable (hU.inter hW)) (F v)) =
      F.adjoint (mask (nativeLabel_measurable hU)
        (F (F.adjoint (mask (nativeLabel_measurable hW) (F v)))))
    have hFixed : F (F.adjoint (mask (nativeLabel_measurable hW) (F v))) =
        mask (nativeLabel_measurable hW) (F v) := hFF W hW v
    have hInter : mask (nativeLabel_measurable (hU.inter hW)) (F v) =
        mask (nativeLabel_measurable hU) (mask (nativeLabel_measurable hW) (F v)) :=
      (mask_mask (nativeLabel_measurable hU) (nativeLabel_measurable hW) (F v)).symm
    exact congrArg (fun g : V[μ] => F.adjoint g) (hInter.trans
      (congrArg (fun g : V[μ] => mask (nativeLabel_measurable hU) g) hFixed.symm))
  · intro D hD hApart v
    change HasSum (fun n => F.adjoint (mask (nativeLabel_measurable (hD n)) (F v)))
      (F.adjoint (mask (nativeLabel_measurable (MeasurableSet.iUnion hD)) (F v)))
    have hApply (U : Set ClockLabel) (hU : MeasurableSet U) :
        S.P U (F v) = mask (nativeLabel_measurable hU) (F v) :=
      DFunLike.congr_fun (hMask U hU) (F v)
    have hSum : HasSum (fun n => F.adjoint (S.P (D n) (F v)))
        (F.adjoint (S.P (⋃ n, D n) (F v))) :=
      (S.add D hD hApart (F v)).mapL F.adjoint
    have hLimit := congrArg (fun g : V[μ] => F.adjoint g)
      (hApply (⋃ n, D n) (MeasurableSet.iUnion hD))
    exact hLimit ▸ hSum.congr_fun (fun n => congrArg (fun g : V[μ] => F.adjoint g)
      (hApply (D n) (hD n)).symm)
  · apply ContinuousLinearMap.ext
    intro v
    let U : Set ClockLabel := {y | y.1.1 ≠ j}
    have hU : MeasurableSet U :=
      (measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_const).compl
    change F.adjoint (mask (nativeLabel_measurable hU) (F v)) = 0
    have hZero : mask (nativeLabel_measurable hU) (F v) = 0 := by
      apply (mask_eq_zero_iff (nativeLabel_measurable hU) (F v)).mpr
      filter_upwards [lineNativeMask_dyad c μ j (F v) (hs v)] with p hp hmem
      change (nativeLabel p).1.1 ≠ j at hmem
      exact not_ne_iff.mp fun hn => hmem (hp hn)
    rw [hZero, map_zero]

end QG.Scalar.Integration.RegisteredClockBlocks
