import QG.Scalar.Integration.ClockLines.RegisteredLineWindowMotion
import QG.Scalar.Integration.SlowRows.RegisteredLowerRadialEnds

/-! Radial motion on the exact two-sided fit, correction, and fraction
sandwiches of the regular compression. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Recognition QG.Spectral
open Scattering (RadialMotion)
open Scattering.FittedRoundedSymmetry (boundedSpectrum_commutes_real)
open QG.Scalar.Binding.BoundedBlockSpectrum (boundedSpectrum boundedSpectrum_operator)
open private wave_eq_of_operator_eq from QG.Scalar.Integration.SlowRows.RegisteredLowerRadialEnds

set_option autoImplicit false

variable {c : Constants} {x : Realized c} (M : RadialMotion)

/-- Commutation with the bounded generator transfers to every measurable
event of the given spectrum on the same graph. -/
theorem lineBoundedGraph_event_motion (C : Spectrum x.H) (T : Op x.H)
    (hGraph : C.operator = everywhere T) (hT : Function.Commute T (M.act x))
    (E : Set ℝ) (hE : MeasurableSet E) :
    Function.Commute (C.P E) (M.act x) := by
  have hFull (v : x.H.E) : Graph C.operator v (T v) :=
    hGraph.symm ▸ (everywhereGraph T).mpr rfl
  have hSelf : IsSelfAdjoint T := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (fun u v => symmetricPair (realSymmetric C (f := id) measurable_id) (hFull u) (hFull v))
  let D := boundedSpectrum T hSelf
  have hEqual : C.operator = D.operator := hGraph.trans (boundedSpectrum_operator T hSelf).symm
  have hLaw (v : x.H.E) : C.law v = D.law v := by
    let := C.finite v
    let := D.finite v
    apply waveDetermines
    intro t
    rw [← boundedDiag C (waveBB t), ← boundedDiag D (waveBB t),
      wave_eq_of_operator_eq hEqual t v]
  have hEvent : C.P E = D.P E := by
    apply operatorDiag
    intro v
    rw [← boundedInd C hE, ← boundedInd D hE, boundedDiag C (indBB hE),
      boundedDiag D (indBB hE), hLaw]
  rw [hEvent]
  have hReal : Function.Commute T (M.realAction x) := by
    intro v
    simpa only [M.realAction_apply x] using hT v
  have hComm := boundedSpectrum_commutes_real (M.realAction x) T hSelf hReal hE
  intro v
  simpa only [M.realAction_apply x] using hComm v

variable {J : ℝ} {s : Schedule} {b : Guard.Cut x s J}

/-- The exact sandwich identities carry radial commutation of the fit,
correction and fraction seeds to the installed operators. -/
theorem lineSandwich_motion (W : Canonical.BH.Windows b) (j : ℕ) (K D Z : Op x.H)
    (hK : Function.Commute K (M.act x)) (hD : Function.Commute D (M.act x))
    (hZ : Function.Commute Z (M.act x)) :
    let T := W.energy.window (W.activeEnergy j) j 1
    let U := W.counts.window x.F.number j ((r j) ^ 2)
    ((W.fit j).operator = everywhere (T * K * T) ∧
      W.correction j = T * D * T ∧ W.Z j = U * Z * U) →
    (∀ E, MeasurableSet E → Function.Commute ((W.fit j).P E) (M.act x)) ∧
      Function.Commute (W.correction j) (M.act x) ∧
      Function.Commute (W.Z j) (M.act x) := by
  dsimp only
  rintro ⟨hFit, hCorrection, hFraction⟩
  have hEnergy := lineEnergyWindow_motion W M j
  have hCount := lineCountWindow_motion W M j
  refine ⟨fun E hE => lineBoundedGraph_event_motion M _ _ hFit
    ((hEnergy.comp_left hK).comp_left hEnergy) E hE, ?_, ?_⟩
  · rw [hCorrection]
    exact (hEnergy.comp_left hD).comp_left hEnergy
  · rw [hFraction]
    exact (hCount.comp_left hZ).comp_left hCount

end QG.Scalar.Integration.RegisteredClockBlocks
