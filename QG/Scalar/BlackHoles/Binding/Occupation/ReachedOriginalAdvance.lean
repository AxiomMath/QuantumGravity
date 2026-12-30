import QG.Scalar.BlackHoles.Binding.Occupation.ReachedAppliedAssembly
import QG.Scalar.BlackHoles.Barriers.Apertures.IncidentReturnCoordinates
import QG.Oscillator.Dynamics

/-! Age translation of the original joined coefficient. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open QG.ScalarModel QG.ScalarModel.Null QG.Recognition
open QG.ScalarModel.BH hiding LineFibre analysed bandProject
open QG.Canonical.BH (LineFibre analysed bandProject)
open QG.Canonical.BH.IdleLaw (originalProjection)
open QG.Canonical.ClockEntry (originalJoined)
open QG.Canonical.IncidentCalibration (aboveDelay)
open QG.Canonical.IncidentCalibration.TerminalDecoder (sectionMeasure)
open QG.Canonical.ReleasedColumn (ReleaseIndex CompletedInput)
open scoped Classical

namespace QG.Scalar.Binding.ReachedOriginalAdvance

open private cut cut_commutes_left leftMul from QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis
open private bandProject_projection from QG.Scalar.BlackHoles.Binding.Occupation.ReachedAppliedAssembly
open private incidentLineFibre_band incidentAnalysed_band
  from QG.Scalar.BlackHoles.Barriers.Apertures.IncidentReturnCoordinates
open private bounded_forward_add from QG.Oscillator.Dynamics

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} (a : QG.Canonical.BH.Inputs B)

private theorem ageShift_measurePreserving (μ : Measure Front.Fine) (s : ℝ) :
    MeasurePreserving (fun p : ReleaseIndex => (p.1, p.2.1 - s, p.2.2))
      (μ.prod volume) (μ.prod volume) := by
  have hAge : MeasurePreserving (fun u : ℝ => u - s) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-s)
  have hInner : MeasurePreserving (fun p : ℝ × Space3 => (p.1 - s, p.2)) volume volume :=
    hAge.prod (MeasurePreserving.id (volume : Measure Space3))
  let T : ReleaseIndex → ReleaseIndex := fun p => (p.1, p.2.1 - s, p.2.2)
  have hT : Measurable T := measurable_fst.prodMk (hInner.measurable.comp measurable_snd)
  refine ⟨hT, ?_⟩
  ext S hS
  rw [Measure.map_apply hT hS, Measure.prod_apply (hT hS), Measure.prod_apply hS]
  apply lintegral_congr
  intro l
  change (volume : Measure (ℝ × Space3))
    ((fun p : ℝ × Space3 => (p.1 - s, p.2)) ⁻¹' (Prod.mk l ⁻¹' S)) = _
  rw [← Measure.map_apply hInner.measurable (measurable_prodMk_left hS), hInner.map_eq]

private theorem originalJoined_originalProjection (j : ℕ) (v : (B.clock.H j).E) :
    originalJoined B.clock j (originalProjection B j v) = originalProjection B j v := by
  let E := bandProject B.clock.data j
  let O := originalJoined B.clock j
  have hOO : O * O = O := by
    change (B.clock.join j).left.pull E * (B.clock.join j).left.pull E =
      (B.clock.join j).left.pull E
    rw [← leftMul, (bandProject_projection (B := B) j).isIdempotentElem.eq]
  have hComm : Commute (cut (B := B) j) O := cut_commutes_left j E
  change (O * (cut (B := B) j * O)) v = _
  rw [hComm.eq, ← mul_assoc, hOO, ← hComm.eq]
  rfl

private theorem analysed_ageShift (j : ℕ) (b z u s : ℝ) (y : ℝ → x.H.E) :
    analysed B.clock B.Y.Z j b z
      (fun q => B.clock.data.C.bounded (forward 1 s) (y (q - clockSpeed B.clock.s j * s))) u =
    analysed B.clock B.Y.Z j b z y (u - s) := by
  simp only [analysed, bounded_forward_add]
  rw [show -u + s = -(u - s) by ring,
    show clockSpeed B.clock.s j * u - clockSpeed B.clock.s j * s =
      clockSpeed B.clock.s j * (u - s) by ring]

/-- Advancing the line profile of the original release projection moves its
positive coefficient by the same age translation under the native section measure. -/
theorem original_positive_advance (j : ℕ) (hj : B.clock.s.floor ≤ j)
    {v v' : (B.clock.H j).E} {y : ℝ → x.H.E} {s : ℝ} (hs : 0 ≤ s)
    (hy : LineFibre B.clock j (originalProjection B j v) y)
    (hy' : LineFibre B.clock j v'
      (fun q => B.clock.data.C.bounded (forward 1 s) (y (q - clockSpeed B.clock.s j * s)))) :
    (a.released.completed j hj).positive true (originalProjection B j v')
      =ᵐ[sectionMeasure a (r j)] fun p =>
        (a.released.completed j hj).positive true (originalProjection B j v)
          (p.1, p.2.1 - s, p.2.2) := by
  let C := a.released.completed j hj
  let O := originalJoined B.clock j
  let v₀ := originalProjection B j v
  have hFix : O v₀ = v₀ := originalJoined_originalProjection j v
  have hFibre : LineFibre B.clock j (O v₀) y := hFix.symm ▸ hy
  have hBefore := C.original v₀ y hFibre
  rw [hFix] at hBefore
  have hAfter := C.original v' _ (incidentLineFibre_band j hy')
  have hMove := ageShift_measurePreserving (a.released.placement (r j)).labelMeasure s
  have hCov : ∀ᵐ p ∂sectionMeasure a (r j),
      C.coefficient (O v') p = C.coefficient v₀ (p.1, p.2.1 - s, p.2.2) := by
    filter_upwards [hAfter, hMove.quasiMeasurePreserving.ae hBefore] with p hp hq
    rw [hp, hq]
    by_cases hd : p.1.1.1 = j
    · simp only [hd, ite_true, incidentAnalysed_band, analysed_ageShift]
    · simp only [hd, ite_false]
  have hCutAfter := ReachedPositiveAnalysis.positive_cut a j hj (O v')
  have hCutBefore := ReachedPositiveAnalysis.positive_cut a j hj (O v)
  have hSpeed : 0 ≤ clockSpeed B.clock.s j := by
    have hr : 0 ≤ r j := by
      unfold r
      positivity
    exact inv_nonneg.mpr (Real.rpow_nonneg hr _)
  filter_upwards [hCutAfter, hMove.quasiMeasurePreserving.ae hCutBefore, hCov] with p hCut hOld hShift
  change C.coefficient (cut (B := B) j (O v')) p =
    C.coefficient v₀ (p.1, p.2.1 - s, p.2.2)
  change C.coefficient (cut (B := B) j (O v')) p =
    (if p.2.1 ∈ aboveDelay B.clock.s j then C.coefficient (O v') p else 0) at hCut
  rw [hCut]
  by_cases hd : p.2.1 ∈ aboveDelay B.clock.s j
  · rw [ite_eq_left hd, hShift]
  · have hOldDelay : p.2.1 - s ∉ aboveDelay B.clock.s j := by
      change ¬ 3 * Δ B.clock.s j < clockSpeed B.clock.s j * p.2.1 at hd
      change ¬ 3 * Δ B.clock.s j < clockSpeed B.clock.s j * (p.2.1 - s)
      exact fun h => hd (h.trans_le (mul_le_mul_of_nonneg_left (sub_le_self _ hs) hSpeed))
    change C.coefficient v₀ (p.1, p.2.1 - s, p.2.2) =
      (if p.2.1 - s ∈ aboveDelay B.clock.s j then
        C.coefficient (O v) (p.1, p.2.1 - s, p.2.2) else 0) at hOld
    rw [ite_eq_right hd, hOld, ite_eq_right hOldDelay]

end QG.Scalar.Binding.ReachedOriginalAdvance
