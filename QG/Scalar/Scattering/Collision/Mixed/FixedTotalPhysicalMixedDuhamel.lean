import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedColumn
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedChartDuhamel

/-! The two-crossing Duhamel kernel with the Wick-normalized physical exit. -/

noncomputable section
open Filter MeasureTheory Set NormedSpace
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private trialMixedRestFibreKernel continuous_trialMixedRestColumnOperator
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedRestDressing
open private continuousAt_fixedTotalMixedChartDuhamel_of_endpoints
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedChartDuhamel

private abbrev RestHilbert := fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future
private abbrev ExitColumn := Lp RestHilbert.E 2 angularPhase

/-- The physical exit composed on the right with the trial angular
evolution at its signed endpoint time. -/
def fixedTotalDressedPhysicalMixedColumn (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) (P : futureCone) (s : ℝ) : ExitColumn :=
  exp (s • (Complex.I • (trialMixedRestFibreKernel A c β hβ P).columnOperator angularPhase))
    (fixedTotalPhysicalMixedColumnLp A c P)

theorem continuousAt_fixedTotalDressedPhysicalMixedColumn (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) (P : futureCone) (s : ℝ)
    (hColumn : ContinuousAt (fixedTotalPhysicalMixedColumnLp A c) P) :
    ContinuousAt (fun q : futureCone × ℝ =>
      fixedTotalDressedPhysicalMixedColumn A c β hβ q.1 q.2) (P,s) := by
  let : NormedAlgebra ℚ (ExitColumn →L[ℂ] ExitColumn) := NormedAlgebra.restrictScalars ℚ ℂ _
  let K (q : futureCone) : ExitColumn →L[ℂ] ExitColumn :=
    (trialMixedRestFibreKernel A c β hβ q).columnOperator angularPhase
  have hK : Continuous (fun q : futureCone × ℝ => K q.1) :=
    (continuous_trialMixedRestColumnOperator A c β hβ).comp continuous_fst
  have hs : Continuous (fun q : futureCone × ℝ => (q.2 : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_snd
  have hExp : Continuous (fun q : futureCone × ℝ => exp ((q.2 : ℂ) • (Complex.I • K q.1))) :=
    exp_continuous.comp (hs.smul (hK.const_smul Complex.I))
  exact hExp.continuousAt.clm_apply (hColumn.comp_of_eq continuous_fst.continuousAt rfl)

theorem continuous_fixedTotalDressedPhysicalMixedColumn_time (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) (P : futureCone) :
    Continuous (fixedTotalDressedPhysicalMixedColumn A c β hβ P) := by
  let : NormedAlgebra ℚ (ExitColumn →L[ℂ] ExitColumn) := NormedAlgebra.restrictScalars ℚ ℂ _
  let K : ExitColumn →L[ℂ] ExitColumn :=
    (trialMixedRestFibreKernel A c β hβ P).columnOperator angularPhase
  have hExp : Continuous (fun s : ℝ => exp ((s : ℂ) • (Complex.I • K))) :=
    exp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)
  exact hExp.clm_apply continuous_const

/-- Both crossings, the elapsed full evolution, and the two external
angular coordinates remain on their exact fixed-total measures. -/
def fixedTotalPhysicalMixedDuhamel (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) (P : futureCone)
    (G : BoundedInteraction.Group (fixedTotalOccupationSumHilbert P P.property))
    {ω : AngularIndex × AngularIndex → ℂ}
    (hω : AEStronglyMeasurable ω (angularPhase.prod angularPhase))
    {M : ℝ} (hM : 0 ≤ M) (hωB : ∀ᵐ z ∂(angularPhase.prod angularPhase), ‖ω z‖ ≤ M) :
    Lp ℂ 2 (angularPhase.prod angularPhase) :=
  mixedRestDuhamelKernel (fixedTotalCrossingMiddle P P.property G)
    (fun s => fixedTotalDressedPhysicalMixedColumn A c β hβ P (s.2-1))
    (fun s => fixedTotalDressedPhysicalMixedColumn A c β hβ P s.1) hω hM hωB

theorem continuousAt_fixedTotalPhysicalMixedDuhamel (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) (Q : futureCone)
    (G : ∀ P : futureCone, BoundedInteraction.Group (fixedTotalOccupationSumHilbert P P.property))
    (hG : ∀ (s : ℝ) (u : RestHilbert.E), ContinuousAt
      (fun P : futureCone => (fixedTotalRestGroup P P.property (G P)).U s u) Q)
    (hColumn : ContinuousAt (fixedTotalPhysicalMixedColumnLp A c) Q)
    {ω : AngularIndex × AngularIndex → ℂ}
    (hω : AEStronglyMeasurable ω (angularPhase.prod angularPhase))
    {M : ℝ} (hM : 0 ≤ M) (hωB : ∀ᵐ z ∂(angularPhase.prod angularPhase), ‖ω z‖ ≤ M) :
    ContinuousAt (fun P => fixedTotalPhysicalMixedDuhamel A c β hβ P (G P) hω hM hωB) Q :=
  continuousAt_fixedTotalMixedChartDuhamel_of_endpoints Q G hG
    (fixedTotalDressedPhysicalMixedColumn A c β hβ)
    (continuous_fixedTotalDressedPhysicalMixedColumn_time A c β hβ)
    (fun s => continuousAt_fixedTotalDressedPhysicalMixedColumn A c β hβ Q s hColumn) hω hM hωB

end QG.Scalar.Scattering
