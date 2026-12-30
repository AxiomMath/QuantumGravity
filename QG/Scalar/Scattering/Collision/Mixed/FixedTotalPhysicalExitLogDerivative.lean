import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalExitWeight
import QG.Scalar.Scattering.Collision.Occupation.PhysicalExitRestLogEntry
import QG.Scalar.Scattering.Collision.Mixed.PhysicalDressedExitSecant
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Passing measured exit derivatives through the occupation sum and signed endpoint. -/

noncomputable section
open Filter MeasureTheory NormedSpace Set
open scoped Interval Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private RestHilbert ExitColumn from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedColumn
open private trialMixedRestFibreKernel from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedRestDressing
open private pairDressing from QG.Scalar.Scattering.Collision.Mixed.PhysicalDressedExitSecant

private local instance exitNormedAlgebraReal : NormedAlgebra ℝ (ExitColumn →L[ℂ] ExitColumn) :=
  NormedAlgebra.restrictScalars ℝ ℂ _

private local instance exitContinuousSMulReal : ContinuousSMul ℝ (ExitColumn →L[ℂ] ExitColumn) :=
  ⟨show Continuous (fun p : ℝ × (ExitColumn →L[ℂ] ExitColumn) => (p.1 : ℂ) • p.2) from
    (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd⟩

private def physicalRestLogCentre (c : Constants) (x : ℝ) : futureCone :=
  fixedTotalMixedRestCentre c (Real.exp x) (Real.exp_pos x)

private def exitSpinInclusion (n : ℕ) :=
  ((fixedTotalRestColumnInclusion n).comp
    (mixedRestSpinAction n ⟨(1,0), unitOccupationTotal_future⟩)).compLpL 2 angularPhase

private theorem physicalRestLogCentre_spin (c : Constants) (x : ℝ) (n : ℕ) :
    mixedRestSpinAction n (physicalRestLogCentre c x) =
      mixedRestSpinAction n ⟨(1,0), unitOccupationTotal_future⟩ := by
  have he : physicalRestLogCentre c x =
      ⟨(Real.exp (logMassOfLogCollision c x),0),
        by simpa [futureCone] using (Real.exp_pos (logMassOfLogCollision c x))⟩ :=
    Subtype.ext (fixedTotalMixedRestCentre_exp_logCollision c x)
  rw [he]
  exact mixedRestSpinAction_rest n (Real.exp_pos _)

set_option maxHeartbeats 1200000 in
/-- Conditional on the measured sector derivatives and a summable local
majorant in the positive weight, the same derivatives pass through all
ordinary occupations and the added mark on the physical rest ray. -/
theorem hasDerivAt_fixedTotalWeightedPhysicalMixedColumn
    (A : CollisionData) (c : Constants) (α l r x : ℝ) (hx : x ∈ Ioo l r)
    (J : (n : ℕ) → ℝ → Lp (Lp ℂ 2 (ordinaryRestPhase n)) 2 angularPhase)
    (Jm : Lp (Lp ℂ 2 markedRestPhase) 2 angularPhase)
    (B : ℕ → ℝ) (hB : Summable B)
    (hOrd : ∀ n y, y ∈ Ioo l r → HasDerivAt
      (fun z => ordinaryMixedRestColumnLp A c n (physicalRestLogCentre c z)) (J n y) y)
    (hMark : HasDerivAt
      (fun z => markedPhysicalRestColumnLp A c (physicalRestLogCentre c z)) Jm x)
    (hJ : ∀ (n : ℕ) y, y ∈ Ioo l r → ‖(Real.exp (α*n) : ℂ) • exitSpinInclusion n (J n y)‖ ≤ B n)
    (hs : Summable (fun n : ℕ => (Real.exp (α*n) : ℂ) •
      fixedTotalPhysicalOrdinaryColumnTerm A c (physicalRestLogCentre c x) n)) :
    HasDerivAt (fun z => fixedTotalWeightedPhysicalMixedColumn A c α (physicalRestLogCentre c z))
      ((∑' n : ℕ, (Real.exp (α*n) : ℂ) • exitSpinInclusion n (J n x)) +
        (Real.exp α : ℂ) • exitSpinInclusion 1 Jm) x := by
  let U (n : ℕ) (z : ℝ) := ordinaryMixedRestColumnLp A c n (physicalRestLogCentre c z)
  let V (z : ℝ) := markedPhysicalRestColumnLp A c (physicalRestLogCentre c z)
  let L (n : ℕ) := (((Real.exp (α*n) : ℂ) • exitSpinInclusion n)).restrictScalars ℝ
  have hD (n : ℕ) (y : ℝ) (hy : y ∈ Ioo l r) :
      HasDerivAt (fun z => L n (U n z)) (L n (J n y)) y :=
    (L n).hasFDerivAt.comp_hasDerivAt y (hOrd n y hy)
  have hM : HasDerivAt (fun z => L 1 (V z)) (L 1 Jm) x :=
    (L 1).hasFDerivAt.comp_hasDerivAt x hMark
  have ht : Summable (fun n => L n (U n x)) := by
    convert hs using 1
    funext n
    simp only [L, U, exitSpinInclusion, fixedTotalPhysicalOrdinaryColumnTerm, physicalRestLogCentre_spin]
    rfl
  have hsum := hasDerivAt_tsum_of_isPreconnected hB isOpen_Ioo (convex_Ioo l r).isPreconnected
    hD hJ hx ht hx
  have hDerivative : L 1 Jm = (Real.exp α : ℂ) • exitSpinInclusion 1 Jm := by
    change (Real.exp (α * (1 : ℕ)) : ℂ) • exitSpinInclusion 1 Jm = _
    rw [Nat.cast_one, mul_one]
  have hValue (z : ℝ) : L 1 (V z) = (Real.exp α : ℂ) • exitSpinInclusion 1 (V z) := by
    change (Real.exp (α * (1 : ℕ)) : ℂ) • exitSpinInclusion 1 (V z) = _
    rw [Nat.cast_one, mul_one]
  have h := hsum.add hM
  rw [hDerivative] at h
  apply h.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro z
  simp only [fixedTotalWeightedPhysicalMixedColumn, fixedTotalPhysicalOrdinaryColumnTerm,
    fixedTotalPhysicalAddedColumnTerm, physicalRestLogCentre_spin, hValue]
  rfl

/-- At either signed endpoint, the weighted physical column differentiates
with the left and right angular groups around the pair insertion and the
separate derivative of the outgoing column. The zeroth-order value decodes
to the physical Duhamel endpoint throughout the local chart. -/
theorem hasDerivAt_fixedTotalDressedPhysicalMixedColumn_of_weighted
    (A : CollisionData) (c : Constants) (profile : ℝ → ℝ)
    (hprofile : ContinuousOn profile (Ioi 0)) (P : ℝ → futureCone)
    {α : ℝ} (hα : 0 ≤ α) (s x : ℝ) (g : ℝ → ExitColumn)
    {J : ExitColumn →L[ℂ] ExitColumn} {v : ExitColumn}
    (hg : HasDerivAt g v x)
    (hdecode : ∀ᶠ y in 𝓝 x, (fixedTotalWeightDecode α hα).compLp (g y) =
      fixedTotalPhysicalMixedColumnLp A c (P y)) :
    let K (z : ℝ) := (trialMixedRestFibreKernel A c profile hprofile (P z)).columnOperator
      (H := RestHilbert.E) angularPhase
    HasDerivAt (fun y => Complex.I • K y) J x →
    HasDerivAt (fun y => fixedTotalDressedPhysicalMixedColumn A c profile hprofile (P y) s)
      ((fixedTotalWeightDecode α hα).compLp
        ((∫ r in 0..s, pairDressing (K x) (s-r) * J * pairDressing (K x) r) (g x) +
          pairDressing (K x) s v)) x := by
  intro K hK
  let D := ((fixedTotalWeightDecode (P := (1,0)) (hP := unitOccupationTotal_future) α hα).compLpL 2 angularPhase).restrictScalars ℝ
  have hd := D.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_pairDressedExit K g s x hK hg)
  apply hd.congr_of_eventuallyEq
  filter_upwards [hdecode] with y hy
  exact (fixedTotalDressedPhysicalMixedColumn_decode A c profile hprofile (P y) s hα (g y) hy).symm

end QG.Scalar.Scattering
