import QG.Scalar.Measurements.Stations.Writing.StationCopies
import QG.Scalar.Measurements.Stations.Writing.StationCopyIdle
import QG.Scalar.Measurements.Stations.Writing.StationCopyTest
import QG.Scalar.Measurements.Stations.QuantumFields.StationScreenExchange
import QG.Scalar.Measurements.Stations.Pulses.StationPredictionReaderIdle
import QG.Scalar.Measurements.Stations.Writing.StationCountReached

/-! Adjoin unused vacuum to any apparatus without changing its equipment or its Weyl cost. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations
namespace StationCopy

open QG.Scalar.Records (swapLegs reassociateSplit_exists left_of_commute split_commute)
open QG.Scalar.Laboratory.Enlargement (screenWeyl)
open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)
open private physicalWeyl_eq physicalWeyl_congr from QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer
open private dialScreen_valid dialScreen_rep from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {V Y : Hilbert}
    (C : StationCopy x) (R : Split x.H V Y)

/-- Pair the entire original laboratory with the complement of this field. -/
def install : Split Y C.K Y :=
  swapLegs (reassociateSplit_exists (swapLegs C.J) R R).choose

theorem pair (a : x.H.E) (b : V.E) (v : C.K.E) :
    (C.install R).pair (R.pair a b) v = R.pair (C.J.pair a v) b :=
  (reassociateSplit_exists (swapLegs C.J) R R).choose_spec.1 v a b

theorem initial (b : V.E) : (C.install R).pair (R.pair x.o b) C.z = R.pair x.o b := by
  rw [C.pair, C.vacuum]

theorem field (A : Op x.H) :
    (C.install R).left.pull (R.left.pull A) = R.left.pull (C.J.left.pull A) :=
  (reassociateSplit_exists (swapLegs C.J) R R).choose_spec.2.2.1 A

theorem equipment (B : Op V) : (C.install R).left.pull (R.right.pull B) = R.right.pull B :=
  (reassociateSplit_exists (swapLegs C.J) R R).choose_spec.2.2.2 B

theorem complement (B : Op C.K) :
    (C.install R).right.pull B = R.left.pull (C.J.right.pull B) :=
  (reassociateSplit_exists (swapLegs C.J) R R).choose_spec.2.1 B

theorem line {f : Amp} (hf : Amplitude f) (s : ℝ) :
    (C.install R).left.pull (R.left.pull (unitaryOp (x.F.D (s • f)))) =
      R.left.pull (unitaryOp (x.F.D (s • stationCopyAmp C.E f))) := by
  rw [C.field,stationCopyAmp_weyl C.E x.F C.J C.weyl hf]

/-- The field outside this copy commutes with every matrix of the
installed laboratory, including a matrix entangling field and memory. -/
theorem outside {v : QG.Scalar.Laboratory.dialScreen} (hv : ∀ u, ⟪v, C.E u⟫_ℂ = 0) (A : Op Y) :
    Commute (R.left.pull (unitaryOp (screenWeyl x.F v))) ((C.install R).left.pull A) := by
  have h := left_of_commute (swapLegs C.J) x.o (Cutoffs.vacuumNorm x.D)
    (unitaryOp (screenWeyl x.F v)) (C.residual hv)
  let B := sandwich (pairWith (swapLegs C.J) x.o) (unitaryOp (screenWeyl x.F v))
  have he : (C.install R).right.pull B = R.left.pull (unitaryOp (screenWeyl x.F v)) :=
    (C.complement R B).trans (congrArg R.left.pull h)
  rw [← he]
  exact (split_commute _ _ _).symm

private theorem test_weyl {f : Amp} (hf : Amplitude f) :
    stationWeyl (originalSectors x) R f =
      R.left.pull (unitaryOp (screenWeyl x.F (Geometry.amplitudePoint hf))) := by
  let u : QG.Scalar.Laboratory.dialScreen := Geometry.amplitudePoint hf
  have hw : screenWeyl x.F u = x.F.D f :=
    physicalWeyl_congr x.F (dialScreen_valid u) hf (dialScreen_rep u)
  rw [show screenWeyl x.F (Geometry.amplitudePoint hf) = _ from hw,physicalWeyl_eq x.F hf]
  rfl

/-- The orthogonal residual contributes only a unitary on the unused
leg, so the very same constant works for the enlarged field. -/
theorem cost {A : Op Y} {M : ℝ} (h : StationWeylCost (originalSectors x) R A M) :
    StationWeylCost (originalSectors x) R ((C.install R).left.pull A) M := by
  apply stationCopyIdle h (C.install R) R
  intro ι _ f L₀ hf
  obtain ⟨g,hg,r,he,ho⟩ := stationCopyTest C.E hf
  let U (i : ι) := stationPrefixIdleLift R (screenWeyl x.F (r i))
  refine ⟨g,U,hg,fun i => ?_,fun i => ?_⟩
  · rw [show unitaryOp (U i) = _ from stationPrefixIdleLift_op R _]
    exact C.outside R (ho i) A
  · let u : QG.Scalar.Laboratory.dialScreen := Geometry.amplitudePoint (hg.2.1 i)
    have hOrth : (⟪r i, C.E u⟫_ℂ).im = 0 := congrArg Complex.im (ho i u)
    rw [test_weyl R (hf.2.1 i),test_weyl R (hg.2.1 i),he i,
      stationScreenOrthogonal x.F hOrth,C.field,
      show unitaryOp (U i) = _ from stationPrefixIdleLift_op R _,← stationLeft_mul]
    exact congrArg (fun A => R.left.pull (unitaryOp (screenWeyl x.F (r i))) * R.left.pull A)
      (C.weyl u).symm

end StationCopy
end QG.Scalar.Measurements.Stations
