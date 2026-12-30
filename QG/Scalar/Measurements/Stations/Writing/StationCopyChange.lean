import QG.Scalar.Measurements.Stations.Writing.StationCopyLab
import QG.Scalar.Measurements.Stations.Writing.StationCopyLocal
import QG.Scalar.Measurements.Stations.Cells.StationColumnEvolution

/-! Change an entire local matrix between two isometric copies of the ordinary field. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open Canonical.StationFlags
open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)
open Records (transportSplit)
open private transported_apply from QG.Scalar.BlackHoles.Records.Memory.Tensor
open private stationPull_apply from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {K Y : Hilbert}
  {ι : Type} {R : Split x.H K Y} {f : ι → Amp} {A : Op Y}

/-- Locality for the returned lines together with the entire equipment
algebra. Tests may themselves couple the field to any untouched modes. -/
def StationMatrixOn (R : Split x.H K Y) (f : ι → Amp) (A : Op Y) : Prop :=
  ∀ B : Op Y, (∀ X, Commute B (R.right.pull X)) →
    (∀ j (t : ℝ), Commute B (R.left.pull (unitaryOp (x.F.D (t • f j))))) → Commute B A

private theorem transported_left {H : Hilbert} (P : Split Y H Y) (U : Unitary Y Y) (A : Op Y) :
    (transportSplit P U).left.pull A = pullOp U (P.left.pull A) :=
  ContinuousLinearMap.ext (transported_apply U P.left A)

/-- Matching the Weyl axes suffices for an exact identity of the two
operators, including all their multiplicities. -/
theorem StationMatrixOn.transport (ha : StationMatrixOn R f A)
    (P Q : StationCopy x) (hf : ∀ j, Amplitude (f j)) (U : Unitary x.H x.H)
    (hu : ∀ j (t : ℝ) v, U (x.F.D (t • stationCopyAmp P.E (f j)) v) =
      x.F.D (t • stationCopyAmp Q.E (f j)) (U v)) :
    let V := stationPrefixIdleLift R U
    pullOp V.symm ((P.install R).left.pull A) = (Q.install R).left.pull A := by
  intro V
  have hp (a : x.H.E) (b : K.E) : V (R.pair a b) = R.pair (U a) b :=
    QG.Scalar.Integration.splitUnitary_pair R U (LinearIsometryEquiv.refl ℂ _) a b
  have hi (a : x.H.E) (b : K.E) : V.symm (R.pair a b) = R.pair (U.symm a) b := by
    apply V.symm_apply_eq.mpr
    rw [hp,U.apply_symm_apply]
  rw [← transported_left]
  apply stationCopyLocal
  intro B hb
  apply ha B
  · intro X
    apply hb
    rw [transported_left,P.equipment,Q.equipment]
    apply onTotal (pairTotal R)
    rintro ⟨a,b⟩
    rw [stationPull_apply,hi,R.second,R.second,LinearIsometryEquiv.symm_symm,hp,U.apply_symm_apply]
  · intro j t
    apply hb
    rw [transported_left,P.line R (hf j),Q.line R (hf j)]
    apply onTotal (pairTotal R)
    rintro ⟨a,b⟩
    rw [stationPull_apply,hi,R.first,R.first,LinearIsometryEquiv.symm_symm,hp]
    change R.pair (U (x.F.D (t • stationCopyAmp P.E (f j)) (U.symm a))) b =
      R.pair (x.F.D (t • stationCopyAmp Q.E (f j)) a) b
    rw [hu,U.apply_symm_apply]

theorem StationMatrixOn.change (ha : StationMatrixOn R f A)
    (P Q : StationCopy x) (hf : ∀ j, Amplitude (f j)) {U : Unitary x.H x.H}
    (hu : ∀ j (t : ℝ) v, U (x.F.D (t • stationCopyAmp P.E (f j)) v) =
      x.F.D (t • stationCopyAmp Q.E (f j)) (U v))
    {δ M : ℝ} (hδ : 0 ≤ δ) (hU : StationLiftBound x U δ)
    (h : StationWeylCost (originalSectors x) R A M) :
    StationColumnChange x R ((P.install R).left.pull A) ((Q.install R).left.pull A)
      (δ*(2*‖A‖+M)) := by
  rw [← ha.transport P Q hf U hu]
  exact (hU.change hδ (P.cost R h)).mono (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (pullNorm (P.install R).left.toOperation A)
      zero_le_two) le_rfl) hδ)

end QG.Scalar.Measurements.Stations
