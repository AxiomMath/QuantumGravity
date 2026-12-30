import QG.Scalar.Measurements.Stations.Writing.StationMoveLines
import QG.Scalar.Measurements.Stations.Pulses.StationPredictionReaderIdle
import QG.Scalar.Measurements.Stations.Writing.StationCopyChange

/-! Transport a local returned matrix across two arbitrary identifications. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition QG.Witness QG.Canonical.StationFlags
open private stationPull_symm from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false

/-- Matching the returned Weyl lines transports the matrix with the full
equipment algebra retained. -/
theorem stationMoveTransport {c : Constants} {x : Realized c} {w : Field x}
    {ι : Type} [Fintype ι] {lab : Apparatus x} {T : OscFrame w ι} {I : Finset ι}
    {f g : ℝ → AxisIndex ↥I → Amp} (R : Return lab T I f) (T' : Return lab T I g)
    {A : Op lab.H} (hA : StationMatrixOn lab.split (f 0) (pullOp R.identify A))
    (U : Unitary x.H x.H)
    (h : ∀ j (t : ℝ) v, U (x.F.D (t • f 0 j) v) = x.F.D (t • g 0 j) (U v)) :
    let V := stationPrefixIdleLift lab.split U
    pullOp T'.identify A = pullOp V.symm (pullOp R.identify A) := by
  intro V
  obtain ⟨Q, hQ⟩ := stationMoveReturn R U h
  have hQId : Q.identify = V.symm.trans R.identify := hQ
  have hPullTrans (L M : Unitary lab.H lab.H) (B : Op lab.H) :
      pullOp (L.trans M) B = pullOp L (pullOp M B) :=
    ContinuousLinearMap.ext fun _ => rfl
  have hMove (B : Op lab.H) :
      pullOp Q.identify B = pullOp V.symm (pullOp R.identify B) := by
    rw [hQId, hPullTrans]

  let S := (V.trans T'.identify).trans R.identify.symm
  have hRel (B : Op lab.H) :
      pullOp S (pullOp R.identify B) = pullOp V (pullOp T'.identify B) := by
    have hIdentify : S.trans R.identify = V.trans T'.identify := by
      apply LinearIsometryEquiv.ext
      intro v
      simp only [S, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
    rw [← hPullTrans, hIdentify, hPullTrans]
  have hFixed (B : Op lab.H) (hB : pullOp Q.identify B = pullOp T'.identify B) :
      pullOp S (pullOp R.identify B) = pullOp R.identify B := by
    rw [hRel, ← hB, hMove, stationPull_symm]
  have hComm (B : Op lab.H) :
      Commute (unitaryOp S) B ↔ pullOp S B = B := by
    constructor
    · intro hB
      apply ContinuousLinearMap.ext
      intro v
      exact S.symm_apply_eq.mpr (DFunLike.congr_fun hB.eq v).symm
    · intro hB
      apply ContinuousLinearMap.ext
      intro v
      exact (S.symm_apply_eq.mp (DFunLike.congr_fun hB v)).symm

  have hMatrix : pullOp S (pullOp R.identify A) = pullOp R.identify A := by
    apply (hComm _).mp
    apply hA (unitaryOp S)
    · intro X
      apply (hComm _).mpr
      rw [← R.equipment X]
      exact hFixed _ ((Q.equipment X).trans (T'.equipment X).symm)
    · intro j t
      apply (hComm _).mpr
      rw [← R.axes j t]
      exact hFixed _ ((Q.axes j t).trans (T'.axes j t).symm)
  rw [hRel] at hMatrix
  calc
    pullOp T'.identify A =
      pullOp V.symm (pullOp V (pullOp T'.identify A)) :=
        (stationPull_symm V.symm (pullOp T'.identify A)).symm
    _ = _ := congrArg (pullOp V.symm) hMatrix

end QG.Scalar.Measurements.Stations
