import QG.Boson.Ordinary
import QG.Scalar.Fields.Operators.PlaneVacuum
import QG.Scalar.Measurements.Stations.Pulses.StationPredictionReaderIdle

/-! Extend a regular Weyl plane by the identity on the other split factor. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields
open QG.ScalarModel QG.Boson QG.Approximation QG.Recognition QG.Witness
open QG.Scalar.Measurements.Stations (stationPrefixIdleLift stationPrefixIdleLift_op)

set_option autoImplicit false

/-- The left action of a regular Weyl plane on a split carrier is again a regular Weyl
plane with the same multiplication phase. -/
theorem flight_plane_idle {H K Y : Hilbert} {n : ℕ} (J : Split H K Y)
    (A : PlaneAction H n) :
    ∃ B : PlaneAction Y n, ∀ z, unitaryOp (B.W z) = J.left.pull (unitaryOp (A.W z)) := by
  let W (z : PhaseSpace n) := stationPrefixIdleLift J (A.W z)
  have hOp (z : PhaseSpace n) : unitaryOp (W z) = J.left.pull (unitaryOp (A.W z)) :=
    stationPrefixIdleLift_op J (A.W z)
  have hPair (z : PhaseSpace n) (u : H.E) (k : K.E) :
      W z (J.pair u k) = J.pair (A.W z u) k := by
    change unitaryOp (W z) (J.pair u k) = _
    rw [hOp, J.first]
    rfl
  refine ⟨{ W := W, zero := ?_, cont := ?_, mul := ?_ }, hOp⟩
  · intro v
    have hZero : unitaryOp (A.W 0) = 1 := ContinuousLinearMap.ext A.zero
    change unitaryOp (W 0) v = v
    rw [hOp, hZero, J.left.total, one_apply_eq_self]
  · intro v
    rw [continuous_iff_continuousAt]
    intro z
    apply unitary_tendsto_of_total (pairTotal J) W (W z) _ v
    rintro ⟨u, k⟩
    simp only [hPair]
    exact ((pairWith J k).continuous.tendsto (A.W z u)).comp ((A.cont u).tendsto z)
  · intro a b v
    have hMul : unitaryOp (W a) * unitaryOp (W b) =
        phase 1 ⟪quarter a,b⟫_ℝ • unitaryOp (W (a + b)) := by
      apply onTotal (pairTotal J)
      rintro ⟨u, k⟩
      change W a (W b (J.pair u k)) =
        phase 1 ⟪quarter a,b⟫_ℝ • W (a + b) (J.pair u k)
      rw [hPair, hPair, hPair, A.mul]
      exact map_smul (pairWith J k) _ _
    exact DFunLike.congr_fun hMul v

end QG.Scalar.Fields
