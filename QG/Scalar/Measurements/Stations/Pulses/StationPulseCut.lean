import QG.Scalar.Measurements.Stations.Writing.StationWeylProjection
import QG.Scalar.Measurements.Stations.QuantumFields.StationExchange
import QG.Scalar.Measurements.Stations.Pulses.StationPredictionReaderIdle
import QG.Scalar.Measurements.Stations.Writing.StationMoveAmplify

/-! Control the returned and amplified pulse cut by the two equipment count tails. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness
open QG.Canonical.StationFlags
open private stationSharp_involutive from QG.Scalar.Measurements.Stations.QuantumFields.StationExchange
open private stationMoveAmplify_pull from QG.Scalar.Measurements.Stations.Writing.StationMoveAmplify
open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x}
  {ι Key : Type} {lab : Apparatus x} {T : OscFrame w ι}
  {R : Columns lab.equipment (StationNumberLabel ι Key)}
  {I : Finset ι} {key : Key} {F : Unitary lab.H lab.H}
  {G : ℝ → AxisIndex ↥I → Amp}

/-- A conjugation that fixes the equipment count projection preserves the
cut representation, including after adjoining the idle factor. -/
theorem stationPulseCut (D : Return lab T I G) (hF : Sharp lab T R I key F)
    (cap : ℕ) (A : Op lab.H)
    (ha : ∀ a b y u v, let z := lab.split.pair (T.V a u) (R.V (b,y) v)
      A z = if (∑ j ∈ I, a j) ≤ cap ∧ (∑ j ∈ I, b j) ≤ cap then F z else 0)
    (W : Unitary lab.H lab.H) {K Y : Hilbert} (J : Split lab.H K Y) :
    let Q := lab.split.right.pull (stationColumnProjection R {b | (∑ j ∈ I, b.1 j) ≤ cap})
    let P := J.left.pull Q
    let U := (W.trans (stationPrefixReturned D F)).trans W.symm
    let V := stationPrefixIdleLift J U
    let B := J.left.pull (pullOp W (pullOp D.identify A))
    pullOp W Q = Q → (∀ v, V (V v) = v) ∧ B = P * unitaryOp V * P ∧
      ∀ v, ‖B v - V v‖ ≤ ‖P v - v‖ + ‖P (V v) - V v‖ := by
  intro Q P U V B hW
  obtain ⟨hQnorm, _, hA⟩ := stationWeylProjection D hF cap A ha
  have hFInv (v : lab.H.E) : F (F v) = v := stationSharp_involutive lab T R I key F hF v
  have hUInv (v : lab.H.E) : U (U v) = v := by
    simp only [U, stationPrefixReturned, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.symm_apply_apply, hFInv]
  have hUSymm : U.symm = U :=
    LinearIsometryEquiv.ext fun v => U.symm_apply_eq.mpr (hUInv v).symm
  have hLift : unitaryOp V = J.left.pull (unitaryOp U) := stationPrefixIdleLift_op J U
  have hVSymm : unitaryOp V.symm = unitaryOp V := calc
    _ = J.left.pull (unitaryOp U.symm) := (stationMoveAmplify_pull J U).2.symm
    _ = J.left.pull (unitaryOp U) := by rw [hUSymm]
    _ = _ := hLift.symm
  have hVInv (v : Y.E) : V (V v) = v := by
    have hv : V.symm v = V v := DFunLike.congr_fun hVSymm v
    rw [← hv, V.apply_symm_apply]

  have hMul (C E : Op lab.H) : pullOp W (C * E) = pullOp W C * pullOp W E := by
    apply ContinuousLinearMap.ext
    intro v
    change W.symm (C (E (W v))) = W.symm (C (W (W.symm (E (W v)))))
    rw [W.apply_symm_apply]
  have hCompress : B = P * unitaryOp V * P := calc
    B = J.left.pull (Q * unitaryOp U * Q) := by
      change J.left.pull (pullOp W (pullOp D.identify A)) = _
      rw [hA, hMul, hMul, hW]
      rfl
    _ = _ := by
      change _ = J.left.pull Q * unitaryOp V * J.left.pull Q
      simp only [hLift, ← stationLeft_mul]
  have hPnorm : ‖P‖ ≤ 1 := (pullNorm J.left.toOperation Q).trans hQnorm
  refine ⟨hVInv, hCompress, fun v => ?_⟩
  rw [hCompress]
  change ‖P (V (P v)) - V v‖ ≤ ‖P v - v‖ + ‖P (V v) - V v‖
  have hSplit : P (V (P v)) - V v =
      P (V (P v - v)) + (P (V v) - V v) := by
    simp only [map_sub]
    abel
  rw [hSplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  simpa only [one_mul, LinearIsometryEquiv.norm_map] using
    P.le_of_opNorm_le hPnorm (V (P v - v))

end QG.Scalar.Measurements.Stations
