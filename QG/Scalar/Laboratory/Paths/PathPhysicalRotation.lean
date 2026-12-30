import QG.Scalar.Laboratory.Paths.PathDoubleRotation
import QG.Scalar.Laboratory.Paths.PathRebracket
import QG.Scalar.Laboratory.Resets.PathResetPreparation
import QG.Witness.Frames

/-! The continuous reset on the common field, memory and spectator. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Oscillator Approximation Recognition Witness Records QG.Canonical

open private pathCoordinates pathSlotIndex from QG.Scalar.Laboratory.Paths.PathPacket
open private pathMemoryWeyl_commutant from QG.Scalar.Laboratory.Paths.PathStored
open private halfTurnAngles from QG.Scalar.Laboratory.Paths.PathDoubleRotation

private abbrev pathDouble := oscillatorSpace (4 + 4)

private def pathAngles (θ : Paths.Slot → ℝ) : Fin 4 → ℝ := θ ∘ pathSlotIndex

private def pathMix (θ a u : Paths.Slot → ℝ) : Paths.Slot → ℝ :=
  fun i => Real.cos (θ i) * a i + Real.sin (θ i) * u i

private def pathMateMix (θ a u : Paths.Slot → ℝ) : Paths.Slot → ℝ :=
  fun i => Real.cos (θ i) * u i - Real.sin (θ i) * a i

private theorem pathRotation_join (θ a b : Paths.Slot → ℝ) :
    resetCoordinateRotation (pathAngles θ) (joinCoord (pathCoordinates a) (pathCoordinates b)) =
      joinCoord (pathCoordinates (pathMix θ a b)) (pathCoordinates (pathMateMix θ a b)) := by
  apply PiLp.ext
  rw [Fin.forall_fin_add]
  constructor <;> intro i
  · rw [resetCoordinateRotation_left, joinCoord_left, joinCoord_right, joinCoord_left]
    rfl
  · rw [resetCoordinateRotation_right, joinCoord_right, joinCoord_left, joinCoord_right]
    rfl

variable {c : Constants} {x : Realized c} {l : Layout} {r L : ℝ}
  (w : Field x) (R : Reset l r c) {S Y : Hilbert}
  (F : Split pathMemory S x.H) (J : Split x.H pathMemory Y)
  (D : Split pathMemory pathMemory pathDouble)

private def pathRot (θ : Paths.Slot → ℝ) : Unitary pathDouble pathDouble :=
  coordinateUnitary (resetCoordinateRotation (pathAngles θ))

/-- The physical two-family rotation, transported to the reached field-memory carrier. -/
def pathPhysicalRotation (θ : Paths.Slot → ℝ) : Unitary Y Y :=
  pathLiftRotation (pathRebracket F J D) (pathRot θ)

private theorem pathRot_continuous (v : Osc (4+4)) :
    Continuous (fun θ : Paths.Slot → ℝ => coordinateUnitary
      (resetCoordinateRotation (pathAngles θ)) v) := by
  have h : Continuous pathAngles := continuous_pi fun i => continuous_apply (pathSlotIndex i)
  let args (θ : Paths.Slot → ℝ) : (Fin 4 → ℝ) × Osc (4+4) := (pathAngles θ, v)
  have hargs : Continuous args := h.prodMk continuous_const
  change Continuous ((fun q : (Fin 4 → ℝ) × Osc (4+4) =>
    coordinateUnitary (resetCoordinateRotation q.1) q.2) ∘ args)
  exact (resetCoordinateUnitary_continuous (n := 4)).comp hargs

theorem pathPhysicalRotation_continuous (y : Y.E) :
    Continuous (fun θ => pathPhysicalRotation F J D θ y) :=
  pathLiftRotation_continuous (pathRebracket F J D) pathRot
    (fun v => pathRot_continuous v) y

theorem pathPhysicalRotation_zero :
    pathPhysicalRotation F J D 0 = LinearIsometryEquiv.refl ℂ Y.E := by
  have h0 : pathAngles 0 = 0 := rfl
  simp only [pathPhysicalRotation, pathRot, h0, resetCoordinateRotation_zero,
    coordinateUnitary_refl]
  exact pathLiftRotation_one (pathRebracket F J D)

variable (he : ∀ a b, F.left.pull (unitaryOp (pathMemoryWeyl a b)) =
  unitaryOp (displacement w R L a b))
variable (hD : ∀ q p u v : Coord 4,
  D.left.pull (unitaryOp (weylCoord 1 q p)) * D.right.pull (unitaryOp (weylCoord 1 u v)) =
    unitaryOp (weylCoord 1 (joinCoord q u) (joinCoord p v)))

include he in
theorem pathPhysicalRotation_fixes :
    Gate.FixesResetCommutant (pathStored_of_field_split w R F J he) (pathPhysicalRotation F J D) := by
  intro θ _ C hc
  change pullOp (pathPhysicalRotation F J D θ) (J.left.pull C) = J.left.pull C
  have hcomm (i : (Paths.Slot → ℝ) × (Paths.Slot → ℝ)) :
      Commute C (F.left.pull (unitaryOp (pathMemoryWeyl i.1 i.2))) := by rw [he]; exact hc _ _
  obtain ⟨T,rfl⟩ := pathSpectator_of_commutes F
    (fun i : (Paths.Slot → ℝ) × (Paths.Slot → ℝ) => unitaryOp (pathMemoryWeyl i.1 i.2))
    (fun A hA => pathMemoryWeyl_commutant A (fun a b => hA (a,b)))
    (pathPacketVector R) (pathPacketVector_norm R) C hcomm
  have hB : (pathRebracket F J D).right.pull T = J.left.pull (F.right.pull T) := by
    simpa only [D.left.total, D.right.total, F.left.total, J.right.total,
      (pathRebracket F J D).left.total, one_mul, mul_one] using
      pathRebracket_product F J D 1 1 T
  let K := pathRebracket F J D
  calc
    _ = pullOp (pathPhysicalRotation F J D θ) (K.left.pull 1 * K.right.pull T) := by
      rw [K.left.total, one_mul, hB]
    _ = _ := by
      rw [pathPhysicalRotation, pathLiftRotation_pull, unitPull, K.left.total, one_mul, hB]

include he hD in
theorem pathPhysicalRotation_weyl :
    Gate.RotatesResetWeyl (pathStored_of_field_split w R F J he) (pathPhysicalRotation F J D) := by
  intro θ _ a b u v
  let K := pathRebracket F J D
  have hpair (a b u v : Paths.Slot → ℝ) :
      Gate.pairedWeyl (pathStored_of_field_split w R F J he) a b u v =
        K.left.pull (unitaryOp (weylCoord 1 (joinCoord (pathCoordinates b) (pathCoordinates v))
          (joinCoord (pathCoordinates a) (pathCoordinates u)))) := by
    change J.left.pull (unitaryOp (displacement w R L a b)) * J.right.pull (unitaryOp (pathMemoryWeyl u v)) = _
    have h := pathRebracket_product F J D (unitaryOp (pathMemoryWeyl a b)) (unitaryOp (pathMemoryWeyl u v)) 1
    rw [F.right.total, (pathRebracket F J D).right.total, mul_one, mul_one, he] at h
    have hjoin := hD (pathCoordinates b) (pathCoordinates a) (pathCoordinates v) (pathCoordinates u)
    change D.left.pull (unitaryOp (pathMemoryWeyl a b)) *
      D.right.pull (unitaryOp (pathMemoryWeyl u v)) = _ at hjoin
    rw [hjoin] at h
    exact h.symm
  rw [hpair a b u v]
  change pullOp (pathPhysicalRotation F J D θ) _ =
    Gate.pairedWeyl (pathStored_of_field_split w R F J he) (pathMix θ a u) (pathMix θ b v)
      (pathMateMix θ a u) (pathMateMix θ b v)
  rw [hpair]
  have hcoord (q p : Coord (4+4)) :
      pullOp (pathRot θ) (unitaryOp (weylCoord 1 q p)) =
        unitaryOp (weylCoord 1 (resetCoordinateRotation (pathAngles θ) q)
          (resetCoordinateRotation (pathAngles θ) p)) := by
    apply ContinuousLinearMap.ext
    intro k
    exact coordinateUnitary_weyl _ _ _ _ k
  rw [← mul_one (K.left.pull _), ← K.right.total, pathPhysicalRotation, pathLiftRotation_pull]
  rw [hcoord, pathRotation_join, pathRotation_join, K.right.total, mul_one]

include hD in
private theorem pathPhysicalRotation_endpoint_vector
    (hV : D.pair (coordinateVacuum 4) (coordinateVacuum 4) = coordinateVacuum (4+4))
    (h : x.H.E) :
    pathPhysicalRotation F J D Gate.resetEndpoint (J.pair h (pathPacketVector R)) =
      pathTensorSwap F J (J.pair h (pathPacketVector R)) := by
  let P : Unitary pathMemory pathMemory := coordinateUnitary (LinearIsometryEquiv.neg ℝ (E := Coord 4))
  let V := QG.Scalar.Integration.splitUnitary J (LinearIsometryEquiv.refl ℂ x.H.E) P
  let U := pathPhysicalRotation F J D Gate.resetEndpoint
  have hUV : U = V.trans (pathTensorSwap F J) := by
    apply unitaryOnTotal (pathTripleTotal F J)
    rintro ⟨a,s,b⟩
    have hr : pathAngles Gate.resetEndpoint = halfTurnAngles := rfl
    change pathLiftRotation (pathRebracket F J D) (pathRot Gate.resetEndpoint)
      (J.pair (F.pair a s) b) = pathTensorSwap F J (V (J.pair (F.pair a s) b))
    have hs : pathRot Gate.resetEndpoint (D.pair a b) = D.pair (P b) a := by
      change coordinateUnitary (resetCoordinateRotation (pathAngles Gate.resetEndpoint))
        ((D.pair a b : pathDouble.E) : Osc (4+4)) = _
      rw [hr]
      exact joined_reset_endpoint D hV hD a b
    rw [← pathRebracket_pair F J D a s b, pathLiftRotation_pair, hs,
      pathRebracket_pair F J D (P b) s a, pathRebracket_pair F J D a s b]
    dsimp only [V]
    rw [QG.Scalar.Integration.splitUnitary_pair]
    change J.pair (F.pair (P b) s) a = pathTensorSwap F J (J.pair (F.pair a s) (P b))
    exact (pathTensorSwap_pair F J a s (P b)).symm
  change U (J.pair h (pathPacketVector R)) = _
  rw [hUV, LinearIsometryEquiv.trans_apply]
  dsimp only [V]
  rw [QG.Scalar.Integration.splitUnitary_pair]
  rw [show P (pathPacketVector R) = pathPacketVector R from pathPacketVector_parity R]
  rfl

include he hD in
theorem pathPhysicalRotation_endpoint
    (hV : D.pair (coordinateVacuum 4) (coordinateVacuum 4) = coordinateVacuum (4+4)) :
    Reduced (pullOp (pathPhysicalRotation F J D Gate.resetEndpoint)) (pathResetStart R J)
      (pathStored_of_field_split w R F J he).blank := by
  intro A
  rw [pathResetStart_swap w R F J he A, pathResetStart_read, pathResetStart_read]
  let y := J.pair x.o (pathPacketVector R)
  let U := pathPhysicalRotation F J D Gate.resetEndpoint
  let V := pathTensorSwap F J
  have hv : U y = V y := pathPhysicalRotation_endpoint_vector R F J D hD hV x.o
  change ⟪y, V.symm (A (V y))⟫_ℂ = ⟪y, U.symm (A (U y))⟫_ℂ
  rw [← V.inner_map_map y, ← U.inner_map_map y,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply, hv]

end QG.Scalar.Laboratory
