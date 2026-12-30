import QG.Scalar.BlackHoles.Records.Memory.JoinPhysicalArrivalDigits
import QG.Scalar.BlackHoles.Records.Memory.JoinRemovalTransport
import QG.Scalar.BlackHoles.Records.Memory.CappedRemovalRestriction

/-! Literal test vectors for the physical arrival's removed-mode coefficients. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch
open private fieldBodySlice from QG.Scalar.BlackHoles.Records.Memory.JoinPhysicalArrivalDigits
open private insertJoinDigits from QG.Scalar.BlackHoles.Records.Memory.JoinOldMemorySections
open private joinChargedColumn JoinModes from QG.Scalar.BlackHoles.Records.Memory.JoinOldRemoval
open private cappedRemovalColumn_sub joinOrdinaryColumn_sub from QG.Scalar.BlackHoles.Records.Memory.JoinRemovalTransport

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System field f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
variable {r : Q.Settings}

/-- Lift any full-old digit test and one installed body coordinate into
the original physical Hilbert space at arrival. -/
def physicalArrivalBodyTest (V : Run Q r) (j : Fin (D d R Q.start)) :
    Between (OldRegister Q.radiation) x.H :=
  x.J.toLinearIsometry.toContinuousLinearMap.comp
    ((pairWith Q.load.frame.divide
      (Q.load.P (Q.load.W.toContinuousLinearMap.adjoint (ket j)))).comp
      V.oldReceipt.fieldCode.toContinuousLinearMap)

set_option maxHeartbeats 850000 in
/-- The full-old section in a body coordinate is the adjoint of the
physical embedding of that test. -/
theorem physicalArrivalOldDigits_eq_adjoint (V : Run Q r) (u : x.H.E)
    (j : Fin (D d R Q.start)) :
    physicalArrivalOldDigits V u j = (physicalArrivalBodyTest V j).adjoint u := by
  apply eqByTotal (ket_total (OldString Q.radiation))
  intro a
  rw [ContinuousLinearMap.adjoint_inner_right]
  have ha : ⟪ket a, physicalArrivalOldDigits V u j⟫_ℂ = (physicalArrivalOldDigits V u j).ofLp a :=
    EuclideanSpace.basisFun_inner (OldString Q.radiation) ℂ _ _
  rw [ha]
  change ⟪ket j, Q.load.W (fieldBodySlice V a u)⟫_ℂ =
    ⟪x.J (Q.load.frame.divide.pair (V.oldReceipt.fieldCode (ket a))
      (Q.load.P (Q.load.W.toContinuousLinearMap.adjoint (ket j)))), u⟫_ℂ
  change ⟪ket j, Q.load.W.toContinuousLinearMap (fieldBodySlice V a u)⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_left, fieldBodySlice, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  change ⟪Q.load.frame.divide.pair (V.oldReceipt.fieldCode (ket a))
      (Q.load.P (Q.load.W.toContinuousLinearMap.adjoint (ket j))), x.J.symm u⟫_ℂ = _
  rw [← x.J.inner_map_map, x.J.apply_symm_apply]

def physicalRemovedModeTest (V : Run Q r)
    (U : Unitary (Register (JoinModes (Q := Q))) (Register (JoinModes (Q := Q))))
    (a : JoinOldRemovalIndex V) (i : JoinModes (Q := Q)) : x.H.E :=
  let n := (cappedNumberDegreeEquiv V.oldReceipt.cap).symm ⟨a.2.2.1.succ, restoreOne a.2.2.2 i⟩
  let z := joinSpectralBasis V U ((joinNumberEquiv V).symm (Sum.inl n))
  physicalArrivalBodyTest V a.1
    (labelIso (insertJoinDigits Q a.2.1)
      (labelInclusion (centralFinalCutLabels V (joinOnlyPart Q)) z))

set_option maxHeartbeats 1350000 in
/-- Each actual capped removal coordinate on the projected arrival is
a physical matrix coefficient at its restored occupation. The label
includes the body coordinate and the literal complementary old digits. -/
theorem joinRemovalFrom_physicalArrival_entry (V : Run Q r)
    (U : Unitary (Register (JoinModes (Q := Q))) (Register (JoinModes (Q := Q))))
    (u : x.H.E) (a : JoinOldRemovalIndex V) (i : JoinModes (Q := Q)) :
    (U.symm (joinRemovalFrom V U (physicalArrivalOldDigits V u) a)).ofLp i =
      (Real.sqrt ((a.2.2.2.val i : ℝ) + 1) : ℂ) * ⟪physicalRemovedModeTest V U a i, u⟫_ℂ := by
  rw [joinRemovalFrom, U.symm_apply_apply, cappedRemovalColumn_entry]
  congr 1
  rw [show (joinOrdinaryColumn V U
      (oldJoinSection Q a.2.1 (physicalArrivalOldDigits V u a.1))).ofLp _ =
      ⟪_, joinChargedColumn V (oldJoinSection Q a.2.1 (physicalArrivalOldDigits V u a.1))⟫_ℂ from rfl]
  rw [joinChargedColumn, ContinuousLinearMap.adjoint_inner_right, oldJoinSection,
    ContinuousLinearMap.adjoint_inner_right, physicalArrivalOldDigits_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  rfl

set_option maxHeartbeats 1300000 in
/-- An approximate physical comparison transfers to the installed
weighted removal chart at squared cost `‖S‖^2 * cap` times its physical
Hilbert error squared. No dimension factor enters. -/
theorem joinRemovalFrom_physicalArrival_difference_le (V : Run Q r)
    (U : Unitary (Register (JoinModes (Q := Q))) (Register (JoinModes (Q := Q))))
    (S : Op (Register (JoinModes (Q := Q)))) (u z : x.H.E) :
    ∑ a : JoinOldRemovalIndex V,
        ‖S (joinRemovalFrom V U (physicalArrivalOldDigits V u) a -
          joinRemovalFrom V U (physicalArrivalOldDigits V z) a)‖ ^ 2 ≤
      (‖S‖ ^ 2 * V.oldReceipt.cap) * ‖u - z‖ ^ 2 := by
  let w (j : Fin (D d R Q.start)) :=
    physicalArrivalOldDigits V u j - physicalArrivalOldDigits V z j
  have he (a : JoinOldRemovalIndex V) :
      joinRemovalFrom V U (physicalArrivalOldDigits V u) a -
          joinRemovalFrom V U (physicalArrivalOldDigits V z) a =
        joinRemovalFrom V U w a := by
    rw [joinRemovalFrom, joinRemovalFrom, joinRemovalFrom, ← U.map_sub,
      ← cappedRemovalColumn_sub, ← joinOrdinaryColumn_sub, ← map_sub]
  simp_rw [he]
  exact (joinRemovalFrom_weighted_le V U S w).trans
    (mul_le_mul_of_nonneg_left (physicalArrivalOldDigits_difference_le V u z) (by positivity))

end QG.Scalar.Records
