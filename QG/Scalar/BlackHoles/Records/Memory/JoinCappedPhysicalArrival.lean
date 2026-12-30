import QG.Scalar.BlackHoles.Records.Memory.JoinOldSwapTail
import QG.Scalar.BlackHoles.Records.Memory.JoinPhysicalRemovalCoordinates

/-! The installed receipt pays for the full old-count cutoff on physical arrival. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch
open private oldCountExcessArray oldCountExcessArray_sq oldCountExcessArray_sub from QG.Scalar.BlackHoles.Records.Memory.JoinPhysicalArrivalTail
open private insertJoinDigits from QG.Scalar.BlackHoles.Records.Memory.JoinOldMemorySections
open private joinChargedColumn JoinModes from QG.Scalar.BlackHoles.Records.Memory.JoinOldRemoval
open private cappedRemovalColumn_sub joinOrdinaryColumn_sub from QG.Scalar.BlackHoles.Records.Memory.JoinRemovalTransport

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System field f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
variable {r : Q.Settings}

/-- Count both inherited lattice and join-only digits in the old receipt cap. -/
def receiptOldDigitCap (V : Run Q r) : Op (OldRegister Q.radiation) :=
  occupiedProjection (Finset.univ.filter (fun a => oldNumber Q.radiation a ≤ V.oldReceipt.cap))

private theorem receiptOldDigitCap_adjoint (V : Run Q r) :
    (receiptOldDigitCap V).adjoint = receiptOldDigitCap V := by
  rw [receiptOldDigitCap, ← ContinuousLinearMap.star_eq_adjoint, occupiedProjection, star_sum]
  simp only [diag, mu, ScalarModel.outer, ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]

set_option maxHeartbeats 950000 in
private theorem receiptOldDigitCap_apply (V : Run Q r) (z : (OldRegister Q.radiation).E)
    (a : OldString Q.radiation) :
    (receiptOldDigitCap V z).ofLp a =
      if oldNumber Q.radiation a ≤ V.oldReceipt.cap then z.ofLp a else 0 := by
  conv_lhs => rw [← EuclideanSpace.basisFun_inner]
  change ⟪ket a, receiptOldDigitCap V z⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_left, receiptOldDigitCap_adjoint, receiptOldDigitCap,
    occupiedProjection_ket]
  by_cases ha : oldNumber Q.radiation a ≤ V.oldReceipt.cap
  · have hm : a ∈ Finset.univ.filter (fun a => oldNumber Q.radiation a ≤ V.oldReceipt.cap) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
    rw [ite_eq_left hm, ite_eq_left ha]
    exact EuclideanSpace.basisFun_inner (OldString Q.radiation) ℂ _ _
  · have hm : a ∉ Finset.univ.filter (fun a => oldNumber Q.radiation a ≤ V.oldReceipt.cap) :=
      fun h => ha (Finset.mem_filter.mp h).2
    rw [ite_eq_right hm, ite_eq_right ha, inner_zero_left]

/-- The physical arrival sections projected to the complete old-count cap. -/
def receiptCappedPhysicalArrivalDigits (V : Run Q r) (u : x.H.E) (j : Fin (D d R Q.start)) :
    (OldRegister Q.radiation).E :=
  receiptOldDigitCap V (physicalArrivalOldDigits V u j)

set_option maxHeartbeats 950000 in
/-- The norm cost of discarding high-count sections of the physical arrival
uses the receipt and admission errors on the same run. -/
theorem physicalArrival_countExcess_le_of_receipt (V : Run Q r) (v : Letters.E) (hv : ‖v‖ ≤ 1) :
    ∑ j, ∑ a ∈ Finset.univ.filter (fun a => V.oldReceipt.cap < oldNumber Q.radiation a),
      ‖(physicalArrivalOldDigits V (arrival A i R h v) j).ofLp a‖ ^ 2 ≤ (2 * |δ|) ^ 2 := by
  let z := admittedOldDigitVector V v
  let w := physicalArrivalOldDigits V (arrival A i R h v)
  have hz : ‖oldCountExcessArray V z‖ ≤ |δ| := by
    apply (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    rw [sq_abs, oldCountExcessArray_sq]
    exact admittedOld_countExcess_le_of_receipt V v hv
  have herr : ‖oldCountExcessArray V w - oldCountExcessArray V z‖ ≤ |δ| := by
    apply (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    rw [sq_abs, norm_sub_rev, ← oldCountExcessArray_sub, oldCountExcessArray_sq]
    refine le_trans ?_ (admittedOldDigits_physicalArrival_le V v hv)
    refine Finset.sum_le_sum fun j _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  rw [← oldCountExcessArray_sq]
  apply pow_le_pow_left₀ (norm_nonneg _)
  calc
    _ ≤ ‖oldCountExcessArray V w - oldCountExcessArray V z‖ + ‖oldCountExcessArray V z‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ |δ| + |δ| := add_le_add herr hz
    _ = _ := (two_mul |δ|).symm

set_option maxHeartbeats 1300000 in
/-- On accepted digits only the admission discrepancy contributes. On
rejected digits only the admitted tail contributes. Their squares add. -/
theorem admittedOldDigits_receiptCappedPhysicalArrival_le (V : Run Q r) (v : Letters.E) (hv : ‖v‖ ≤ 1) :
    ∑ j, ‖admittedOldDigitVector V v j - receiptCappedPhysicalArrivalDigits V (arrival A i R h v) j‖ ^ 2 ≤
      2 * δ ^ 2 := by
  let z := admittedOldDigitVector V v
  let w := physicalArrivalOldDigits V (arrival A i R h v)
  let tail (j : Fin (D d R Q.start)) := ∑ a ∈ Finset.univ.filter
    (fun a => V.oldReceipt.cap < oldNumber Q.radiation a), ‖(z j).ofLp a‖ ^ 2
  have hpoint (j : Fin (D d R Q.start)) :
      ‖z j - receiptOldDigitCap V (w j)‖ ^ 2 ≤ ‖z j - w j‖ ^ 2 + tail j := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    dsimp only [tail]
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    change ‖(z j).ofLp a - (receiptOldDigitCap V (w j)).ofLp a‖ ^ 2 ≤
      ‖(z j).ofLp a - (w j).ofLp a‖ ^ 2 +
        (if V.oldReceipt.cap < oldNumber Q.radiation a then ‖(z j).ofLp a‖ ^ 2 else 0)
    rw [receiptOldDigitCap_apply]
    by_cases ha : oldNumber Q.radiation a ≤ V.oldReceipt.cap
    · rw [ite_eq_left ha, ite_eq_right (not_lt_of_ge ha), add_zero]
    · rw [ite_eq_right ha, ite_eq_left (lt_of_not_ge ha), sub_zero]
      exact le_add_of_nonneg_left (sq_nonneg _)
  change (∑ j, ‖z j - receiptOldDigitCap V (w j)‖ ^ 2) ≤ _
  calc
    _ ≤ ∑ j, (‖z j - w j‖ ^ 2 + tail j) := Finset.sum_le_sum fun j _ => hpoint j
    _ ≤ δ ^ 2 + δ ^ 2 := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (admittedOldDigits_physicalArrival_le V v hv) (admittedOld_countExcess_le_of_receipt V v hv)
    _ = _ := (two_mul _).symm

set_option maxHeartbeats 1700000 in
/-- The physical lifted test itself can be projected to the full old-count
cap before the removed-mode coefficient is read. -/
theorem joinRemovalFrom_receiptCappedPhysicalArrival_entry (V : Run Q r)
    (U : Unitary (Register (JoinModes (Q := Q))) (Register (JoinModes (Q := Q))))
    (u : x.H.E) (a : JoinOldRemovalIndex V) (i : JoinModes (Q := Q)) :
    let n := (cappedNumberDegreeEquiv V.oldReceipt.cap).symm ⟨a.2.2.1.succ, restoreOne a.2.2.2 i⟩
    let z := joinSpectralBasis V U ((joinNumberEquiv V).symm (Sum.inl n))
    let test := labelIso (insertJoinDigits Q a.2.1)
      (labelInclusion (centralFinalCutLabels V (joinOnlyPart Q)) z)
    (U.symm (joinRemovalFrom V U (receiptCappedPhysicalArrivalDigits V u) a)).ofLp i =
      (Real.sqrt ((a.2.2.2.val i : ℝ) + 1) : ℂ) *
        ⟪physicalArrivalBodyTest V a.1 (receiptOldDigitCap V test), u⟫_ℂ := by
  dsimp only
  rw [joinRemovalFrom, U.symm_apply_apply, cappedRemovalColumn_entry]
  congr 1
  rw [show (joinOrdinaryColumn V U
      (oldJoinSection Q a.2.1 (receiptCappedPhysicalArrivalDigits V u a.1))).ofLp _ =
      ⟪_, joinChargedColumn V (oldJoinSection Q a.2.1 (receiptCappedPhysicalArrivalDigits V u a.1))⟫_ℂ from rfl]
  rw [joinChargedColumn, ContinuousLinearMap.adjoint_inner_right, oldJoinSection,
    ContinuousLinearMap.adjoint_inner_right, receiptCappedPhysicalArrivalDigits,
    ← ContinuousLinearMap.adjoint_inner_left, receiptOldDigitCap_adjoint,
    physicalArrivalOldDigits_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  rfl

set_option maxHeartbeats 850000 in
private theorem receiptOldDigitCap_norm_le (V : Run Q r) (w : (OldRegister Q.radiation).E) :
    ‖receiptOldDigitCap V w‖ ≤ ‖w‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [receiptOldDigitCap_apply]
  by_cases ha : oldNumber Q.radiation a ≤ V.oldReceipt.cap
  · rw [ite_eq_left ha]
  · rw [ite_eq_right ha, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _

set_option maxHeartbeats 1400000 in
/-- Finite-tensor or restored-vector approximation in the physical
Hilbert norm remains valid after the complete old-count projection and
transport to the installed weighted removal array. -/
theorem joinRemovalFrom_receiptCappedPhysicalArrival_difference_le (V : Run Q r)
    (U : Unitary (Register (JoinModes (Q := Q))) (Register (JoinModes (Q := Q))))
    (S : Op (Register (JoinModes (Q := Q)))) (u z : x.H.E) :
    ∑ a : JoinOldRemovalIndex V,
        ‖S (joinRemovalFrom V U (receiptCappedPhysicalArrivalDigits V u) a -
          joinRemovalFrom V U (receiptCappedPhysicalArrivalDigits V z) a)‖ ^ 2 ≤
      (‖S‖ ^ 2 * V.oldReceipt.cap) * ‖u - z‖ ^ 2 := by
  let w (j : Fin (D d R Q.start)) :=
    receiptOldDigitCap V (physicalArrivalOldDigits V u j - physicalArrivalOldDigits V z j)
  have he (a : JoinOldRemovalIndex V) :
      joinRemovalFrom V U (receiptCappedPhysicalArrivalDigits V u) a -
          joinRemovalFrom V U (receiptCappedPhysicalArrivalDigits V z) a =
        joinRemovalFrom V U w a := by
    rw [joinRemovalFrom, joinRemovalFrom, joinRemovalFrom, ← U.map_sub,
      ← cappedRemovalColumn_sub, ← joinOrdinaryColumn_sub, ← map_sub,
      receiptCappedPhysicalArrivalDigits, receiptCappedPhysicalArrivalDigits, ← map_sub]
  have hmass : (∑ j, ‖w j‖ ^ 2) ≤ ‖u - z‖ ^ 2 := by
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (physicalArrivalOldDigits_difference_le V u z)
    exact pow_le_pow_left₀ (norm_nonneg _) (receiptOldDigitCap_norm_le V _) 2
  simp_rw [he]
  exact (joinRemovalFrom_weighted_le V U S w).trans (mul_le_mul_of_nonneg_left hmass (by positivity))

end QG.Scalar.Records
