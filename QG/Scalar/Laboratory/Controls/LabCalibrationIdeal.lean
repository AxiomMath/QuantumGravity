import QG.Scalar.Laboratory.Controls.LabIdealFlagChannel
import QG.Canonical.CheckPorts

/-! Exact normal ideal report and flag channels for the original fresh tests. -/

noncomputable section

open ContinuousLinearMap
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Witness Recognition QG.Scalar.Records QG.Canonical.Timing

open private isoFromKet isoFromKet_ket inclusion_entry stateAt_read
  coherentWordIso coherentWord_pull from QG.Scalar.Laboratory.Controls.LabIdealFlagChannel

/-- The coherent one-word read used by the standby and rail calibrations. -/
def labOneWordChannel : Channel (Register Lab.Letter) (Register Report) :=
  inclusionChannel coherentWordIso

theorem labOneWordChannel_pull (M : Op (Register Report)) :
    labOneWordChannel.pull M = oneWord M :=
  coherentWord_pull M

/-- The expressly recorded zero word used by the idle memory calibration. -/
def labBlankWordChannel : Channel (Register Lab.Letter) (Register Report) :=
  prepare (Register Lab.Letter) (stateAt (recorded .first (0, 0)))

theorem labBlankWordChannel_pull (M : Op (Register Report)) :
    labBlankWordChannel.pull M = blankWord M := by
  change (stateAt (recorded .first (0, 0))).read M • (1 : Op (Register Lab.Letter)) = _
  rw [stateAt_read]
  rfl

/-- The exact paired calibration target, including the held first
record when the second write is disabled. -/
def labWantedChannel (s : Program) (second : Bool) (k : Use) :
    Channel (Register Lab.Letter) (Register Report) :=
  if k = .entry then labOneWordChannel
  else if s.coherent then
    if s.writer && (k == .first || second) then labOneWordChannel else labBlankWordChannel
  else labIdealWordChannel s (if k = .second ∧ ¬second then .first else k)

theorem labWantedChannel_pull (s : Program) (second : Bool) (k : Use) (M : Op (Register Report)) :
    (labWantedChannel s second k).pull M = wanted s second k M := by
  unfold labWantedChannel wanted
  split_ifs
  · exact labOneWordChannel_pull M
  · exact labOneWordChannel_pull M
  · exact labBlankWordChannel_pull M
  · exact labIdealWordChannel_pull s _ M
  · exact labIdealWordChannel_pull s _ M

private def recordLabel (last copy : Bool) (l : Flag) : Report :=
  some (if last then (none, l) else (l, if copy then l else none))

private def fromRecordColumn (last copy : Bool) (l : Flag) :
    Between (Register Flag) (Register Report) :=
  outer (ket (recordLabel last copy l)) (ket l)

private theorem fromRecordColumn_mass (last copy : Bool) (v : (Register Flag).E) :
    ∑ l, ‖fromRecordColumn last copy l v‖ ^ 2 = ‖v‖ ^ 2 := by
  let b := (EuclideanSpace.basisFun Flag ℂ).toHilbertBasis
  have h := (hasSum_fintype fun l => ‖⟪b l, v⟫_ℂ‖ ^ 2).unique
    (basisSquares (K := Register Flag) b v)
  have hk (l : Flag) : ‖ket (recordLabel last copy l)‖ = 1 :=
    (EuclideanSpace.basisFun Report ℂ).norm_eq_one _
  calc
    _ = ∑ l : Flag, ‖⟪ket l, v⟫_ℂ‖ ^ 2 := by
      simp only [fromRecordColumn, outer, InnerProductSpace.rankOne_apply, norm_smul, hk, mul_one]
    _ = _ := by simpa only [b, ket, OrthonormalBasis.coe_toHilbertBasis] using h

/-- The original normal record read, including ready and the selected
layer and copy convention. -/
def labFromRecordChannel (last copy : Bool) : Channel (Register Flag) (Register Report) :=
  columnChannel (fromRecordColumn last copy) (fromRecordColumn_mass last copy)

theorem labFromRecordChannel_pull (last copy : Bool) (M : Op (Register Report)) :
    (labFromRecordChannel last copy).pull M = fromRecord last copy M := by
  apply operatorDiag
  intro v
  rw [labFromRecordChannel, column_read]
  simp only [fromRecord, sum_apply, inner_sum, smul_apply, fromRecordColumn, outer, diag, mu,
    InnerProductSpace.rankOne_apply, map_smul, inner_smul_left, inner_smul_right, inner_conj_symm,
    ev, recordLabel]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {β : Type} [Fintype β] {K : Hilbert}

private def optionSomeIso : Iso (Register β) (Register (Option β)) :=
  isoFromKet (fun l => ket (some l))
    ((EuclideanSpace.basisFun (Option β) ℂ).orthonormal.comp _ (Option.some_injective β))

private theorem optionSomeIso_ket (l : β) :
    optionSomeIso (ket l) = ket (some l) :=
  isoFromKet_ket (H := Register (Option β)) (fun l => ket (some l)) _ l

private theorem optionSome_pull (F : Op (Register (Option β))) :
    (inclusionChannel optionSomeIso).pull F =
      ∑ i, ∑ j, ⟪ket (some i), F (ket (some j))⟫_ℂ • mu i j := by
  conv_lhs => rw [expand_mu ((inclusionChannel optionSomeIso).pull F)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [inclusion_entry, optionSomeIso_ket, optionSomeIso_ket]

private def calibrationBlankReport (I : Channel (Register β) (Register Report)) (zero : β) :
    State (Register Report) :=
  (channelState I (stateAt zero)).choose

private theorem calibrationBlankReport_read (I : Channel (Register β) (Register Report))
    (zero : β) (M : Op (Register Report)) :
    (calibrationBlankReport I zero).read M = ev (ket zero) (I.pull M) := by
  rw [calibrationBlankReport, ← (channelState I (stateAt zero)).choose_spec M, stateAt_read]

/-- Attach the ideal ready flag to an accepted calibration. On a miss,
prepare the report of the exact prescribed empty input and retain the
entire input in the original `some` flag subregister. -/
def labCalibrationIdealFlags (R : Split (Register Report) (Register (Option β)) K)
    (I : Channel (Register β) (Register Report)) (accepted : Bool) (zero : β) :
    Channel (Register β) K :=
  if accepted then
    postChannel I (partialExpectation R (stateAt none))
  else
    postChannel (inclusionChannel optionSomeIso)
      (partialExpectation (swapLegs R) (calibrationBlankReport I zero))

/-- The exact ideal product-test equality of `Fresh.checked` for the
same supplied split, including the full missed `Option β` flag matrix. -/
theorem labCalibrationIdealFlags_pull (R : Split (Register Report) (Register (Option β)) K)
    (I : Channel (Register β) (Register Report)) (accepted : Bool) (zero : β)
    (M : Op (Register Report)) (F : Op (Register (Option β))) :
    (labCalibrationIdealFlags R I accepted zero).pull (R.left.pull M * R.right.pull F) =
      if accepted then ev (ket none) F • I.pull M
      else ev (ket zero) (I.pull M) •
        ∑ i, ∑ j, ⟪ket (some i), F (ket (some j))⟫_ℂ • mu i j := by
  unfold labCalibrationIdealFlags
  split_ifs
  · rw [postChannel_pull, (blankFresh R (stateAt none)).2 M F, map_smul, stateAt_read]
  · rw [postChannel_pull, (split_commute R M F).eq]
    change (inclusionChannel optionSomeIso).pull
      ((partialExpectation (swapLegs R) (calibrationBlankReport I zero)).pull
        ((swapLegs R).left.pull F * (swapLegs R).right.pull M)) = _
    rw [(blankFresh (swapLegs R) (calibrationBlankReport I zero)).2 F M, map_smul,
      calibrationBlankReport_read, optionSome_pull]

/-- Each missed calibration flag matrix unit acts as the same matrix unit
on the original input, with the prescribed empty report factor. -/
theorem labCalibrationIdealFlags_missed_mu (R : Split (Register Report) (Register (Option β)) K)
    (I : Channel (Register β) (Register Report)) (zero i j : β) (M : Op (Register Report)) :
    (labCalibrationIdealFlags R I false zero).pull
        (R.left.pull M * R.right.pull (mu (some i) (some j))) =
      ev (ket zero) (I.pull M) • mu i j := by
  rw [labCalibrationIdealFlags_pull]
  simp only [Bool.false_eq_true, ite_false]
  rw [← optionSome_pull]
  congr 1
  apply op_ext_ket
  intro u v
  rw [inclusion_entry, optionSomeIso_ket, optionSomeIso_ket]
  rw [QG.Scalar.Records.ketEntry (some i) (some j) (some u) (some v),
    QG.Scalar.Records.ketEntry i j u v]
  simp only [Option.some.injEq]

/-- Assemble the original fresh check using the supplied actual channel
and comparison bound, and the exact normal calibration ideal. -/
theorem labFresh_checked_of_error {c : Constants} {x : Realized c} {w : Field x}
    {ι : Type} {A : OscFrame w ι} {press : β → (ι → ℕ) → ι → ℕ}
    (o : QG.Canonical.Timing.Fresh A press) (accepted : Bool) (zero : β)
    (D : Channel x.H (Register Report)) (I : Channel (Register β) (Register Report))
    (ideal : Pull (Register β) (Register Report)) (hI : ∀ M, I.pull M = ideal M)
    (dt δ : ℝ) (inputs : Set (State (Register β)))
    (R : Split (Register Report) (Register (Option β)) K) (Φ : Pull (Register β) K)
    (hActual : FullFlags o.supply o.split R (waitMap x (c.length * dt) ∘ D.pull) Φ)
    (hError : ErrorLE Φ (labCalibrationIdealFlags R I accepted zero).pull δ inputs) :
    o.checked accepted zero D ideal dt δ inputs := by
  refine ⟨K, R, Φ, (labCalibrationIdealFlags R I accepted zero).pull, hActual, ?_, hError⟩
  intro M F
  rw [labCalibrationIdealFlags_pull, hI]

end QG.Scalar.Laboratory
