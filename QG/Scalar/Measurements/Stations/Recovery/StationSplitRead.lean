import QG.Scalar.Measurements.Stations.Recovery.StationLocalRead
import QG.Scalar.Measurements.Stations.Recovery.StationSurvivorReceiver
import QG.Scalar.Measurements.Stations.Recovery.StationReceiverMemory
import QG.Scalar.Measurements.Stations.Readout.StationNumberBlockPull

/-! Install the whole survivor number split in the chronological local decoder. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Scalar.Records
open QG.ScalarModel.Null QG.Canonical.Null QG.Canonical.StationRows QG.Canonical.Stations
open private receiverOther_eq from QG.Scalar.Measurements.Stations.Recovery.StationSurvivorReceiver

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {N : ℕ} {k : Scale N} {C₅ : Encoder}

private theorem stationSplit_innerReads {A : Layout k} {Q : Mask} {B H R : Hilbert}
    {I : Type} [Fintype I] {ports : Columns B (RegisterIndex A)} {record : Split (Register I) B H}
    (F : SurvivorReceiverFactors A Q ports record) (hQ : Q.card = 3)
    (J : Split (Logical k) R (SurvivorNumber k Q))
    (hJ : ∀ (X : Op (Logical k)) i j m,
      ⟪survivorNumberCol C₅ Q i m, J.left.pull X (survivorNumberCol C₅ Q j m)⟫_ℂ =
        ⟪ket i, X (ket j)⟫_ℂ)
    (decode : Channel H (Logical k))
    (hDecode : ∀ X, decode.pull X = F.input.left.pull (J.left.pull X)) :
    InnerReads A C₅ ports record Q decode := by
  intro r y rest v hv _
  let u₀ := F.records.pair
    (F.equipment.restSplit.pair (stationCountBasis _ (survivorReceiverIndex A Q (rest,y)).2) v) (ket r)
  have hket : ‖ket r‖ = 1 := (EuclideanSpace.basisFun I ℂ).orthonormal.1 r
  have hu₀ : ‖u₀‖ = 1 := by
    rw [pairNorm, pairNorm, (stationCountBasis _).orthonormal.1, hv, hket, one_mul, one_mul]
  refine ⟨fun i m => F.input.pair (survivorNumberRaw C₅ Q i m) u₀, ?_, ?_⟩
  · intro i m r' a z u
    rw [← F.column a z u r', F.input.inner]
    dsimp only [u₀]
    rw [F.records.inner, F.equipment.restSplit.inner, stationBasis_inner, ket_inner,
      survivorNumberRaw_entry,
      survivorRaw_weighted C₅ Q i m (fun d b => (letterCoeff k.level b (a (A.writtenPort d)) : ℂ))]
    rw [ite_congr (receiverOther_eq A Q a rest z y).eq (fun _ => rfl) (fun _ => rfl)]
    by_cases hr : r' = r
    · rw [ite_eq_left hr, mul_one]
      by_cases hz : z = y ∧ (∀ j, (¬∃ i : k.Ports, i.2.2 ∈ Q ∧ A.writtenPort i = j) → a j = rest j)
      · rw [ite_eq_left hz, ite_eq_left ⟨hr,hz⟩, one_mul]
        exact mul_comm _ _
      · rw [ite_eq_right hz, ite_eq_right (fun h => hz h.2), zero_mul, mul_zero]
    · simp only [hr, false_and, ite_false, mul_zero]
  · intro i i' X
    apply missing_sum_unnormalized Q hQ
    intro m
    have hscale (j : k.Places → Shares.String k.s) :
        (2 : ℂ) ^ (Fintype.card k.Places * k.s) • F.input.pair (survivorNumberRaw C₅ Q j m) u₀ =
          F.input.pair (survivorNumberCol C₅ Q j m) u₀ := by
      rw [survivorNumberCol_scale]
      exact (map_smul (pairWith F.input u₀) _ _).symm
    rw [hscale, hscale, hDecode X, F.input.first, F.input.inner, hJ X i i' m,
      inner_self_eq_norm_sq_to_K, hu₀]
    simp only [one_pow, RCLike.ofReal_one, mul_one]

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : QG.Canonical.Background x} {χ : Test} {b C L : ℝ} {ℋ : Harmonics}
  {P : Prior e χ b ℋ} {A : Slots P k} {T : PilotPlan w P N L C}

theorem stationSplitRead (D : Reader w S A T) (E : Code k C₅)
    (M Q : Mask) (hQ : Q.card = 3) (U : Unitary D.lab.equipment D.lab.equipment)
    (hPassive : PassiveUndo A.layout D.ports Q U)
    (hUndo : D.record.right.pull (unitaryOp U) ∈ memoryAlgebra D Q)
    (hFlags : ∀ j X, Flag A.layout D.ports j X →
      Commute (D.record.right.pull X) (D.record.right.pull (unitaryOp U)))
    {R : Hilbert} (J : Split (Logical k) R (SurvivorNumber k Q))
    (hJ : ∀ (X : Op (Logical k)) i j m,
      ⟪survivorNumberCol C₅ Q i m, J.left.pull X (survivorNumberCol C₅ Q j m)⟫_ℂ =
        ⟪ket i, X (ket j)⟫_ℂ) :
    ∃ (F : SurvivorReceiverFactors A.layout Q D.ports D.record) (L : ReadDecoder D E M Q),
      L.undo = U ∧ ∀ X, L.checked.inner.pull X =
        D.record.right.pull (F.equipment.split.left.pull (J.left.pull X)) := by
  obtain ⟨F⟩ := survivorReceiverFactors_exists A.layout Q D.ports D.record
  obtain ⟨retained, ⟨rest⟩⟩ := hasSplit R F.residual
  obtain ⟨pre, _, hPre, _, _⟩ := reassociateSplit_exists J F.input rest
  let I : Iso D.output D.output := LinearIsometry.id
  let K := stationChecked E pre I
  have hId (X : Op D.output) : isometry I X = X := by
    apply ContinuousLinearMap.ext
    intro u
    change I.toContinuousLinearMap.adjoint (X u) = X u
    exact adjointIso I (X u)
  have hDecode (X : Op (Logical k)) : K.inner.pull X = F.input.left.pull (J.left.pull X) := by
    rw [K.marginal]
    change isometry I (pre.left.pull X) = _
    rw [hId, hPre]
  have hAccess := receiverOccupation_access D F F.pull
  have hInner : Accessible (memoryAlgebra D Q) K.inner.pull := by
    intro X
    rw [hDecode]
    exact hAccess _
  have hConj (X : Op D.output) (hX : X ∈ memoryAlgebra D Q) :
      oneKraus (D.record.right.pull (unitaryOp U)) X ∈ memoryAlgebra D Q := by
    unfold memoryAlgebra at hUndo hX ⊢
    exact receiverGenerated_conjugate hUndo hX
  have hKept (X : Op D.output) (hX : X ∈ preservedIndicators D M Q) :
      (∀ Y, Commute X (F.input.left.pull Y)) ∧
      Commute X (D.record.right.pull (unitaryOp U)) := by
    rcases hX with hX | (⟨r,rfl⟩ | (hX | ⟨Y,⟨j,hY⟩,rfl⟩))
    · exact ⟨fun Y => hX _ (hAccess Y), hX _ hUndo⟩
    · refine ⟨fun Y => ?_, split_commute D.record _ _⟩
      rw [F.pull]
      exact split_commute D.record _ _
    · rw [Set.mem_singleton_iff.mp hX, Reader.vetoFlag]
      refine ⟨fun Y => ?_, split_commute D.record _ _⟩
      rw [F.pull]
      exact split_commute D.record _ _
    · refine ⟨fun Z => ?_, hFlags j Y hY⟩
      rw [F.pull]
      exact receiverSplit_right_commute D.record
        (receiverOccupation_flag_commute A.layout Q F.equipment Z j Y hY)
  let z : (Logical k).E := ket (fun _ _ => 0)
  have hz : ‖z‖ = 1 := (EuclideanSpace.basisFun _ ℂ).orthonormal.1 _
  let slice := stationBasisColumn pre z hz
  refine ⟨F, {
    undo := U
    passive := hPassive
    checked := K
    innerAligned := stationSplit_innerReads F hQ J hJ K.inner hDecode
    memory := inclusionChannel slice
    preserves := ?_
    messageAccess := ?_
    failureAccess := ?_
  }, rfl, fun X => (hDecode X).trans (F.pull (J.left.pull X))⟩
  · intro X hX
    obtain ⟨hKeep,hComm⟩ := hKept X hX
    have hRecover : pre.right.pull (isometry slice X) = X := by
      apply left_of_commute (swapLegs pre) z hz X
      intro Y
      change Commute X (pre.left.pull Y)
      rw [hPre]
      exact hKeep _
    change oneKraus (D.record.right.pull (unitaryOp U))
      (isometry I (pre.right.pull ((inclusionChannel slice).pull X))) = X
    rw [hId, station_inclusion_pull, hRecover]
    exact receiverUndo_preserves D.record U X hComm
  · intro X
    change oneKraus (D.record.right.pull (unitaryOp U)) (K.message X) ∈ memoryAlgebra D Q
    rw [K.message_eq]
    exact hConj _ (hInner _)
  · rw [K.failed_eq]
    exact hConj _ (hInner _)

end QG.Scalar.Measurements.Stations
