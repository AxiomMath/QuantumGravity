import QG.Scalar.Measurements.Stations.Pulses.StationPredictionReaderIdle
import QG.Scalar.Measurements.Stations.Pulses.StationPredictionReaderStock

/-! One retuned returned reader in the exact prediction path. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson QG.Witness QG.Recognition
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (Record)
open private stationColumns_total from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns
open private pair_total_of_total from QG.Scalar.Laboratory.Paths.PathCoordinateJoin
open private stationPull_commute from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x}

private theorem stationProgrammedSharp_commutes_field
    {ι Key : Type} {lab : Apparatus x} {T : OscFrame w ι}
    {R : Columns lab.equipment (StationNumberLabel ι Key)} {I : Finset ι}
    {key : Key} {L : ℝ} {F : Unitary lab.H lab.H}
    {B : Flag lab R key L} {cut program : Op lab.H}
    (P : ProgramFlip lab R B F cut program) (hF : Sharp lab T R I key F)
    (A : Op x.H)
    (hA : ∀ i ∈ I, (∀ t : ℝ, Commute A (unitaryOp (w.W (t • T.q i)))) ∧
      (∀ t : ℝ, Commute A (unitaryOp (w.W (t • T.p i))))) :
    Commute (lab.split.left.pull A) (unitaryOp (stationProgrammedSharp P)) := by
  obtain ⟨U,hU⟩ := P.onColumns
  have hId : Total (fun a : x.H.E => a) := (totalSpan _).mpr (by simp)
  have hFixed : pullOp P.tune.symm (lab.split.left.pull A) = lab.split.left.pull A := by
    apply onTotal (pair_total_of_total lab.split hId (stationColumns_total R))
    rintro ⟨a,⟨b,y⟩,z⟩
    have hInv : P.tune.symm (lab.split.pair a (R.V (b,y) z)) =
        lab.split.pair a (R.V (b,y) ((U (y key)).symm z)) := by
      apply P.tune.symm_apply_eq.mpr
      rw [hU, LinearIsometryEquiv.apply_symm_apply]
    change P.tune (lab.split.left.pull A (P.tune.symm (lab.split.pair a (R.V (b,y) z)))) =
      lab.split.left.pull A (lab.split.pair a (R.V (b,y) z))
    rw [hInv, lab.split.first, hU, LinearIsometryEquiv.apply_symm_apply, lab.split.first]
  rw [stationProgrammedSharp_op, ProgramFlip.sharpMap, ← hFixed]
  exact stationPull_commute P.tune.symm (stationSharp_commutes_field hF A hA)

variable {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
  {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
  {C₅ : Encoder} {L C : ℝ}
variable {A : Slots P k} {E : Code k C₅} {θ : P.box} {T : PilotPlan w P N L C}
  {D : Reader w S A T} {W : Writer w S P A E θ L C}

local notation "Row" => StationRows.Group k A.layout.rows

def stationPredictionReaderAxes (D : Reader w S A T) (r : Record) (i : Row) :
    AxisIndex ↥(A.layout.group i) → Amp :=
  returnedGroup w S (P.z (T.estimate r).val) L (D.date r i) (D.frame r i) (A.layout.group i) 0

private theorem stationPredictionReaderAux (K : PredictedBatteryPath D W) :
    ∃ E' : Hilbert, ∃ J : Split x.H E' K.joint, ∀ A : Op x.H,
      J.left.pull A = K.reader.left.pull (D.lab.split.left.pull A) := by
  obtain ⟨E',⟨R⟩⟩ := hasSplit D.lab.equipment W.lab.equipment
  obtain ⟨J,_,hJ,_,_⟩ := QG.Scalar.Records.reassociateSplit_exists D.lab.split K.reader R
  exact ⟨E',J,hJ⟩

def stationPredictionReaderStep (K : PredictedBatteryPath D W) (F : Sectors x.H)
    (hF : x.F = F.fock c.hbar) (hL : 0 < L) (M : Mask) (r : Record) (hr : r ∈ T.records) (i : Row) :
    StationPrefixStep (stationReaderPrefixOrbit K) (stationReaderPrefixEquipment K)
      (stationReaderPrefixCut K) (A.layout.group i) where
  axes := stationPredictionReaderAxes D r i
  shift := stationReturnedGroup_shift S (P.z (T.estimate r).val) hL (D.date r i) (D.frame r i) (A.layout.group i)
  unitary := stationPrefixIdleLift K.reader
    (stationPrefixReturned (D.returned r i) (stationProgrammedSharp (D.retune M r i)))
  derivative := by
    intro f hf v p hp hDeriv
    let g := stationPredictionReaderAxes D r i
    let raw := stationProgrammedSharp (D.retune M r i)
    let U := stationPrefixReturned (D.returned r i) raw
    let V := stationPrefixIdleLift K.reader U
    have hg := stationReturnedGroup_shift S (P.z (T.estimate r).val) hL (D.date r i)
      (D.frame r i) (A.layout.group i)
    obtain ⟨hValid,hOrth⟩ := stationReturnedResidual_orthogonal g hg hf
    let hRaw := stationSharpColumns_of_program (D.retune M r i) (D.sharpAtCentre r hr i)
    let aux := stationPredictionReaderAux K
    let J := aux.choose_spec.choose
    let lab' := stationPrefixOrbitApparatus J
    have hOrbit (a : Amp) (t : ℝ) : stationPrefixOrbit lab' a t = stationReaderPrefixOrbit K a t := by
      rw [stationPrefixOrbit_op, stationReaderPrefixOrbit, stationPrefixOrbit_op]
      exact aux.choose_spec.choose_spec _
    have hComm (t : ℝ) : Commute (stationPrefixOrbit lab' (stationReturnedResidual g f) t)
        (unitaryOp V) := by
      rw [hOrbit, stationReaderPrefixOrbit, stationPrefixIdleLift_op]
      apply stationPrefixIdle_commute K.reader
      exact stationPrefixReturned_residual_commutes F hF (D.returned r i)
        (stationProgrammedSharp_commutes_field (D.retune M r i) (D.sharpAtCentre r hr i))
        K.stock K.stockNorm hg hValid hOrth (Real.sqrt 2 * t)
    have hIn : HasDerivAt (fun t => stationPrefixOrbit lab' (stationReturnedResidual g f) t v)
        (Complex.I • p) 0 :=
      hDeriv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t =>
        DFunLike.congr_fun (hOrbit (stationReturnedResidual g f) t) v)
    have hRes := stationPrefix_derivative_commute V hComm hIn
    have hAxisAmp (j : AxisIndex ↥(A.layout.group i)) : Amplitude (g j) := by
      rcases j with ⟨j,_|_⟩
      · exact (hg.1 j).1
      · exact (hg.1 j).2
    let q (j : AxisIndex ↥(A.layout.group i)) := V (stationReaderPrefixEquipment K (j.1.val,j.2) v)
    have hAxis (j : AxisIndex ↥(A.layout.group i)) :
        HasDerivAt (fun t => stationPrefixOrbit lab' (g j) t (V v)) (Complex.I • q j) 0 := by
      simp only [hOrbit]
      exact stationPredictionReaderIdle_axis K.reader (D.returned r i) hRaw j
        (hAxisAmp j) 0 v (hp j.1.val j.1.property)
    have h := stationPrefix_derivative_combine w F hF g hg hf q hRes hAxis
    have hz : V (p + ∑ j : AxisIndex ↥(A.layout.group i),
        stationReturnedCoeff g f j • stationReaderPrefixEquipment K (j.1.val,j.2) v) =
        V p + ∑ j, stationReturnedCoeff g f j • q j := by
      simp only [← Complex.coe_smul, map_add, map_sum, map_smul, q]
    change HasDerivAt (fun t => stationReaderPrefixOrbit K f t (V v))
      (Complex.I • V (p + ∑ j : AxisIndex ↥(A.layout.group i),
        stationReturnedCoeff g f j • stationReaderPrefixEquipment K (j.1.val,j.2) v)) 0
    rw [hz]
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t =>
      DFunLike.congr_fun (hOrbit f t).symm (V v))
  preservesCut := by
    intro j hj
    rw [stationPrefixIdleLift_op, stationReaderPrefixCut]
    exact stationPrefixIdle_commute K.reader <| stationPrefixReturned_commutes_equipment _ _
      (stationSharpColumns_commutes_select
        (stationSharpColumns_of_program (D.retune M r i) (D.sharpAtCentre r hr i)) hj 0)
  preservesLadder := by
    intro j hj
    rw [stationPrefixIdleLift_op, stationReaderPrefixEquipment]
    exact stationPrefixIdle_commute K.reader <| stationPrefixReturned_commutes_equipment _ _
      (stationSharpColumns_commutes_quadrature
        (stationSharpColumns_of_program (D.retune M r i) (D.sharpAtCentre r hr i)) 0 j hj)

end QG.Scalar.Measurements.Stations
