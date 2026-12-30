import QG.Scalar.Measurements.Stations.Readout.StationSharpPrefixFold
import QG.Scalar.Measurements.Stations.Pulses.StationPredictionWriterStock
import QG.Scalar.Measurements.Stations.Readout.StationReturnFrame

/-! The covariance through the literal ordered list of returned writers. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (groupAt)
open private stationOrdinaryLift_op from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
  {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
  {C₅ : Encoder} {L C : ℝ}
variable {A : Slots P k} {E : Code k C₅} {θ : P.box}

private def stationPredictionWriterStep (W : Writer w S P A E θ L C) (F : Sectors x.H)
    (hF : x.F = F.fock c.hbar) (hL : 0 < L) (j : Fin k.s) :
    StationPrefixStep (stationPrefixOrbit W.lab) (stationWriterPrefixEquipment W)
      (stationWriterPrefixCut W) (groupAt k j none) where
  axes := returnedGroup w S (P.z θ.val) L (2*W.σ) W.T (groupAt k j none) 0
  shift := stationReturnedGroup_shift S (P.z θ.val) hL (2*W.σ) W.T (groupAt k j none)
  unitary := stationPrefixReturned (W.returned j) (W.sharp j)
  derivative := by
    intro f hf v p hp hDeriv
    let g := returnedGroup w S (P.z θ.val) L (2*W.σ) W.T (groupAt k j none) 0
    let D := W.returned j
    let U := stationPrefixReturned D (W.sharp j)
    have hg := stationReturnedGroup_shift S (P.z θ.val) hL (2*W.σ) W.T (groupAt k j none)
    obtain ⟨hr,hOrth⟩ := stationReturnedResidual_orthogonal g hg hf
    let code : k.Data := fun _ _ => 0
    let u := W.encoded (ket code)
    have hu : ‖u‖ = 1 := by
      rw [show u = W.encoded (stationRegisterBasis k.Data code) by rw [stationRegisterBasis_ket],
        W.encoded.norm_map]
      exact (stationRegisterBasis k.Data).orthonormal.norm_eq_one code
    have hComm (t : ℝ) : Commute (stationPrefixOrbit W.lab (stationReturnedResidual g f) t)
        (unitaryOp U) :=
      stationPrefixReturned_residual_commutes F hF D
        (stationSharp_commutes_field (W.sharpAtCentre j)) u hu hg hr hOrth (Real.sqrt 2 * t)
    have hRes := stationPrefix_derivative_commute U hComm hDeriv
    let q (i : AxisIndex ↥(groupAt k j none)) :=
      U (stationWriterPrefixEquipment W (i.1.val,i.2) v)
    have hAxis (i : AxisIndex ↥(groupAt k j none)) :
        HasDerivAt (fun t => stationPrefixOrbit W.lab (g i) t (U v)) (Complex.I • q i) 0 :=
      stationPrefixReturned_axis_derivative D (stationSharpColumns_of_sharp (W.sharpAtCentre j))
        i (2*k.level) v (hp i.1.val i.1.property)
    have h := stationPrefix_derivative_combine w F hF g hg hf q hRes hAxis
    have hz : U (p + ∑ s : AxisIndex ↥(groupAt k j none),
        stationReturnedCoeff g f s • stationWriterPrefixEquipment W (s.1.val,s.2) v) =
        U p + ∑ s, stationReturnedCoeff g f s • q s := by
      simp only [← Complex.coe_smul, map_add, map_sum, map_smul, q]
    rwa [← hz] at h
  preservesCut := fun i hi => stationPrefixReturned_commutes_equipment _ _
    (stationSharpColumns_commutes_select (stationSharpColumns_of_sharp (W.sharpAtCentre j)) hi _)
  preservesLadder := fun i hi => stationPrefixReturned_commutes_equipment _ _
    (stationSharpColumns_commutes_quadrature (stationSharpColumns_of_sharp (W.sharpAtCentre j)) _ i hi)

def stationPredictionWritten (W : Writer w S P A E θ L C) (v : k.Message.E) : W.lab.H.E :=
  (List.ofFn fun j => pullOp (W.returned j).identify (unitaryOp (W.sharp j))).foldl
    (fun u F => F u) (W.lab.split.pair x.o (W.encoded v))

/-- The ordinary covariance after all returned writer exchanges in the
order in `PredictedBatteryPath.initial`. -/
def stationPredictionWriterCovariance (W : Writer w S P A E θ L C) : Amp → Amp → ℝ :=
  (List.ofFn (fun j : Fin k.s => j)).foldl
    (fun D j => stationPrefixCovariance (2*(k.level : ℝ)+1)
      (returnedGroup w S (P.z θ.val) L (2*W.σ) W.T (groupAt k j none) 0) D)
    (fun f g => 2 * (pairAmp f g).re)

theorem stationPredictionWriterFold (W : Writer w S P A E θ L C) (F : Sectors x.H)
    (hF : x.F = F.fock c.hbar) (hL : 0 < L) (v : k.Message.E) (hv : ‖v‖ = 1) :
    Nonempty (StationPrefixMoments (stationPrefixOrbit W.lab) (stationWriterPrefixEquipment W)
      (stationPrefixUnused (fun j : Fin k.s => groupAt k j none) (List.ofFn fun j => j) Set.univ)
      (stationPredictionWritten W v) (stationPredictionWriterCovariance W) (2*(k.level : ℝ)+1)) := by
  obtain ⟨⟨M⟩,hCut⟩ := stationPredictionWriterStock W F hF v hv
  let l := List.ofFn (fun j : Fin k.s => j)
  have hDis : l.Pairwise (fun j i => Disjoint (groupAt k j none) (groupAt k i none)) := by
    apply List.pairwise_ofFn.mpr
    intro j i hij
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [groupAt, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp hq
    exact hij.ne (hp.symm.trans hq)
  have h := (stationPrefix_fold (stationPredictionWriterStep W F hF hL) l hDis
    (fun _ _ _ _ => Set.mem_univ _) (fun i _ => hCut i) M).1
  have hRun : stationPrefixRun (stationPredictionWriterStep W F hF hL) l
      (W.lab.split.pair x.o (W.encoded v)) = stationPredictionWritten W v := by
    change l.foldl (fun a i => stationPrefixReturned (W.returned i) (W.sharp i) a) _ = _
    unfold stationPredictionWritten
    rw [List.ofFn_comp' (fun j : Fin k.s => j)
      (fun j => pullOp (W.returned j).identify (unitaryOp (W.sharp j))), List.foldl_map]
    rfl
  rw [hRun] at h
  exact h

end QG.Scalar.Measurements.Stations
