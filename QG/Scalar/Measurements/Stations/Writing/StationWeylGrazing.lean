import QG.Scalar.Measurements.Stations.Writing.StationGrazingCutAxis
import QG.Scalar.Measurements.Stations.Writing.StationGrazingResidual
import QG.Scalar.Measurements.Stations.Writing.StationGrazingReturn
import QG.Scalar.Measurements.Stations.Writing.StationWeylSwitch
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingLadder

/-! The installed two-sided linear cut on either grazing bump. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Witness QG.Recognition
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open Canonical Canonical.StationFlags QG.Scalar.Laboratory.NativePilotAdmission
open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)
open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]

/-- Dimension enters only through the number of axes, never through
the rank of the many-body cutoff. -/
theorem stationWeylGrazing {T : OscFrame w ι} {g : AxisIndex ι → Amp}
    {U : Unitary x.H x.H} {P A : Op x.H} {K M : ℝ}
    (hU : ∀ j (t : ℝ) v, w.W (t • axis T j) (U v) = U (x.F.D (t • g j) v))
    (hg : Shift (fun i => g (i,false)) (fun i => g (i,true)))
    (hM : 0 ≤ M) (hSize : ∀ j, normAmp (g j) ≤ M) (hK : 0 ≤ K)
    (hP : ∀ a z, P (T.V a z) = if (∑ i, (a i : ℝ)) ≤ K then T.V a z else 0)
    {u : ι → Bool → ℝ} (hA : PilotSettings.linearCut T u K P A)
    {Z Y : Hilbert} (J : Split x.H Z Y) :
    let B := J.left.pull (pullOp U A)
    let D := 2 * ‖grazingQuadratureVector u‖ * Real.sqrt K
    ‖B‖ ≤ D ∧ StationWeylCost (originalSectors x) J B
      (2*(Fintype.card (AxisIndex ι):ℝ)*M*(4*((⌊K⌋₊:ℝ)+1)^2*D)) := by
  intro B D
  have hNorm : ‖A‖ ≤ D := (grazingCompression_eq T P A K u hA).symm ▸
    grazingCompression_sharp_norm T P K hK hP u
  have hSelf : IsSelfAdjoint A := (grazingCompression_eq T P A K u hA).symm ▸
    grazingCompression_selfAdjoint T P K hK hP u
  have hCut : P * A = A := by
    have hId : P * P = P := by
      apply onTotal (QG.Scalar.Laboratory.labColumnTotal T.toColumns)
      rintro ⟨n,z⟩
      change P (P (T.V n z)) = P (T.V n z)
      rw [hP]
      split
      · exact (hP n z).trans (ite_eq_left ‹_›)
      · exact map_zero _
    apply onTotal (QG.Scalar.Laboratory.labColumnTotal T.toColumns)
    rintro ⟨n,z⟩
    change P (A (T.V n z)) = A (T.V n z)
    rw [hA]
    split
    · exact DFunLike.congr_fun hId _
    · exact map_zero _
  have hD := (norm_nonneg _).trans hNorm
  refine ⟨(pullNorm J.left.toOperation _).trans ((stationPullNorm _ _).trans hNorm),?_⟩
  apply stationWeylPlane _ _ g hg hM hSize _ (by positivity)
  · intro r hr ho
    have h := stationGrazingResidual hU (stationAxis_valid hg) hP hA hr ho
    change J.left.pull _ * J.left.pull _ = J.left.pull _ * J.left.pull _
    rw [stationLeft_mul,stationLeft_mul,h.eq]
  · intro j t v
    let W := unitaryOp ((originalSectors x).displacement (t • g j))
    let C := 4*((⌊K⌋₊:ℝ)+1)^2*D * |t|
    have hb : ‖W * pullOp U A - pullOp U A * W‖ ≤ C := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by dsimp only [C]; positivity) fun a => ?_
      refine (stationGrazingCutAxis hU (stationAxis_valid hg) hP hSelf hCut j t a).trans ?_
      dsimp only [C]
      gcongr
    have h := (pullNorm J.left.toOperation _).trans hb
    rw [map_sub,← stationLeft_mul,← stationLeft_mul] at h
    exact (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg v))

end QG.Scalar.Measurements.Stations
