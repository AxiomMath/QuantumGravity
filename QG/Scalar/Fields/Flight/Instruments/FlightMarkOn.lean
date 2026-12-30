import QG.Scalar.Measurements.Stations.Writing.StationCopyChange
import QG.Scalar.Measurements.Stations.Writing.StationCopyGrazing
import QG.Scalar.Measurements.Stations.Readout.StationMarkUnits
import QG.Scalar.Measurements.Stations.Recovery.StationSurvivorMark

/-! Locality of the marked occupation factor on the returned Weyl axes. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Shares Boson Recognition Witness QG.Scalar.Measurements.Stations
open Canonical.StationFlags (AxisIndex axis)
open Records (postChannel)
open private transported_apply from QG.Scalar.BlackHoles.Records.Memory.Tensor
open private slice slice_left slice_right eq_of_slices from QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra
open private stationPull_apply stationPull_commute stationPull_symm
  from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn
open private mark_pair_smul_im_zero from QG.Scalar.Measurements.Stations.Readout.StationMarkUnits

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {w : Field x} {ι σ τ : Type}
    [Fintype ι] [Countable σ] [Countable τ] {e : (ι → ℕ) ≃ σ × τ}

private theorem flight_mark_commute {T : OscFrame w ι}
    (G : StationColumnFactor T.toColumns e) (X : Op (StationCountRegister σ))
    (B : Op x.H)
    (hB : ∀ i, (∀ t : ℝ, Commute B (unitaryOp (w.W (t • T.q i)))) ∧
      (∀ t : ℝ, Commute B (unitaryOp (w.W (t • T.p i))))) :
    Commute (G.split.left.pull X) B := by
  let basis := stationCountBasis σ
  let rest := stationCountBasis τ
  apply QG.Scalar.Laboratory.labAddressedMatrix_commutes T (G.split.left.pull X) B Finset.univ
    (fun i _ => hB i) (fun a b => ⟪basis (e a).1, X (basis (e b).1)⟫_ℂ *
      ⟪rest (e a).2, rest (e b).2⟫_ℂ)
  intro a b u v
  simp only [Finset.mem_univ, not_true_eq_false, false_implies, implies_true, ite_true]
  rw [← G.column a u, ← G.column b v, G.split.first, G.split.inner, G.restSplit.inner, mul_assoc]

theorem flight_mark_on {T : OscFrame w ι} {g : AxisIndex ι → Amp}
    {U : Unitary x.H x.H}
    (hU : ∀ j (t : ℝ) v, w.W (t • axis T j) (U v) = U (x.F.D (t • g j) v))
    (G : StationColumnFactor T.toColumns e) (X : Op (StationCountRegister σ))
    {I Y : Hilbert} (Q : Split x.H I Y) :
    StationMatrixOn Q g (Q.left.pull (pullOp U (G.split.left.pull X))) := by
  intro B _ hB
  have hPull (j : AxisIndex ι) (t : ℝ) :
      pullOp U (unitaryOp (w.W (t • axis T j))) = unitaryOp (x.F.D (t • g j)) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [stationPull_apply]
    change U.symm (w.W (t • axis T j) (U v)) = x.F.D (t • g j) v
    rw [hU, U.symm_apply_apply]
  have hBack (C : Op x.H) : pullOp U.symm (pullOp U C) = C := by
    simpa only [LinearIsometryEquiv.symm_symm] using stationPull_symm U.symm C
  apply eq_of_slices Q
  intro a b
  rw [slice_right, slice_left]
  have hAxis (j : AxisIndex ι) (t : ℝ) :
      Commute (pullOp U.symm (slice Q B a b)) (unitaryOp (w.W (t • axis T j))) := by
    have h : Commute (slice Q B a b) (unitaryOp (x.F.D (t • g j))) := by
      change _ * _ = _ * _
      simpa only [slice_left, slice_right] using
        congrArg (fun C : Op Y => slice Q C a b) (hB j t).eq
    rw [← hPull j t] at h
    simpa only [hBack] using stationPull_commute U.symm h
  have hMatrix := flight_mark_commute G X (pullOp U.symm (slice Q B a b)) fun i => by
    simpa [Canonical.StationFlags.axis] using And.intro (hAxis (i, false)) (hAxis (i, true))
  simpa only [stationPull_symm] using (stationPull_commute U hMatrix.symm).eq

theorem flight_mark_displacement {N : ℕ} {k : Scale N} {l : ℝ}
    {f : k.Ports → Bool → Amp} {patch : Fin 5 → Algebra x.H}
    {F : Canonical.MarkRead.Frame w k l f patch} {P : Apparatus x} {M : Mask}
    (hl : 0 < l) (G : SurvivorMarkFactors F P M) (X : Op (SurvivorNumber k M)) :
    G.displaced.left.pull X = G.field.split.left.pull X := by
  let U := w.W (l • dilate l F.centre)
  have hu := line_valid (dilate_valid hl F.validCentre) l
  have hComm : Commute (G.field.split.left.pull X) (unitaryOp U) := by
    apply flight_mark_commute G.field X (unitaryOp U)
    intro i
    refine ⟨fun t => ?_, fun t => ?_⟩
    · exact QG.Scalar.Laboratory.fixed_mark_commute w hu (line_valid (F.osc.skew.1 i).1 t)
        (mark_pair_smul_im_zero (F.calibrated i).1 t)
    · exact QG.Scalar.Laboratory.fixed_mark_commute w hu (line_valid (F.osc.skew.1 i).2 t)
        (mark_pair_smul_im_zero (F.calibrated i).2 t)
  rw [G.displacement]
  apply ContinuousLinearMap.ext
  intro v
  change (postChannel (inclusionChannel U.symm.toLinearIsometry) G.field.split.left).pull X v = _
  rw [transported_apply, LinearIsometryEquiv.symm_symm]
  have hEq : G.field.split.left.pull X (U (U.symm v)) =
      U (G.field.split.left.pull X (U.symm v)) :=
    DFunLike.congr_fun hComm.eq (U.symm v)
  rw [U.apply_symm_apply] at hEq
  exact hEq.symm

end QG.Scalar.Fields
