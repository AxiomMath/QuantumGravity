import QG.Scalar.Measurements.Stations.Writing.StationWriterBand
import QG.Scalar.Measurements.Stations.Writing.StationCopiedWriter

/-! Assembling the simultaneous writer endpoint on the initial field. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000

open Filter Set
open QG.ScalarModel.Stations (groupAt)
open MeasureTheory QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Canonical
open QG.Canonical.Stations QG.Canonical.StationFlags QG.Boson
open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)
open scoped Classical InnerProductSpace Interval
variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)
variable (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis)

open private stationAppliedInstalledInsertion_commute from
  QG.Scalar.Measurements.Stations.Writing.StationAppliedProduct

include hx in
private theorem written_order :
    unitaryOp B.written = (Finset.univ.toList.map (fun i => unitaryOp (B.write i))).prod := by
  let L := List.ofFn (fun i : Fin k.s => i)
  let A := fun i => unitaryOp (B.write i)
  have hFold (l : List (Fin k.s)) (V : Unitary Y Y) :
      unitaryOp (l.foldl (fun U i => U.trans (B.write i)) V) =
        (l.reverse.map A).prod * unitaryOp V := by
    induction l generalizing V with
    | nil => simp
    | cons i l ih =>
      rw [List.foldl_cons,ih,List.reverse_cons,List.map_append,List.prod_append,List.map_singleton,
        List.prod_singleton,mul_assoc]
      rfl
  have hl : L.Nodup := List.nodup_ofFn_ofInjective fun _ _ h => h
  have hp : (Finset.univ : Finset (Fin k.s)).toList.Perm L.reverse := by
    rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_reverse.mpr hl)]
    simp [L,List.mem_ofFn]
  have hc : (Finset.univ.toList.map A).Pairwise Commute := by
    rw [List.pairwise_map]
    exact (Finset.nodup_toList _).imp fun h => (B.writeCut_commute sh sectors basis hx h).1
  unfold written
  rw [hFold,(hp.map A).prod_eq' hc]
  exact mul_one _

/-- One phase for every bare vector, with the same chronological sharp
writer that initializes the reader. Only the bounded central cuts are
transported between the installations. -/
theorem writerEndpoint
    {ι : Type} {Z : ι → Submodule ℂ RealFrameAmbient} [∀ i, CompleteSpace (Z i)]
    (copies : StationCopies x Z) (row : Fin k.s → ι) (hr : Function.Injective row)
    (U : Fin k.s → ℝ → Unitary Y Y)
    (hu : ∀ i, StationSolution (B.writeDrive sh sectors basis hx i) 0 (U i))
    (V : ℝ → Unitary Y Y)
    {M D₀ δ η r κ : ℝ} (hD : 0 ≤ D₀) (hη : 0 ≤ η)
    (ha : ∀ i t, (B.writeDrive sh sectors basis hx i t).adjoint = -B.writeDrive sh sectors basis hx i t)
    (hb : ∀ i t, ‖B.writeDrive sh sectors basis hx i t‖ ≤ M)
    (hΔ : StationColumnChange x B.R ((copies.common.install B.R).left.pull
      (unitaryOp (V (3*(W β).σ)))) (Finset.univ.toList.map (fun i =>
        ((copies.own (row i)).install B.R).left.pull (unitaryOp (U i (3*(W β).σ))))).prod δ)
    (hc : ∀ i, ‖B.writeCut i‖ ≤ 1 ∧ StationWeylCost (originalSectors x) B.R (B.writeCut i) D₀ ∧
      StationColumnChange x B.R ((copies.common.install B.R).left.pull (B.writeCut i))
        (((copies.own (row i)).install B.R).left.pull (B.writeCut i)) η)
    (hu₀ : ∀ i, ∃ q : ℂ, ‖q‖ = 1 ∧ ∀ v ∈ B.inputs, ‖U i (3*(W β).σ) v - q • B.write i v‖ ≤ r)
    (hf : ∀ i, ∀ v ∈ B.inputs, ‖B.writeCut i v - B.write i v‖ ≤ κ) :
    ∃ q : ℂ, ‖q‖ = 1 ∧ ∀ v ∈ B.inputs, ‖V (3*(W β).σ) v - q • B.written v‖ ≤
      δ + k.s*(r+2*κ) + k.s*η*(1+k.s*D₀) := by
  let t := 3*(W β).σ
  let l := (Finset.univ : Finset (Fin k.s)).toList
  choose q hq hstep using hu₀
  have hcomm (i j : Fin k.s) (h : i ≠ j) :
      Commute (((copies.own (row i)).install B.R).left.pull (unitaryOp (U i t)))
        (((copies.own (row j)).install B.R).left.pull (B.writeCut j)) :=
    stationAppliedInstalledInsertion_commute copies B.R (fun he => h (hr he))
      _ M 0 (ha i) (hb i) (U i) (hu i) (B.writeCut j)
      (fun s => (B.writerApart sh sectors basis hx i j h s).2.1) t
  refine ⟨(l.map q).prod,?_,?_⟩
  · have hprod (a : List (Fin k.s)) : ‖(a.map q).prod‖ = 1 := by
      induction a with
      | nil => simp
      | cons i l ih => rw [List.map_cons,List.prod_cons,norm_mul,hq,ih,one_mul]
    exact hprod l
  intro v hv
  obtain ⟨z,hz,rfl⟩ := B.input_vacuum hv
  have h := stationCopiedWriter B.R copies.common (copies.own ∘ row) l (Finset.nodup_toList _)
    (V t) (fun i => U i t) B.write B.writeCut q z hz hD hη
    (fun i => (hc i).1) (fun i => (hc i).2.1) (fun i => (hc i).2.2)
    (fun _ _ h => (B.writeCut_commute sh sectors basis hx h).2) hcomm hΔ hq
    (fun i => hstep i _ hv) (fun i => hf i _ hv)
  have he : (l.map (fun i => unitaryOp (B.write i))).prod = unitaryOp B.written :=
    (B.written_order sh sectors basis hx).symm
  have h' := h.2
  rw [he,show l.length = k.s by simp [l] ] at h'
  exact h'

end StationSharpRows

end QG.Scalar.Measurements.Stations
