import QG.Scalar.Measurements.Stations.Recovery.StationBandFactor
import QG.Scalar.Measurements.Stations.Writing.StationCountWait
import QG.Scalar.BlackHoles.Records.Memory.Prefixes

/-! The terminal equipment clock cancels on the entire logical algebra. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Witness QG.Recognition QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.Scalar.Records (swapLegs)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4200000

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)
    (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis)

local notation "Installed" => B.calibrated sh sectors basis hx
local notation "Logical" => StationRows.Logical k

open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option backward.isDefEq.respectTransparency true in
private theorem bandClock_ext {ι : Type} [Fintype ι] {K : Hilbert}
    (C D : Channel K (Register ι)) (h : ∀ a b, C.pull (mu a b) = D.pull (mu a b))
    (X : Op (Register ι)) : C.pull X = D.pull X := by
  rw [Records.expand_mu X]
  rw [map_sum C.pull,map_sum D.pull]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum C.pull,map_sum D.pull]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul C.pull,map_smul D.pull,h]

private theorem bandClock_test (D : Reader w S A T) {M Q : Mask} {d : ReadDecoder D E M Q}
    (R : StationBandDecoder d) (u : Unitary D.lab.equipment D.lab.equipment)
    (h : ∀ a b, pullOp u (R.test (mu a b)) = R.test (mu a b)) (X : Op Logical) :
    pullOp u (R.test X) = R.test X := by
  let read := Records.postChannel (Witness.rotation d.undo)
    (Records.postChannel R.factor.equipment.split.left R.read.split.left)
  let waited := Records.postChannel (Witness.rotation u) read
  have hRead (F : Op Logical) : read.pull F = R.test F := Witness.rotationPull d.undo _
  have hWaited (F : Op Logical) : waited.pull F = pullOp u (R.test F) := by
    rw [← hRead]
    exact Witness.rotationPull u _
  rw [← hWaited,← hRead]
  apply bandClock_ext (ι := k.Places → Shares.String k.s)
  intro a b
  rw [hWaited,hRead,h]

/-- The clock commutes with all local number moves, hence also with the
logical tests of the calibrated receiver on each public record. -/
theorem bandClock {M Q : Mask} {d : ReadDecoder Installed E M Q}
    (R : StationBandDecoder d) (r : ↥T.records) (s t : ℝ) (X : Op Logical) :
    let u := Oscillator.waitUnitary c.hbar B.readLab.A (L*(t-s))
    pullOp u ((Installed).blockRead (oneKraus ((Installed).record.right.pull (unitaryOp d.undo))
      (d.checked.inner.pull X)) r) = R.test X := by
  intro u
  have hMove (i : A.layout.Ports) (n m : ℕ) :
      Commute (unitaryOp u) (stationNumberMove (Installed).ports i n m) := by
    have h := stationCountWait_numberMove x B.reader (stationReaderFlagKey A.layout) B.scale s t i n m
    change Commute (unitaryOp (stationCopyBattery B.readLab L s t))
      (B.readLab.split.right.pull (stationNumberMove (Installed).ports i n m)) at h
    rw [stationCopyBattery_op] at h
    apply Records.left_injective (swapLegs B.readLab.split) x.o (Cutoffs.vacuumNorm x.D)
    rw [← stationLeft_mul,← stationLeft_mul]
    exact h.eq
  have hUnit (a b : k.Places → Shares.String k.s) :
      pullOp u (R.test (mu a b)) = R.test (mu a b) := by
    have hc : Commute (unitaryOp u) (R.test (mu a b)) := by
      rw [R.product.1 a b]
      apply Commute.list_prod_right
      intro Z hZ
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hZ
      exact R.product.2 j _ _ (unitaryOp u) (fun i _ => hMove i)
    apply ContinuousLinearMap.ext
    intro v
    exact u.symm_apply_eq.mpr (DFunLike.congr_fun hc.eq.symm v)
  rw [R.logical]
  exact bandClock_test Installed R u hUnit X

end StationSharpRows

end QG.Scalar.Measurements.Stations
