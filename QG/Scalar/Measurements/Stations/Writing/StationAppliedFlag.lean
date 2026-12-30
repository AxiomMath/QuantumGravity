import QG.Scalar.Measurements.Stations.Pulses.StationPulseRow
import QG.Scalar.Measurements.Stations.Pulses.StationPulseStock
import QG.Scalar.Measurements.Stations.Recovery.StationEncodedStock
import QG.Scalar.Measurements.Stations.Writing.StationFlagTests

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Canonical QG.Canonical.StationFlags
open scoped Classical Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x}

open private StationBatteryExchange.equipmentWait from QG.Scalar.Measurements.Stations.Writing.StationProgramWait
open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option maxHeartbeats 1500000

/-- The full incoming writer level fixes the bare stock and kills its sharp exchanged image. -/
theorem stationAppliedFlag {N : ℕ} {k : Scale N}
    {τ Key' Group' Slot' : Type} [Fintype τ] [Fintype Key'] [Fintype Group'] [Fintype Slot']
    {Z I V H Y : Hilbert} {l : ℝ} (hL : 0 < l)
    (D : StationBatteryData (Fin k.s) Unit) (D' : StationBatteryData Group' Slot') :
    let key := stationWriterFlagKey k
    let lab := stationBatteryApparatus (ι := k.Ports) x D key hL
    ∀ (X : Split lab.equipment (StationEquipment τ Key' Group' Slot') Z)
      (U : Split Z I V) (R : Split x.H V Y) (J : Split lab.H H Y),
    (∀ A, R.right.pull (U.left.pull (X.left.pull A)) = J.left.pull (lab.split.right.pull A)) →
    ∀ {T : OscFrame w k.Ports} {p : Finset k.Ports} {g : ℝ → AxisIndex ↥p → Amp}
      {i : Fin k.s} {cap : ℕ} (A : StationBatteryExchange x D key hL T p i cap)
      (a t : ℝ) (S : Return lab T p g),
    let F := stationWaitedExchange J S A.sharp l a t
    let P := J.left.pull (stationLevelIndicator (ι := k.Ports) x D key hL i (true,()))
    let inputs := stationBareInput x X U R D.nominal D'.nominal k.level
    ‖P‖ ≤ 1 ∧ ∀ v ∈ inputs, P v = v ∧ P (F v) = 0 := by
  intro key lab X U R J hSplit T p g i cap A a t S F P inputs
  let Q (b : Bool) : Op lab.equipment :=
    (stationBatteryFlagSplit key i).left.pull (StationFlags.pointer (ket (b, ())))
  let M (b : Bool) : Op lab.H := lab.split.right.pull (Q b)
  let W := stationCopyBattery lab l a t
  let basis := stationEquipmentBasis k.Ports (Key k) (Fin k.s) Unit
  have hSharp : M true * unitaryOp A.sharp = unitaryOp A.sharp * M false := by
    refine stationLevelIndicator_intertwine (T := T) (x := x) (D := D) (key := key) (hL := hL)
      i (false, ()) (true, ()) (stationExchangeTag p (key i)) ?_ ?_
    · intro n v z
      exact ⟨_, stationBatterySharp_basis A n v z⟩
    · intro n z
      cases hz : z.1.2 (key i) <;> simp [stationExchangeTag, FlagStock.flip, hz]
  have hWait (b : Bool) : pullOp W (M b) = M b := by
    have hComm : M b * unitaryOp W = unitaryOp W * M b := by
      refine stationLevelIndicator_intertwine (T := T) (x := x) (D := D) (key := key) (hL := hL)
        i (b, ()) (b, ()) (fun _ z => z) ?_ (fun _ _ => Iff.rfl)
      intro n v z
      let phase := cis (-(t-a)*stationEquipmentLevel D key z)
      refine ⟨phase • T.V n v, ?_⟩
      calc
        _ = phase • lab.split.pair (T.V n v) (basis z) :=
          StationBatteryExchange.equipmentWait (D := D) (key := key) (hL := hL) t a (T.V n v) z
        _ = _ := ((pairWith lab.split (basis z)).map_smul phase (T.V n v)).symm
    apply ContinuousLinearMap.ext
    intro v
    change W.symm (M b (W v)) = M b v
    rw [show M b (W v) = W (M b v) from DFunLike.congr_fun hComm v, W.symm_apply_apply]
  have hReturn (b : Bool) : pullOp S.identify (M b) = M b := S.equipment (Q b)
  have hPullMul (G : Unitary lab.H lab.H) (B C : Op lab.H) :
      pullOp G (B * C) = pullOp G B * pullOp G C := by
    apply ContinuousLinearMap.ext
    intro v
    change G.symm (B (C (G v))) = G.symm (B (G (G.symm (C (G v)))))
    rw [G.apply_symm_apply]
  have hTransport (G : Unitary lab.H lab.H) (hG : ∀ b, pullOp G (M b) = M b)
      {B : Op lab.H} (hB : M true * B = B * M false) :
      M true * pullOp G B = pullOp G B * M false := by
    simpa only [hPullMul, hG] using congrArg (pullOp G) hB
  have hExchange : P * unitaryOp F = unitaryOp F * J.left.pull (M false) := by
    rw [show unitaryOp F = J.left.pull (pullOp W (pullOp S.identify (unitaryOp A.sharp))) from
      stationWaitedExchange_op J S A.sharp l a t]
    change J.left.pull (M true) * J.left.pull (pullOp W (pullOp S.identify (unitaryOp A.sharp))) =
      J.left.pull (pullOp W (pullOp S.identify (unitaryOp A.sharp))) * J.left.pull (M false)
    rw [stationLeft_mul, stationLeft_mul, hTransport W hWait (hTransport S.identify hReturn hSharp)]
  have hNorm : ‖P‖ ≤ 1 := by
    let K := stationBatteryFlagSplit (ι := k.Ports) (Slot := Unit) key i
    let u : (Register (Bool × Unit)).E := ket (true, ())
    have hu : ‖u‖ = 1 := by
      change ‖(ket (true, ()) : (Register (Bool × Unit)).E)‖ = 1
      rw [← stationRegisterBasis_ket]
      exact (stationRegisterBasis _).orthonormal.1 _
    have hp : ‖StationFlags.pointer (H := Register (Bool × Unit)) u‖ = 1 := by
      rw [StationFlags.pointer, InnerProductSpace.norm_rankOne, hu, one_mul]
    exact (pullNorm J.left.toOperation (M true)).trans
      ((pullNorm lab.split.right.toOperation (Q true)).trans
        ((pullNorm K.left.toOperation (StationFlags.pointer u)).trans hp.le))
  let reader := stationEquipmentBasis τ Key' Group' Slot' ((0,fun _ => true),D'.nominal)
  let L (z : I.E) := (pairWith (Records.swapLegs R) x.o).comp ((pairWith U z).comp (pairWith X reader))
  let letter (b : k.Ports → Bit) := stationLetterWord (Key := Key k) D.nominal k.level b
  have hCarry (b : Bool) (u : lab.equipment.E) (z : I.E) :
      J.left.pull (M b) (L z u) = L z (Q b u) := by
    change J.left.pull (lab.split.right.pull (Q b)) (R.pair x.o (U.pair (X.pair u reader) z)) =
      R.pair x.o (U.pair (X.pair (Q b u) reader) z)
    rw [← hSplit, R.second, U.first, X.first]
  have hKet (b : Bool) (r : StationLetterIndex k.Ports) :
      Q b (stationLetterKet (Key := Key k) D.nominal k.level r) =
        if b then stationLetterKet (Key := Key k) D.nominal k.level r else 0 := by
    change (stationBatteryFlagSplit key i).left.pull (StationFlags.pointer (ket (b, ())))
      (basis ((stationLetterNumber k.level r,fun _ => true),D.nominal)) =
      if b then basis ((stationLetterNumber k.level r,fun _ => true),D.nominal) else 0
    rw [stationEquipmentFlag_pointer]
    have hSlot : D.nominal i = () := Subsingleton.elim _ _
    cases b <;> simp [hSlot, basis]
  have hLetter (b : Bool) (r : k.Ports → Bit) : Q b (letter r) = if b then letter r else 0 := by
    cases b <;>
      simp only [letter, stationLetterWord, map_sum, map_smul, hKet, Bool.false_eq_true,
        ite_false, ite_true, smul_zero, Finset.sum_const_zero]
  have hBare (b : Bool) (v : Y.E) (hv : v ∈ inputs) :
      J.left.pull (M b) v = if b then v else 0 := by
    obtain ⟨_,f,rfl⟩ := hv
    cases b
    · rw [ite_eq_right (by decide : false ≠ true), map_sum]
      refine Finset.sum_eq_zero (fun r _ => ?_)
      change J.left.pull (M false) (L (f r) (letter r)) = 0
      rw [hCarry, hLetter, ite_eq_right (by decide : false ≠ true), map_zero]
    · rw [ite_eq_left rfl, map_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      change J.left.pull (M true) (L (f r) (letter r)) = L (f r) (letter r)
      rw [hCarry, hLetter, ite_eq_left rfl]
  refine ⟨hNorm,?_⟩
  intro v hv
  have hIn : P v = v := hBare true v hv
  have hOut : J.left.pull (M false) v = 0 := hBare false v hv
  have hAt : P (F v) = F (J.left.pull (M false) v) := DFunLike.congr_fun hExchange v
  exact ⟨hIn, by rw [hAt, hOut, map_zero]⟩

end QG.Scalar.Measurements.Stations
