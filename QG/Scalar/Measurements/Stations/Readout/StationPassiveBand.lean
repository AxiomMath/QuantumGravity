import QG.Scalar.Measurements.Stations.Writing.StationCountCommutant
import QG.Scalar.Measurements.Stations.Readout.StationPassiveWeakCount

/-! The local number matrix units remain in the band algebra after passive undo. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical.StationRows QG.Recognition QG.Witness
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Integration (splitUnitary_pair)
open private pair_left_total from QG.Scalar.BlackHoles.Records.Memory.Triangle
open private stationColumns_total from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns
open private stationPortAxes_ladder stationPortAxes_ladder_pair
  from QG.Scalar.Measurements.Stations.Pulses.StationPortAxes
open private passiveWeakAxis passiveWeakAxis_pair passiveWeakAxis_inverse
  from QG.Scalar.Measurements.Stations.Readout.StationPassiveWeakCount
open private stationPull_commute stationPull_symm
  from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false
set_option maxHeartbeats 2400000

private theorem passiveBand_weakColumn {N : ℕ} {k : Scale N} {A : Layout k}
    {H K Y : Hilbert} (T : Columns H (RegisterIndex A)) (J : Split H K Y)
    (j : A.Ports) (s : Bool) (p : A.Ports → ℕ) (y : A.Keys → Bool)
    (a : T.rem.E) (b : K.E) :
    StationWeakCount T J j s (J.pair (T.V (p,y) a) b)
      (J.pair (passiveWeakAxis T j s p y a) b) := by
  intro q z u v
  rw [passiveWeakAxis_pair T J j s p y a b]
  have hEntry := congrArg (fun t : ℂ => t * ⟪v,b⟫_ℂ)
    (stationPortAxes_ladder_pair T j s q p z y u a)
  simpa only [stationPortAxes_ladder, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, J.inner, add_mul, mul_assoc] using hEntry

theorem stationPassiveSupport {N : ℕ} {k : Scale N} {A : Layout k} {Q : Mask}
    {H : Hilbert} (T : Columns H (RegisterIndex A))
    (U : Unitary H H) (hu : PassiveUndo A T Q U) (i : A.Ports)
    (C : Op H) (hc : ∀ j : A.Ports, A.unmixCoeff Q i j ≠ 0 → ∀ n m, Commute C (stationNumberMove T j n m)) :
    ∀ n m, Commute C (pullOp U (stationNumberMove T i n m)) := by
  obtain ⟨Y,⟨J⟩⟩ := hasSplit H (Register Unit)
  let V := stationPrefixIdleLift J U
  let D := J.left.pull C
  let B := pullOp V.symm D
  let column (q : A.Ports → ℕ) (y : A.Keys → Bool) (a : T.rem.E) (b : (Register Unit).E) :=
    J.pair (T.V (q,y) a) b
  let move (n m : ℕ) := J.left.pull (stationNumberMove T i n m)
  have hV (x : H.E) (b : (Register Unit).E) : V (J.pair x b) = J.pair (U x) b := by
    simp only [V, stationPrefixIdleLift, splitUnitary_pair, LinearIsometryEquiv.coe_refl, id_eq]
  have hVInv (x : H.E) (b : (Register Unit).E) : V.symm (J.pair x b) = J.pair (U.symm x) b := by
    apply V.injective
    rw [V.apply_symm_apply, hV, U.apply_symm_apply]
  have hB (x : Y.E) : B x = V (D (V.symm x)) := rfl
  have hBand (n m : ℕ) : Commute B (move n m) := by
    apply onTotal (pair_left_total (stationColumns_total T) J)
    rintro ⟨⟨⟨q,y⟩,a⟩,b⟩
    let f (t : ℕ) := column (changeNumber q i t) y a b
    have hWeak (t : ℕ) (s : Bool) :
        StationWeakCount T J i s (B (f t))
          (stationMomentStep s t true • B (f (t+1)) +
            stationMomentStep s t false • B (f (t-1))) := by
      obtain ⟨S,e,hS⟩ := stationPassiveInverseColumn T U hu (changeNumber q i t) y a
      let v := ∑ p ∈ S, column p y (e p) b
      let w (j : A.Ports) := ∑ p ∈ S, J.pair (passiveWeakAxis T j s p y (e p)) b
      have hInput : V.symm (f t) = v := by
        change V.symm (J.pair (T.V (changeNumber q i t,y) a) b) = v
        rw [hVInv, hS]
        change (pairWith J b) (∑ p ∈ S, T.V (p,y) (e p)) = v
        rw [map_sum]
        rfl
      have hAxis :
          V.symm (stationMomentStep s t true • f (t+1) +
            stationMomentStep s t false • f (t-1)) =
            ∑ j, (A.unmixCoeff Q i j : ℂ) • w j := by
        have hPair : J.pair (passiveWeakAxis T i s (changeNumber q i t) y a) b =
            stationMomentStep s t true • f (t+1) + stationMomentStep s t false • f (t-1) := by
          simpa only [f, column, changeNumber, Function.update_self, Function.update_idem] using
            passiveWeakAxis_pair T J i s (changeNumber q i t) y a b
        rw [← hPair, hVInv, passiveWeakAxis_inverse T U hu _ _ _ S e hS]
        change (pairWith J b) (∑ j, (A.unmixCoeff Q i j : ℂ) •
          ∑ p ∈ S, passiveWeakAxis T j s p y (e p)) = _
        simp only [map_sum, map_smul]
        rfl
      have hPreserve (j : A.Ports) (hj : A.unmixCoeff Q i j ≠ 0) :
          StationWeakCount T J j s (D v) (D (w j)) := by
        have hCommute (n m : ℕ) :
            Commute D (J.left.pull (stationNumberMove T j n m)) :=
          stationPrefixIdle_commute J (hc j hj n m)
        apply (stationCountCommutant T J j D).mp hCommute s v (w j)
        intro p z u d
        simp only [v, w, inner_sum]
        exact Finset.sum_congr rfl fun m _ => passiveBand_weakColumn T J j s m y (e m) b p z u d
      have hOut : stationMomentStep s t true • B (f (t+1)) +
          stationMomentStep s t false • B (f (t-1)) =
          V (∑ j, (A.unmixCoeff Q i j : ℂ) • D (w j)) := by
        calc
          _ = B (stationMomentStep s t true • f (t+1) +
              stationMomentStep s t false • f (t-1)) := by simp only [map_add, map_smul]
          _ = _ := by
            rw [hB, hAxis]
            simp only [map_sum, map_smul]
      rw [hB, hInput, hOut]
      exact stationPassiveWeakCount T J U hu i s (D v) (fun j => D (w j)) hPreserve
    have hCount := stationCountMove T J i (fun t => B (f t)) (h := hWeak)
    have hBase : f (q i) = column q y a b := by
      simp only [f, changeNumber, Function.update_eq_self]
    have hMove : move n m (column q y a b) = if q i = n then f m else 0 := by
      dsimp only [move, column, f]
      rw [J.first, stationNumberMove_apply]
      split_ifs
      · rfl
      · exact (pairWith J b).map_zero
    change B (move n m (column q y a b)) = move n m (B (column q y a b))
    rw [hMove, ← hBase, hCount n m (q i)]
    by_cases hq : q i = n <;> simp [hq]
  have hBPair (x : H.E) (b : (Register Unit).E) :
      B (J.pair x b) = J.pair (pullOp U.symm C x) b := by
    rw [hB, hVInv]
    change V (J.left.pull C (J.pair (U.symm x) b)) = _
    rw [J.first, hV]
    rfl
  intro n m
  have hUnlift : Commute (pullOp U.symm C) (stationNumberMove T i n m) := by
    apply ContinuousLinearMap.ext
    intro x
    let b : (Register Unit).E := ket ()
    have hb : ‖b‖ = 1 := (EuclideanSpace.basisFun Unit ℂ).norm_eq_one ()
    have hbb : ⟪b,b⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hb]
    have he := DFunLike.congr_fun (hBand n m).eq (J.pair x b)
    change B (J.left.pull (stationNumberMove T i n m) (J.pair x b)) =
      J.left.pull (stationNumberMove T i n m) (B (J.pair x b)) at he
    simp only [J.first, hBPair] at he
    apply ext_inner_left ℂ
    intro r
    simpa only [mul_apply_eq_comp, J.inner, hbb, mul_one] using
      congrArg (fun v : Y.E => ⟪J.pair r b,v⟫_ℂ) he
  have hReturn := stationPull_commute U hUnlift
  rw [stationPull_symm] at hReturn
  exact hReturn

theorem stationPassiveBand {N : ℕ} {k : Scale N} {A : Layout k} {Q : Mask}
    {H : Hilbert} (T : Columns H (RegisterIndex A))
    (U : Unitary H H) (hu : PassiveUndo A T Q U) (i : A.Ports)
    (C : Op H) (hc : ∀ j : A.Ports, j.2.1 = i.2.1 → ∀ n m, Commute C (stationNumberMove T j n m)) :
    ∀ n m, Commute C (pullOp U (stationNumberMove T i n m)) := by
  have hSupport (j : A.Ports) (hj : A.unmixCoeff Q i j ≠ 0) : j.2.1 = i.2.1 := by
    by_contra h
    have hcell : i.2 ≠ j.2 := fun e => h (congrArg Prod.fst e.symm)
    have hport : i ≠ j := fun e => h (congrArg (fun p : A.Ports => p.2.1) e.symm)
    exact hj (by simp [Layout.unmixCoeff, hcell, hport])
  exact stationPassiveSupport T U hu i C (fun j hj => hc j (hSupport j hj))

end QG.Scalar.Measurements.Stations
