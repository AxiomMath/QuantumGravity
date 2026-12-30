import QG.Scalar.Measurements.Stations.Writing.StationProgramWait
import QG.Scalar.Measurements.Stations.Readout.StationSharpPrefixReturn
import QG.Scalar.Measurements.Stations.Pulses.StationPulseCut

/-! Sharp flag and multiplicity slices across all equipment occupations. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Canonical.StationFlags
open QG.Spectral (basisTotal)
open private stationColumns_total from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns
open private pair_total_of_total from QG.Scalar.Laboratory.Paths.PathCoordinateJoin
open private StationBatteryExchange.equipmentWait from QG.Scalar.Measurements.Stations.Writing.StationProgramWait

set_option autoImplicit false

variable {ι Key : Type} {H : Hilbert}

private def stationFlagSliceSpace (R : Columns H (StationNumberLabel ι Key))
    (y : Key → Bool) (z : R.rem.E) : Submodule ℂ H.E :=
  Submodule.span ℂ (Set.range fun n : ι → ℕ => R.V (n,y) z)

/-- Orthogonal projection onto the closed span of the selected columns. -/
def stationFlagSlice (R : Columns H (StationNumberLabel ι Key)) (y : Key → Bool)
    (z : R.rem.E) : Op H :=
  let S := (stationFlagSliceSpace R y z).topologicalClosure
  letI : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  S.starProjection

theorem stationFlagSlice_apply (R : Columns H (StationNumberLabel ι Key)) (y : Key → Bool)
    (z : R.rem.E) (hz : ‖z‖ = 1) (n : ι → ℕ) (w : Key → Bool) (v : R.rem.E) :
    stationFlagSlice R y z (R.V (n,w) v) =
      if w = y then ⟪z,v⟫_ℂ • R.V (n,w) z else 0 := by
  let S := stationFlagSliceSpace R y z
  let _ : CompleteSpace S.topologicalClosure := S.isClosed_topologicalClosure.completeSpace_coe
  have hUnit : ⟪z,z⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hz]
  change S.topologicalClosure.starProjection _ = _
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · split_ifs with hw
    · subst w
      exact S.le_topologicalClosure (S.smul_mem _ (Submodule.subset_span ⟨n, rfl⟩))
    · exact S.topologicalClosure.zero_mem
  rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
  intro p hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨m, rfl⟩ := hp
    rw [inner_sub_right]
    by_cases hw : w = y
    · subst w
      rw [ite_eq_left rfl, inner_smul_right]
      by_cases hm : m = n
      · subst m
        rw [(R.V (n,y)).inner_map_map, (R.V (n,y)).inner_map_map, hUnit, mul_one, sub_self]
      · have hTag : (m,y) ≠ (n,y) := fun h => hm (congrArg Prod.fst h)
        rw [R.orthogonal _ _ hTag, R.orthogonal _ _ hTag, mul_zero, sub_self]
    · have hTag : (m,y) ≠ (n,w) := fun h => hw (congrArg Prod.snd h).symm
      rw [ite_eq_right hw, inner_zero_right, R.orthogonal _ _ hTag, sub_zero]
  | zero => exact inner_zero_left _
  | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
  | smul t a _ ha => rw [inner_smul_left, ha, mul_zero]

theorem stationFlagSlice_orthogonal (R : Columns H (StationNumberLabel ι Key))
    {y w : Key → Bool} (hne : y ≠ w) (z v : R.rem.E) (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) :
    (stationFlagSlice R y z).adjoint * stationFlagSlice R w v = 0 := by
  let S := (stationFlagSliceSpace R y z).topologicalClosure
  let _ : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hSelf : (stationFlagSlice R y z).adjoint = stationFlagSlice R y z :=
    (isSelfAdjoint_starProjection S).adjoint_eq
  rw [hSelf]
  apply onTotal (stationColumns_total R)
  rintro ⟨⟨n, q⟩, u⟩
  change stationFlagSlice R y z (stationFlagSlice R w v (R.V (n,q) u)) = 0
  rw [stationFlagSlice_apply R w v hv]
  by_cases hq : q = w
  · subst q
    rw [ite_eq_left rfl, map_smul, stationFlagSlice_apply R y z hz, ite_eq_right hne.symm, smul_zero]
  · rw [ite_eq_right hq, map_zero]

variable {c : Constants} {x : Realized c} {w : Field x} {lab : Apparatus x}
  {R : Columns lab.equipment (StationNumberLabel ι Key)}
  {T : OscFrame w ι} {F : Unitary lab.H lab.H}

theorem stationFlagSlice_exchange (I : Finset ι) (k : Key) (y : Key → Bool)
    (z z' : R.rem.E) (hz : ‖z‖ = 1) (hz' : ‖z'‖ = 1)
    (hF : ∀ a b u, F (lab.split.pair (T.V a u) (R.V (b,y) z)) =
      lab.split.pair (T.V (maskReplace a b I) u)
        (R.V (maskReplace b a I, Function.update y k (!y k)) z')) :
    let A := lab.split.right.pull (stationFlagSlice R y z)
    let B := lab.split.right.pull (stationFlagSlice R (Function.update y k (!y k)) z')
    B * (unitaryOp F * A) = unitaryOp F * A := by
  intro A B
  apply onTotal (stationPairColumn_total lab.split T.toColumns R)
  rintro ⟨⟨a, ⟨b, q⟩⟩, u, v⟩
  change B (F (A (lab.split.pair (T.V a u) (R.V (b,q) v)))) =
    F (A (lab.split.pair (T.V a u) (R.V (b,q) v)))
  have hA : A (lab.split.pair (T.V a u) (R.V (b,q) v)) =
      lab.split.pair (T.V a u) (if q = y then ⟪z,v⟫_ℂ • R.V (b,q) z else 0) := by
    dsimp only [A]
    rw [lab.split.second, stationFlagSlice_apply R y z hz]
  rw [hA]
  by_cases hq : q = y
  · subst q
    rw [ite_eq_left rfl]
    have hInput : lab.split.pair (T.V a u) (⟪z,v⟫_ℂ • R.V (b,y) z) =
        ⟪z,v⟫_ℂ • lab.split.pair (T.V a u) (R.V (b,y) z) :=
      (pairWith (QG.Scalar.Records.swapLegs lab.split) (T.V a u)).map_smul _ _
    rw [hInput, map_smul, hF, map_smul]
    congr 1
    dsimp only [B]
    rw [lab.split.second, stationFlagSlice_apply _ _ _ hz', ite_eq_left rfl]
    simp [inner_self_eq_norm_sq_to_K, hz']
  · have hZero : lab.split.pair (T.V a u) 0 = 0 :=
      (pairWith (QG.Scalar.Records.swapLegs lab.split) (T.V a u)).map_zero
    rw [ite_eq_right hq, hZero, map_zero, map_zero]

theorem stationFlagSlice_wait [Fintype ι] [Fintype Key] {Group Slot : Type}
    [Fintype Group] [Fintype Slot] (x : Realized c) (D : StationBatteryData Group Slot)
    (key : Group → Key) {L : ℝ} (hL : 0 < L) (y : Key → Bool)
    (d : Group → Slot) (a t : ℝ) :
    let lab := stationBatteryApparatus (ι := ι) x D key hL
    let R := stationBatteryColumns (ι := ι) x D key hL
    let A := lab.split.right.pull (stationFlagSlice R y (ket d))
    unitaryOp (stationCopyBattery lab L a t) * A =
      cis (-(t-a)*stationEquipmentLevel (ι := ι) D key ((0,y),d)) • A := by
  intro lab R A
  let W := stationCopyBattery lab L a t
  let basis := stationEquipmentBasis ι Key Group Slot
  have hd : ‖(ket d : (Register (Group → Slot)).E)‖ = 1 := by
    rw [← stationRegisterBasis_ket d]
    exact (stationRegisterBasis (Group → Slot)).orthonormal.1 d
  have hField : Total (fun v : x.H.E => v) := by rw [totalSpan]; simp
  apply onTotal (pair_total_of_total lab.split hField (basisTotal basis))
  rintro ⟨v, ⟨⟨n, q⟩, s⟩⟩
  let phase := cis (-(t-a)*stationEquipmentLevel (ι := ι) D key ((0,y),d))
  change W (A (lab.split.pair v (basis ((n,q),s)))) =
    phase • A (lab.split.pair v (basis ((n,q),s)))
  have hA : A (lab.split.pair v (basis ((n,q),s))) =
      lab.split.pair v (if q = y then ⟪ket d, ket s⟫_ℂ • R.V (n,q) (ket d) else 0) := by
    change lab.split.right.pull (stationFlagSlice R y (ket d))
      (lab.split.pair v (stationEquipmentBasis ι Key Group Slot ((n,q),s))) = _
    rw [← stationEquipmentColumns_ket (n,q) s, lab.split.second,
      stationFlagSlice_apply R y _ hd]
    by_cases h : q = y <;> simp only [h, ite_true, ite_false]
  rw [hA]
  by_cases hq : q = y
  · subst q
    rw [ite_eq_left rfl]
    have hInput : lab.split.pair v (⟪ket d, ket s⟫_ℂ • R.V (n,y) (ket d)) =
        ⟪ket d, ket s⟫_ℂ • lab.split.pair v (R.V (n,y) (ket d)) :=
      (pairWith (QG.Scalar.Records.swapLegs lab.split) v).map_smul _ _
    rw [hInput, map_smul]
    have hWait : W (lab.split.pair v (R.V (n,y) (ket d))) =
        phase • lab.split.pair v (R.V (n,y) (ket d)) := by
      let e := lab.split.pair v ((stationEquipmentColumns ι Key Group Slot).V (n,y) (ket d))
      change W e = phase • e
      dsimp only [e]
      rw [stationEquipmentColumns_ket]
      exact StationBatteryExchange.equipmentWait (D := D) (key := key) (hL := hL) t a v ((n,y),d)
    rw [hWait, smul_comm]
  · have hZero : lab.split.pair v 0 = 0 :=
      (pairWith (QG.Scalar.Records.swapLegs lab.split) v).map_zero
    rw [ite_eq_right hq, hZero, map_zero, smul_zero]

end QG.Scalar.Measurements.Stations
