import QG.Scalar.Measurements.Stations.Writing.StationFlagAction

/-! Lift exact column actions to full physical level tests. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Canonical QG.Witness QG.Spectral QG.Recognition
open private pair_total_of_total from QG.Scalar.Laboratory.Paths.PathCoordinateJoin
open private stationColumns_total from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {ι Key Group Slot : Type} [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot]
variable {c : Constants} (x : Realized c) (D : StationBatteryData Group Slot)
  (key : Group → Key) {L : ℝ} (hL : 0 < L)

local notation "Lab" => stationBatteryApparatus (ι := ι) x D key hL
local notation "Stock" => stationBatteryColumns (ι := ι) x D key hL
local notation "Tags" => StationBatteryTag ι Key Group Slot
local notation "Basis" => stationEquipmentBasis ι Key Group Slot

def stationLevelIndicator (i : Group) (q : Bool × Slot) : Op (Lab).H :=
  (Lab).split.right.pull
    ((stationBatteryFlagSplit key i).left.pull (StationFlags.pointer (ket q)))

theorem stationLevelIndicator_basis (i : Group) (q : Bool × Slot) (v : x.H.E) (p : Tags) :
    stationLevelIndicator x D key hL i q ((Lab).split.pair v (Basis p)) =
      if q = (p.1.2 (key i), p.2 i) then (Lab).split.pair v (Basis p) else 0 := by
  rw [stationLevelIndicator, (Lab).split.second, stationEquipmentFlag_pointer]
  split
  · rfl
  · exact (pairWith (Records.swapLegs (Lab).split) v).map_zero

private theorem stationJoint_total {H K : Hilbert} (J : Split H (StationEquipment ι Key Group Slot) K) :
    Total (fun p : H.E × Tags => J.pair p.1 (Basis p.2)) := by
  have hId : Total (id : H.E → H.E) := by
    apply (totalSpan _).mpr
    rw [Set.range_id, Submodule.span_univ, Submodule.top_coe]
    exact dense_univ
  exact pair_total_of_total J (u := id) (v := Basis) hId (basisTotal Basis)

variable {x D key hL} {w : Field x} {T : OscFrame w ι}

private theorem stationField_total {K : Hilbert} (J : Split x.H (StationEquipment ι Key Group Slot) K) :
    Total (fun p : ((ι → ℕ) × T.rem.E) × Tags =>
      J.pair (T.V p.1.1 p.1.2) (Basis p.2)) :=
  pair_total_of_total J (u := fun p : (ι → ℕ) × T.rem.E => T.V p.1 p.2) (v := Basis)
    (stationColumns_total T.toColumns) (basisTotal Basis)

/-- An exact label test on total columns gives the operator identity on
the entire apparatus. Killed columns are allowed by choosing zero field. -/
theorem stationLevelIndicator_intertwine {op : Op (Lab).H} (j : Group)
    (source target : Bool × Slot) (tag : (ι → ℕ) → Tags → Tags)
    (action : ∀ a (v : T.rem.E) p, ∃ u : x.H.E,
      op ((Lab).split.pair (T.V a v) (Basis p)) = (Lab).split.pair u (Basis (tag a p)))
    (label : ∀ a p, target = ((tag a p).1.2 (key j), (tag a p).2 j) ↔
      source = (p.1.2 (key j), p.2 j)) :
    stationLevelIndicator x D key hL j target * op =
      op * stationLevelIndicator x D key hL j source := by
  exact onTotal (stationField_total (T := T) (Lab).split) (by
    rintro ⟨⟨a, v⟩, p⟩
    obtain ⟨u, hu⟩ := action a v p
    simp only [mul_apply_eq_comp]
    change stationLevelIndicator x D key hL j target (op ((Lab).split.pair (T.V a v) (Basis p))) =
      op (stationLevelIndicator x D key hL j source ((Lab).split.pair (T.V a v) (Basis p)))
    rw [hu, stationLevelIndicator_basis, stationLevelIndicator_basis]
    by_cases hs : source = (p.1.2 (key j), p.2 j)
    · rw [ite_eq_left hs, ite_eq_left ((label a p).mpr hs)]
      exact hu.symm
    · rw [ite_eq_right hs, ite_eq_right (fun ht => hs ((label a p).mp ht)), map_zero])

/-- Passage from the two level-projection identities to ChangesLevel. -/
theorem stationIncomingIndicator_eq (hinj : Function.Injective key) (i : Group) :
    FlagStock.levelOp (stationBatteryFlag (ι := ι) x D key hL hinj i)
      (stationBatteryFlag (ι := ι) x D key hL hinj i).incoming.vector =
      stationLevelIndicator (ι := ι) x D key hL i (true, D.nominal i) := by
  change (Lab).split.right.pull ((stationBatteryFlagSplit key i).left.pull
    (StationFlags.pointer (stationFlagBasis Slot (true, D.nominal i)))) = _
  rw [stationRegisterBasis_ket]
  rfl

theorem stationExitIndicator_eq (hinj : Function.Injective key) (i : Group) (out : Slot) :
    FlagStock.levelOp (stationBatteryFlag (ι := ι) x D key hL hinj i)
      (stationBatteryExit (ι := ι) x D key hL hinj i out).level.vector =
      stationLevelIndicator (ι := ι) x D key hL i (false, out) := by
  change (Lab).split.right.pull ((stationBatteryFlagSplit key i).left.pull
    (StationFlags.pointer (stationFlagBasis Slot (false, out)))) = _
  rw [stationRegisterBasis_ket]
  rfl

theorem stationChangesLevel_of_intertwine (hinj : Function.Injective key)
    (i : Group) (out : Slot) (op : Op (Lab).H)
    (hgo : stationLevelIndicator x D key hL i (false, out) * op =
      op * stationLevelIndicator x D key hL i (true, D.nominal i))
    (hback : stationLevelIndicator x D key hL i (true, D.nominal i) * op =
      op * stationLevelIndicator x D key hL i (false, out)) :
    StationFlags.ChangesLevel (stationBatteryFlag x D key hL hinj i)
      (stationBatteryExit x D key hL hinj i out) op := by
  constructor
  · intro v hv
    change FlagStock.levelOp _ _ v = v at hv
    change FlagStock.levelOp _ _ (op v) = op v
    rw [stationIncomingIndicator_eq] at hv
    rw [stationExitIndicator_eq]
    rw [← mul_apply_eq_comp, hgo, mul_apply_eq_comp, hv]
  · intro v hv
    change FlagStock.levelOp _ _ v = v at hv
    change FlagStock.levelOp _ _ (op v) = op v
    rw [stationExitIndicator_eq] at hv
    rw [stationIncomingIndicator_eq]
    rw [← mul_apply_eq_comp, hback, mul_apply_eq_comp, hv]

theorem stationBatteryTune_incoming (hinj : Function.Injective key) (i : Group) (out : Slot)
    (v : (Lab).H.E) (hv : StationFlags.holds (stationBatteryFlag x D key hL hinj i)
      (stationBatteryFlag x D key hL hinj i).incoming.vector v) :
    stationBatteryTune x D key hL i out v = v := by
  let A := stationLevelIndicator (ι := ι) x D key hL i (true, D.nominal i)
  let U := stationBatteryTune (ι := ι) x D key hL i out
  have h : (unitaryOp U) * A = A := by
    apply onTotal (stationJoint_total (Lab).split)
    rintro ⟨u, p⟩
    change U (A ((Lab).split.pair u (Basis p))) = A ((Lab).split.pair u (Basis p))
    rw [stationLevelIndicator_basis]
    split
    · rename_i hp
      have hbit : p.1.2 (key i) = true := (congrArg Prod.fst hp).symm
      rw [stationBatteryTune_basis]
      simp only [stationTuneTag, hbit, ite_true, Prod.mk.eta]
    · exact map_zero _
  change FlagStock.levelOp _ _ v = v at hv
  rw [stationIncomingIndicator_eq] at hv
  change A v = v at hv
  have hv' := DFunLike.congr_fun h v
  change U (A v) = A v at hv'
  simpa only [hv] using hv'

theorem stationBatteryTune_earlier (i : Group) (out : Slot) (k : Key)
    (B : Op (Lab).equipment)
    (hB : ∀ a y v, B ((Stock).V (a,y) v) = if y k then (Stock).V (a,y) v else 0) :
    Commute (unitaryOp (stationBatteryTune x D key hL i out)) ((Lab).split.right.pull B) := by
  let U := stationBatteryTune (ι := ι) x D key hL i out
  have hb (p : Tags) : B (Basis p) = if p.1.2 k then Basis p else 0 := by
    have h := hB p.1.1 p.1.2 (ket p.2)
    rwa [stationEquipmentColumns_ket p.1 p.2] at h
  show unitaryOp U * (Lab).split.right.pull B = (Lab).split.right.pull B * unitaryOp U
  apply onTotal (stationJoint_total (Lab).split)
  rintro ⟨v, p⟩
  change U ((Lab).split.right.pull B ((Lab).split.pair v (Basis p))) =
    (Lab).split.right.pull B (U ((Lab).split.pair v (Basis p)))
  rw [(Lab).split.second, hb, stationBatteryTune_basis, (Lab).split.second, hb]
  by_cases hbit : p.1.2 k = true
  · rw [ite_eq_left hbit, ite_eq_left (show (stationTuneTag key i (D.nominal i) out p).1.2 k =
      true from hbit), stationBatteryTune_basis]
  · rw [ite_eq_right hbit, ite_eq_right (show ¬ (stationTuneTag key i (D.nominal i) out p).1.2 k =
      true from hbit)]
    have hz : (Lab).split.pair v 0 = 0 := (pairWith (Records.swapLegs (Lab).split) v).map_zero
    rw [hz, map_zero]

end QG.Scalar.Measurements.Stations
