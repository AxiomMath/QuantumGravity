import QG.Scalar.Measurements.Stations.Writing.StationFlagSplit

/-! The physical station flags, with indicator and level reads on all columns. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Canonical QG.Witness QG.Spectral QG.Recognition

set_option autoImplicit false

variable {ι Key Group Slot : Type} [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot]

theorem stationEquipmentFlag_readBasis (key : Group → Key) (i : Group)
    (p : StationBatteryTag ι Key Group Slot) :
    (stationBatteryFlagSplit key i).left.pull stationFlagOn (stationEquipmentBasis ι Key Group Slot p) =
      if p.1.2 (key i) then stationEquipmentBasis ι Key Group Slot p else 0 := by
  let J := stationBatteryFlagSplit (ι := ι) (Slot := Slot) key i
  have hp := stationBatteryFlagSplit_pair key i p
  rw [← hp, J.first, stationFlagOn_ket]
  split
  · rfl
  · exact (pairWith J (stationCountBasis _ (stationFlagParts key i p).2)).map_zero

theorem stationEquipmentFlag_readColumn (key : Group → Key) (i : Group)
    (p : StationNumberTag ι Key) (u : (Register (Group → Slot)).E) :
    (stationBatteryFlagSplit key i).left.pull stationFlagOn
        ((stationEquipmentColumns ι Key Group Slot).V p u) =
      if p.2 (key i) then (stationEquipmentColumns ι Key Group Slot).V p u else 0 := by
  let A := (stationBatteryFlagSplit (ι := ι) (Slot := Slot) key i).left.pull stationFlagOn
  let V := (stationEquipmentColumns ι Key Group Slot).V p
  have h (s : Group → Slot) : A (V (ket s)) = if p.2 (key i) then V (ket s) else 0 := by
    have hv : V (ket s) = stationEquipmentBasis ι Key Group Slot (p, s) :=
      stationEquipmentColumns_ket p s
    rw [hv]
    exact stationEquipmentFlag_readBasis key i (p, s)
  by_cases hy : p.2 (key i) = true
  · rw [ite_eq_left hy]
    refine DFunLike.congr_fun (onTotal (basisTotal (stationRegisterBasis (Group → Slot)))
      (T := A.comp V.toContinuousLinearMap) (U := V.toContinuousLinearMap) ?_) u
    intro s
    rw [stationRegisterBasis_ket]
    exact (h s).trans (ite_eq_left hy)
  · rw [ite_eq_right hy]
    refine DFunLike.congr_fun (onTotal (basisTotal (stationRegisterBasis (Group → Slot)))
      (T := A.comp V.toContinuousLinearMap) (U := 0) ?_) u
    intro s
    rw [stationRegisterBasis_ket]
    exact (h s).trans (ite_eq_right hy)

variable {c : Constants} (x : Realized c) (D : StationBatteryData Group Slot)
  (key : Group → Key) {L : ℝ} (hL : 0 < L)

private theorem stationEquipmentFlag_readable (i : Group) (t : ℝ) :
    let P := stationBatteryApparatus (ι := ι) x D key hL
    Commute (unitaryOp (P.free t))
      (P.split.right.pull ((stationBatteryFlagSplit (ι := ι) (Slot := Slot) key i).left.pull stationFlagOn)) := by
  let P := stationBatteryApparatus (ι := ι) x D key hL
  let A : Op P.equipment :=
    (stationBatteryFlagSplit (ι := ι) (Slot := Slot) key i).left.pull stationFlagOn
  let S : Spectrum P.equipment := P.A
  have hw (p : StationBatteryTag ι Key Group Slot) :
      S.bounded (forward c.hbar t) (stationEquipmentBasis ι Key Group Slot p) =
        cis (-t * stationEquipmentLevel D key p / L) • stationEquipmentBasis ι Key Group Slot p :=
    stationEquipmentSpectrum_wait c D key L t p
  have hc : Commute (S.bounded (forward c.hbar t)) A := by
    show S.bounded (forward c.hbar t) * A = A * S.bounded (forward c.hbar t)
    apply onTotal (basisTotal (stationEquipmentBasis ι Key Group Slot))
    intro p
    change S.bounded (forward c.hbar t) (A (stationEquipmentBasis ι Key Group Slot p)) =
      A (S.bounded (forward c.hbar t) (stationEquipmentBasis ι Key Group Slot p))
    have hp := stationEquipmentFlag_readBasis key i p
    change A _ = _ at hp
    rw [hp, hw, map_smul, hp]
    split
    · exact hw p
    · simp
  show unitaryOp (P.free t) * P.split.right.pull A = P.split.right.pull A * unitaryOp (P.free t)
  apply onTotal (pairTotal P.split)
  rintro ⟨u, v⟩
  change P.free t (P.split.right.pull A (P.split.pair u v)) =
    P.split.right.pull A (P.free t (P.split.pair u v))
  rw [P.split.second, P.action, P.action, P.split.second]
  exact congrArg (P.split.pair (x.wait t u)) (DFunLike.congr_fun hc.eq v)

/-- The installed flag uses its true nominal ket and its own physical energy. -/
abbrev stationBatteryFlag (hinj : Function.Injective key) (i : Group) :
    StationFlags.Flag (stationBatteryApparatus (ι := ι) x D key hL)
      (stationBatteryColumns x D key hL) (key i) L where
  charge := StationFlagRegister Slot
  remaining := StationCountRegister (StationOtherTag ι Slot (key i) i)
  split := stationBatteryFlagSplit key i
  spectrum := stationChargeSpectrum c D L i
  others := stationOtherSpectrum c D key hinj L i
  free := stationBatteryFlagSplit_free c D key hinj L i
  on := stationFlagOn
  reads := fun n y u => stationEquipmentFlag_readColumn key i (n, y) u
  readable := stationEquipmentFlag_readable x D key hL i
  incomingEnergy := D.level i true (D.nominal i)
  incoming := stationBasisLevel c (stationFlagBasis Slot) L (fun p => D.level i p.1 p.2)
    (true, D.nominal i) (D.nonnegative i true _)
  incomingRead := by
    change stationFlagOn (stationFlagBasis Slot (true, D.nominal i)) = stationFlagBasis Slot (true, D.nominal i)
    rw [stationRegisterBasis_ket, stationFlagOn_ket]
    exact ite_eq_left rfl

/-- Every false slot is an actual exit of the same flag. -/
abbrev stationBatteryExit (hinj : Function.Injective key) (i : Group) (s : Slot) :
    StationFlags.Exit (stationBatteryFlag (ι := ι) x D key hL hinj i) where
  energy := D.level i false s
  level := stationBasisLevel c (stationFlagBasis Slot) L (fun p => D.level i p.1 p.2)
    (false, s) (D.nonnegative i false s)
  read := by
    change stationFlagOn (stationFlagBasis Slot (false, s)) = 0
    rw [stationRegisterBasis_ket, stationFlagOn_ket]
    rfl

theorem stationEquipmentFlag_pointer (key : Group → Key) (i : Group) (a : Bool × Slot)
    (p : StationBatteryTag ι Key Group Slot) :
    (stationBatteryFlagSplit key i).left.pull (StationFlags.pointer (ket a))
        (stationEquipmentBasis ι Key Group Slot p) =
      if a = (p.1.2 (key i), p.2 i) then stationEquipmentBasis ι Key Group Slot p else 0 := by
  let J := stationBatteryFlagSplit (ι := ι) (Slot := Slot) key i
  have hp := stationBatteryFlagSplit_pair key i p
  rw [← hp, J.first, stationPointer_ket]
  split
  · rfl
  · exact (pairWith J (stationCountBasis _ (stationFlagParts key i p).2)).map_zero

end QG.Scalar.Measurements.Stations
