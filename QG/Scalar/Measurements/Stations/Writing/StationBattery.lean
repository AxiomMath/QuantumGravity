import QG.Scalar.Measurements.Stations.Writing.StationBatteryCoordinates
import QG.Scalar.Integration.Operations.Admission

/-! The common station equipment, with one physical slot at every active flag. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Canonical QG.Witness QG.Spectral QG.Recognition
open QG.Scalar.Integration (splitUnitary splitUnitary_pair)

set_option autoImplicit false

variable {ι Key Group Slot : Type} [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot]

/-- A single table of physical levels for all programmes on the same equipment. -/
structure StationBatteryData (Group Slot : Type) where
  nominal : Group → Slot
  level : Group → Bool → Slot → ℝ
  nonnegative : ∀ i y s, 0 ≤ level i y s

abbrev StationNumberTag (ι Key : Type) := (ι → ℕ) × (Key → Bool)
abbrev StationBatteryTag (ι Key Group Slot : Type) := StationNumberTag ι Key × (Group → Slot)

abbrev StationEquipment (ι Key Group Slot : Type)
    [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot] :=
  StationCountRegister (StationBatteryTag ι Key Group Slot)

abbrev stationEquipmentBasis (ι Key Group Slot : Type)
    [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot] :
    HilbertBasis (StationBatteryTag ι Key Group Slot) ℂ (StationEquipment ι Key Group Slot).E :=
  stationCountBasis (StationBatteryTag ι Key Group Slot)

def stationEquipmentSplit (ι Key Group Slot : Type)
    [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot] :
    Split (StationCountRegister (StationNumberTag ι Key)) (Register (Group → Slot))
      (StationEquipment ι Key Group Slot) :=
  stationBasisSplit (stationCountBasis (StationNumberTag ι Key)) (stationRegisterBasis (Group → Slot))
    (stationEquipmentBasis ι Key Group Slot) (Equiv.refl _)

/-- The column multiplicity keeps the full slot pattern. -/
abbrev stationEquipmentColumns (ι Key Group Slot : Type)
    [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot] :
    Columns (StationEquipment ι Key Group Slot) (StationNumberTag ι Key) :=
  stationSplitColumns (stationEquipmentSplit ι Key Group Slot)
    (stationCountBasis (StationNumberTag ι Key))

theorem stationEquipmentColumns_ket (q : StationNumberTag ι Key) (s : Group → Slot) :
    (stationEquipmentColumns ι Key Group Slot).V q (ket s) =
      stationEquipmentBasis ι Key Group Slot (q, s) := by
  change (stationEquipmentSplit ι Key Group Slot).pair (stationCountBasis _ q) (ket s) = _
  rw [← stationRegisterBasis_ket s]
  exact stationBasisSplit_pair _ _ _ (Equiv.refl _) q s

def stationEquipmentLevel (D : StationBatteryData Group Slot) (key : Group → Key)
    (p : StationBatteryTag ι Key Group Slot) : ℝ :=
  ∑ i, D.level i (p.1.2 (key i)) (p.2 i)

abbrev stationEquipmentSpectrum (c : Constants) (D : StationBatteryData Group Slot)
    (key : Group → Key) (L : ℝ) : Spectrum (StationEquipment ι Key Group Slot) :=
  stationBasisSpectrum c (stationEquipmentBasis ι Key Group Slot) L (stationEquipmentLevel D key)

theorem stationEquipmentSpectrum_wait (c : Constants) (D : StationBatteryData Group Slot)
    (key : Group → Key) (L t : ℝ) (p : StationBatteryTag ι Key Group Slot) :
    (stationEquipmentSpectrum c D key L).bounded (forward c.hbar t)
      (stationEquipmentBasis ι Key Group Slot p) =
        cis (-t * stationEquipmentLevel D key p / L) • stationEquipmentBasis ι Key Group Slot p :=
  (stationBasisLevel c (stationEquipmentBasis ι Key Group Slot) L (stationEquipmentLevel D key) p
    (Finset.sum_nonneg (fun i _ => D.nonnegative i _ _))).phase t

variable {c : Constants} (x : Realized c)

private theorem stationLabExists : ∃ H, Nonempty (Split x.H (StationEquipment ι Key Group Slot) H) :=
  hasSplit x.H (StationEquipment ι Key Group Slot)

/-- The actual installed laboratory on the common battery equipment. -/
abbrev stationBatteryApparatus (D : StationBatteryData Group Slot) (key : Group → Key)
    {L : ℝ} (hL : 0 < L) : Apparatus x :=
  let s := stationLabExists (ι := ι) (Key := Key) (Group := Group) (Slot := Slot) x
  let J := Classical.choice s.choose_spec
  let S := stationEquipmentSpectrum (ι := ι) c D key L
  { equipment := StationEquipment ι Key Group Slot
    H := s.choose
    split := J
    A := S
    nonnegative := stationBasisSpectrum_nonnegative c (stationEquipmentBasis ι Key Group Slot) hL
      (stationEquipmentLevel D key) (fun _p => Finset.sum_nonneg fun i _ => D.nonnegative i _ _)
    free := fun t => splitUnitary J (x.wait t) (QG.Oscillator.waitUnitary c.hbar S t)
    action := fun t v a => splitUnitary_pair J (x.wait t) (QG.Oscillator.waitUnitary c.hbar S t) v a }

abbrev stationBatteryColumns (D : StationBatteryData Group Slot) (key : Group → Key)
    {L : ℝ} (hL : 0 < L) :
    Columns (stationBatteryApparatus (ι := ι) x D key hL).equipment (StationNumberTag ι Key) :=
  stationEquipmentColumns ι Key Group Slot

end QG.Scalar.Measurements.Stations
