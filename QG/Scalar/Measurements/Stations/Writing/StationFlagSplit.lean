import QG.Scalar.Measurements.Stations.Writing.StationBattery

/-! Separate one actual charge factor and keep every remaining equipment label. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Canonical QG.Witness QG.Spectral QG.Recognition
open private pair_smul_both from QG.Scalar.Laboratory.Paths.PathCoordinateJoin

set_option autoImplicit false

variable {ι Key Group Slot : Type} [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot]

abbrev StationOtherTag (ι : Type) {Key Group : Type} (Slot : Type) (key : Key) (i : Group) :=
  (ι → ℕ) × ({j : Key // j ≠ key} → Bool) × ({j : Group // j ≠ i} → Slot)

private def stationFlagRearrange (key : Key) (i : Group) :
    ((ι → ℕ) × (Bool × ({j : Key // j ≠ key} → Bool))) ×
      (Slot × ({j : Group // j ≠ i} → Slot)) ≃
      (Bool × Slot) × StationOtherTag ι Slot key i where
  toFun p := ((p.1.2.1, p.2.1), p.1.1, p.1.2.2, p.2.2)
  invFun p := ((p.2.1, p.1.1, p.2.2.1), p.1.2, p.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Split one charge factor off the full number, bit, and slot tags. -/
def stationFlagParts (key : Group → Key) (i : Group) :
    StationBatteryTag ι Key Group Slot ≃ (Bool × Slot) × StationOtherTag ι Slot (key i) i :=
  (Equiv.prodCongr
    (Equiv.prodCongr (Equiv.refl _) (Equiv.funSplitAt (key i) Bool))
    (Equiv.funSplitAt i Slot)).trans (stationFlagRearrange (key i) i)

def stationBatteryFlagSplit (key : Group → Key) (i : Group) :
    Split (StationFlagRegister Slot) (StationCountRegister (StationOtherTag ι Slot (key i) i))
      (StationEquipment ι Key Group Slot) :=
  stationBasisSplit (stationFlagBasis Slot) (stationCountBasis _)
    (stationEquipmentBasis ι Key Group Slot) (stationFlagParts key i).symm

theorem stationBatteryFlagSplit_pair (key : Group → Key) (i : Group) (p : StationBatteryTag ι Key Group Slot) :
    (stationBatteryFlagSplit key i).pair (ket (p.1.2 (key i), p.2 i))
      (stationCountBasis _ ((stationFlagParts key i p).2)) =
        stationEquipmentBasis ι Key Group Slot p := by
  rw [← stationRegisterBasis_ket (p.1.2 (key i), p.2 i)]
  have h := stationBasisSplit_pair (stationFlagBasis Slot) (stationCountBasis _)
    (stationEquipmentBasis ι Key Group Slot) (stationFlagParts key i).symm
    (stationFlagParts key i p).1 (stationFlagParts key i p).2
  change _ = stationEquipmentBasis ι Key Group Slot
    ((stationFlagParts key i).symm (stationFlagParts key i p)) at h
  rw [Equiv.symm_apply_apply] at h
  exact h

/-- The rest has exactly the energies of the other active charge factors. -/
def stationOtherLevel (D : StationBatteryData Group Slot) (key : Group → Key)
    (hinj : Function.Injective key) (i : Group) (p : StationOtherTag ι Slot (key i) i) : ℝ :=
  ∑ j : {j : Group // j ≠ i}, D.level j (p.2.1 ⟨key j, fun h => j.property (hinj h)⟩) (p.2.2 j)

omit [Fintype ι] [Fintype Key] [Fintype Slot] in
theorem stationEquipmentLevel_split (D : StationBatteryData Group Slot) (key : Group → Key)
    (hinj : Function.Injective key) (i : Group) (p : StationBatteryTag ι Key Group Slot) :
    stationEquipmentLevel D key p = D.level i (p.1.2 (key i)) (p.2 i) +
      stationOtherLevel D key hinj i (stationFlagParts key i p).2 := by
  change (∑ j : Group, D.level j (p.1.2 (key j)) (p.2 j)) = _ +
    ∑ j : {j : Group // j ≠ i}, D.level j (p.1.2 (key j)) (p.2 j)
  rw [← Finset.sum_subtype (Finset.univ.erase i) (fun j => by simp)
    (fun j => D.level j (p.1.2 (key j)) (p.2 j)), add_comm]
  exact (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm

abbrev stationChargeSpectrum (c : Constants) (D : StationBatteryData Group Slot)
    (L : ℝ) (i : Group) : Spectrum (StationFlagRegister Slot) :=
  stationBasisSpectrum c (stationFlagBasis Slot) L (fun p => D.level i p.1 p.2)

abbrev stationOtherSpectrum (c : Constants) (D : StationBatteryData Group Slot) (key : Group → Key)
    (hinj : Function.Injective key) (L : ℝ) (i : Group) :
    Spectrum (StationCountRegister (StationOtherTag ι Slot (key i) i)) :=
  stationBasisSpectrum c (stationCountBasis _) L (stationOtherLevel D key hinj i)

theorem stationBatteryFlagSplit_free (c : Constants) (D : StationBatteryData Group Slot)
    (key : Group → Key) (hinj : Function.Injective key) (L : ℝ) (i : Group) (t : ℝ) :
    ∀ u v, (stationEquipmentSpectrum (ι := ι) c D key L).bounded (forward c.hbar t)
        ((stationBatteryFlagSplit key i).pair u v) =
      (stationBatteryFlagSplit (ι := ι) key i).pair
        ((stationChargeSpectrum c D L i).bounded (forward c.hbar t) u)
        ((stationOtherSpectrum c D key hinj L i).bounded (forward c.hbar t) v) := by
  apply stationBasisSplit_action _ (stationFlagBasis Slot) (stationCountBasis _)
  intro a b
  let p := (stationFlagParts key i).symm (a, b)
  have hp : stationFlagParts key i p = (a, b) :=
    (stationFlagParts key i).apply_symm_apply (a, b)
  have ha : (p.1.2 (key i), p.2 i) = a := congrArg Prod.fst hp
  have hb : (stationFlagParts key i p).2 = b := congrArg Prod.snd hp
  have hpair := stationBatteryFlagSplit_pair key i p
  rw [ha, hb, ← stationRegisterBasis_ket a] at hpair
  rw [hpair, stationEquipmentSpectrum_wait,
    (basisDiagonal (stationFlagBasis Slot) (fun q => c.hbar / L * D.level i q.1 q.2)).boundedAt
      (forwardBB c.hbar t) a,
    (basisDiagonal (stationCountBasis _) (fun q => c.hbar / L * stationOtherLevel D key hinj i q)).boundedAt
      (forwardBB c.hbar t) b, stationLevelPhase, stationLevelPhase, pair_smul_both, hpair]
  have he := stationEquipmentLevel_split D key hinj i p
  change stationEquipmentLevel D key p =
    D.level i (p.1.2 (key i), p.2 i).1 (p.1.2 (key i), p.2 i).2 +
      stationOtherLevel D key hinj i (stationFlagParts key i p).2 at he
  rw [ha, hb] at he
  rw [he, show -t * (D.level i a.1 a.2 + stationOtherLevel D key hinj i b) / L =
    -t * D.level i a.1 a.2 / L + -t * stationOtherLevel D key hinj i b / L by ring]
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

end QG.Scalar.Measurements.Stations
