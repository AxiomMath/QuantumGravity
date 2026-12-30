import QG.Scalar.Measurements.Stations.Writing.StationProgramApart
import QG.Scalar.Measurements.Stations.Writing.StationProgramWait
import QG.Scalar.Measurements.Stations.Writing.StationEquipmentApart

/-! Disjoint slot exchanges have commuting equipment entries even at different times. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Shares QG.Witness QG.Recognition QG.Spectral
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open private stationColumns_total from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 3072

variable {ι Key Group Slot : Type} [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot]
  {c : Constants} {x : Realized c} {D : StationBatteryData Group Slot}
  {key : Group → Key} {L : ℝ} {hL : 0 < L}
  {w : Field x} {T : OscFrame w ι} {I : Finset ι} {i : Group} {cap : ℕ}

local notation "Lab" => stationBatteryApparatus (ι := ι) x D key hL
local notation "Tags" => StationBatteryTag ι Key Group Slot
local notation "Basis" => stationEquipmentBasis ι Key Group Slot

namespace StationBatteryExchange

variable (X : StationBatteryExchange x D key hL T I i cap)

/-- One field entry of the exchange, evaluated before the return.
Both the phase and the outgoing field label refer to the same slot change. -/
private def entryCoefficient (T : OscFrame w ι) (D : StationBatteryData Group Slot)
    (key : Group → Key) (I : Finset ι) (i : Group) (cap : ℕ)
    (out : Slot) (s u : ℝ) (z : x.H.E) (a : ι → ℕ) (v : T.rem.E) (p : Tags) : ℂ :=
  let q := stationProgramTag I key i (D.nominal i) out a p
  if (∑ j ∈ I, a j) ≤ cap ∧ (∑ j ∈ I, p.1.1 j) ≤ cap then
    cis ((s-u)*(stationEquipmentLevel D key q - stationEquipmentLevel D key p)) *
      ⟪z, T.V (maskReplace a p.1.1 I) v⟫_ℂ
  else 0

private theorem entry_basis (out : Slot) (s u : ℝ) (z : x.H.E)
    (a : ι → ℕ) (v : T.rem.E) (p : Tags) :
    stationEquipmentEntry (Lab).split (pullOp (stationCopyBattery (Lab) L u s) (X.program out))
      z (T.V a v) (Basis p) = entryCoefficient T D key I i cap out s u z a v p •
        Basis (stationProgramTag I key i (D.nominal i) out a p) := by
  let R := Records.swapLegs (Lab).split
  change (pairWith R z).adjoint (pullOp (stationCopyBattery (Lab) L u s) (X.program out)
    ((Lab).split.pair (T.V a v) (Basis p))) = _
  rw [X.programWait_basis]
  dsimp only [entryCoefficient]
  split
  · rw [map_smul, mul_smul]
    refine congrArg (fun y => _ • y) ?_
    exact Records.pairWith_adjoint R _ _ _
  · rw [map_zero,zero_smul]

variable {J : Finset ι} {j : Group} {T' : OscFrame w ι} {cap' : ℕ}

omit [Fintype ι] [Fintype Key] [Fintype Slot] in
private theorem entry_unchanged (hk : Function.Injective key)
    (hij : i ≠ j) (hIJ : Disjoint I J) (out out' : Slot)
    (s u : ℝ) (z : x.H.E) (a b : ι → ℕ) (v : T.rem.E) (p : Tags) :
    entryCoefficient T D key I i cap out s u z a v
        (stationProgramTag J key j (D.nominal j) out' b p) =
      entryCoefficient T D key I i cap out s u z a v p := by
  obtain ⟨_,hMask,hNum,hGap⟩ :=
    stationProgramTag_independent (D := D) hk hij hIJ out out' a b p
  dsimp only [entryCoefficient]
  rw [hMask,hNum,hGap]

theorem apart (X' : StationBatteryExchange x D key hL T' J j cap')
    (hk : Function.Injective key) (hij : i ≠ j) (hIJ : Disjoint I J)
    (out out' : Slot) (s u r u' : ℝ) :
    StationEquipmentApart (Lab).split
      (pullOp (stationCopyBattery (Lab) L u s) (X.program out))
      (pullOp (stationCopyBattery (Lab) L u' r) (X'.program out')) := by
  apply stationEquipmentApart _ x.o (Cutoffs.vacuumNorm x.D)
    (stationColumns_total T.toColumns) (stationColumns_total T'.toColumns)
  rintro ⟨a₀,v₀⟩ ⟨a,v⟩ ⟨b₀,w₀⟩ ⟨b,w₁⟩
  apply onTotal (basisTotal (Basis))
  intro p
  simp only [mul_apply_eq_comp]
  have left := X.entry_basis out s u (T.V a₀ v₀) a v
  have right := X'.entry_basis out' r u' (T'.V b₀ w₀) b w₁
  rw [left p,right p,map_smul,map_smul,left,right]
  rw [entry_unchanged hk hij hIJ,entry_unchanged hk hij.symm hIJ.symm,
    (stationProgramTag_independent (D := D) hk hij hIJ out out' a b p).1,smul_comm]

end StationBatteryExchange
end QG.Scalar.Measurements.Stations
