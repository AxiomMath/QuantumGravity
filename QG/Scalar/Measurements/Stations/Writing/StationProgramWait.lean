import QG.Scalar.Measurements.Stations.Writing.StationFlagAction
import QG.Scalar.Measurements.Stations.Writing.StationCopyBattery

/-! The exchange in the equipment interaction picture on every number and slot vector. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Shares QG.Witness QG.Recognition QG.Spectral
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open private pair_total_of_total from QG.Scalar.Laboratory.Paths.PathCoordinateJoin

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {ι Key Group Slot : Type} [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot]
  {c : Constants} {x : Realized c} {D : StationBatteryData Group Slot}
  {key : Group → Key} {L : ℝ} {hL : 0 < L}
  {w : Field x} {T : OscFrame w ι} {I : Finset ι} {i : Group} {cap : ℕ}

local notation "Lab" => stationBatteryApparatus (ι := ι) x D key hL
local notation "Tags" => StationBatteryTag ι Key Group Slot
local notation "Basis" => stationEquipmentBasis ι Key Group Slot

namespace StationBatteryExchange

variable (X : StationBatteryExchange x D key hL T I i cap)

def program (out : Slot) : Op (Lab).H :=
  pullOp (stationBatteryTune x D key hL i out).symm X.cut

theorem program_nominal : X.program (D.nominal i) = X.cut := by
  suffices ht : ∀ v, stationBatteryTune (ι := ι) x D key hL i (D.nominal i) v = v by
    apply ContinuousLinearMap.ext
    intro v
    let U := stationBatteryTune (ι := ι) x D key hL i (D.nominal i)
    change U (X.cut (U.symm v)) = X.cut v
    rw [show U.symm v = v from U.symm_apply_eq.mpr (ht v).symm]
    exact ht _
  suffices h : unitaryOp (stationBatteryTune (ι := ι) x D key hL i (D.nominal i)) = 1 from
    fun v => DFunLike.congr_fun h v
  have hTotal := pair_total_of_total (Lab).split (show Total (fun v : x.H.E => v)
    from by rw [totalSpan]; simp) (basisTotal (Basis))
  apply onTotal hTotal
  rintro ⟨v,p⟩
  have hs : stationSlotSwap i (D.nominal i) (D.nominal i) p.2 = p.2 := by
    funext j
    simp [stationSlotSwap_apply]
  change stationBatteryTune (ι := ι) x D key hL i (D.nominal i)
    ((Lab).split.pair v (Basis p)) = (Lab).split.pair v (Basis p)
  rw [stationBatteryTune_basis]
  simp only [stationTuneTag,hs,ite_self]

private theorem equipmentWait (s u : ℝ) (v : x.H.E) (p : Tags) :
    stationCopyBattery (Lab) L u s ((Lab).split.pair v (Basis p)) =
      cis (-(s-u)*stationEquipmentLevel D key p) • (Lab).split.pair v (Basis p) := by
  rw [show stationCopyBattery (Lab) L u s ((Lab).split.pair v (Basis p)) = _ from
    QG.Scalar.Integration.splitUnitary_pair (Records.swapLegs (Lab).split)
      (Oscillator.waitUnitary c.hbar (Lab).A (L*(s-u))) (LinearIsometryEquiv.refl ℂ _) (Basis p) v]
  have h := stationEquipmentSpectrum_wait c D key L (L*(s-u)) p
  rw [show -(L*(s-u))*stationEquipmentLevel D key p / L =
    -(s-u)*stationEquipmentLevel D key p from by field_simp] at h
  change (pairWith (Records.swapLegs (Lab).split) v)
    ((stationEquipmentSpectrum c D key L).bounded (forward c.hbar (L*(s-u))) (Basis p)) = _
  rw [h,map_smul]
  rfl

/-- Both cut tests are made on the incoming occupations. The waiting
phase uses the actual difference of equipment energies. -/
theorem programWait_basis (out : Slot) (s u : ℝ) (a : ι → ℕ) (v : T.rem.E) (p : Tags) :
    let q := stationProgramTag I key i (D.nominal i) out a p
    let phase := cis ((s-u)*(stationEquipmentLevel D key q - stationEquipmentLevel D key p))
    pullOp (stationCopyBattery (Lab) L u s) (X.program out)
      ((Lab).split.pair (T.V a v) (Basis p)) =
      if (∑ j ∈ I, a j) ≤ cap ∧ (∑ j ∈ I, p.1.1 j) ≤ cap then
        phase • (Lab).split.pair (T.V (maskReplace a p.1.1 I) v) (Basis q) else 0 := by
  intro q phase
  let W := stationCopyBattery (Lab) L u s
  change W.symm (X.program out (W _)) = _
  apply W.symm_apply_eq.mpr
  dsimp only [W,program]
  rw [equipmentWait,map_smul,stationBatteryRetunedCut_basis]
  split
  · rw [stationBatteryRetunedSharp_basis,map_smul,equipmentWait,smul_smul]
    have hp : phase * cis (-(s-u)*stationEquipmentLevel D key q) =
        cis (-(s-u)*stationEquipmentLevel D key p) := by
      simp only [phase,cis,← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hp]
  · rw [smul_zero,map_zero]

end StationBatteryExchange
end QG.Scalar.Measurements.Stations
