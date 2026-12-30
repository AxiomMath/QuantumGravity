import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadColumns
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadBandCut

/-! One letter of selected occupation pays for an unwindowed row on
a larger band. The two energy cuts return the row to the tested count. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson Fields Scattering Recognition QG.Spectral
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows Bump)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open private hit_lower_requirement from QG.Scalar.Laboratory.Newton.Probes.NewtonHitColumns
open private mass_mul_frequency from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredPrefix

variable {ι : Type} {U V H : Set Space3} {n m k : ℕ} {X : ι → Op completedHilbert}
    {hV : MeasurableSet V} {hH : MeasurableSet H} {c : Constants}

abbrev broadEnergyCut (c : Constants) (D : ℝ) : Op completedHilbert :=
  (base c).F.energy.P (Iic D)

theorem BroadColumns.energy (hX : BroadColumns U hV n k X) (hU : U ⊆ V)
    (c : Constants) (d : ι → ℝ) : BroadColumns U hV n k
    (fun i => broadEnergyCut c (d i) * X i) := by
  simp_rw [broadEnergyCut,newton_hit_energy_lower_ray]
  obtain ⟨h,hh,add,levels⟩ := newton_hit_signed_energy_profile c one_ne_zero
  exact hX.ray hU _ h hh add (.inr fun t => (levels t).mono fun _ ht _ => ht) d

/-- A bounded energy projection fits a finite occupation cut on each
band separated from the origin. The count here may depend on the band. -/
theorem broad_band_energy (c : Constants) (hV : MeasurableSet V)
    {a : ℝ} (ha : 0 < a) (hFloor : ∀ p ∈ V, a ≤ frequency c p) (D : ℝ) :
    ∃ m, broadBandQ hV m * broadEnergyCut c D = broadEnergyCut c D := by
  let e := c.mass * a
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have he : 0 < e := mul_pos hm ha
  have hMin (p : Space3) (hp : p ∈ V) : e ≤ c.hbar * ‖p‖ := by
    rw [← mass_mul_frequency]
    exact mul_le_mul_of_nonneg_left (hFloor p hp) hm.le
  obtain ⟨m,hD⟩ := exists_nat_ge (D / e)
  have hCap : D ≤ e * m := (div_le_iff₀' he).mp hD
  refine ⟨m,ContinuousLinearMap.ext fun v => ?_⟩
  let P : Op completedHilbert := broadEnergyCut c D
  have hv : boundedEnergy (base c) D (P v) := by
    let E : Spectrum completedHilbert := (base c).F.energy
    change (E.P (Iic D) * E.P (Iic D)) v = E.P (Iic D) v
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic,inter_self]
  let N := relativeEntry_countBandNumber V hV
  apply completedSectors.ext
  intro l
  filter_upwards [N.spectral_event completedSectors (Iic (m:ℝ)) measurableSet_Iic l (P v),
    (boundedEnergy_iff (x := base c) D (P v)).mp hv l] with p hCut hEnergy
  refine hCut.trans ?_
  by_cases h : N.value l p ∈ Iic (m:ℝ)
  · exact ite_eq_left h
  · rw [ite_eq_right h]
    exact (hEnergy (lt_of_not_ge fun h' => h ((mul_le_mul_iff_right₀ he).mp
      ((relativeEntry_countBand_energy c.quantum.le hV hMin p).trans (h'.trans hCap))))).symm

private theorem broad_row_square_high (hU : U ⊆ H) (A : Op completedHilbert)
    (hA : ∃ K, A = bandLift c hH K) {R : Op completedHilbert}
    (hR : NewtonHitSelected U (k+1) R)
    (high : NewtonHitUniform U k (fun _ : ι =>
      newtonHitQ m * (A * R - R * A) * newtonHitQ m)) :
    NewtonHitUniform U k (fun _ : ι =>
      (broadBandQ hH m * A * broadBandQ hH m) * (R * broadBandQ hH m)) := by
  let Q := newtonHitQ m
  let B := broadBandQ hH m
  have hRight : Q * R = R * Q := (hR.count m).symm.eq
  have hTotal : NewtonHitUniform U k (fun _ : ι => Q * (A * R) * Q) := by
    have he : Q * (A * R) * Q =
        (R * Q) * (A * Q) + Q * (A * R - R * A) * Q := by
      rw [mul_sub,sub_mul,← mul_assoc Q R A,hRight,mul_assoc (R * Q) A Q]
      abel
    rw [he]
    exact ((hit_lower_requirement hR m).mul_const (A * Q)).add high
  have hLift := broad_mul_lift hA (broad_selected_lift c hH (hR.mono hU))
  have hBR : B * (R * B) = R * B := by
    rw [← mul_assoc, show B * R = R * B from ((hR.mono hU).band_count hH m).symm.eq, mul_assoc,
      (broad_band_project hH m).isIdempotentElem.eq]
  have he : (B * A * B) * (R * B) = B * (A * R) * B := by
    rw [mul_assoc (B*A),hBR]
    simp only [mul_assoc]
  intro ε hε
  filter_upwards [hTotal ε hε] with F hF i
  rw [he]
  exact (broad_band_selected_norm hH hLift ((F.selected k).mono hU) m).trans (hF i)

/-- To price an energy-compressed shell it suffices to know its lift
on a finite auxiliary count and its selected commutator at that count.
The exterior occupation can be arbitrary. -/
theorem BroadColumns.sandwich (hX : BroadColumns U hV n (k+1) X)
    (hU : U ⊆ V) (hUH : U ⊆ H) (D : ℝ) (A S : Op completedHilbert)
    (hA : ∃ K, A = bandLift c hH K)
    (hP : broadBandQ hV n * broadEnergyCut c D = broadEnergyCut c D)
    (hAux : broadBandQ hH m * broadEnergyCut c D = broadEnergyCut c D)
    (hS : let P : Op completedHilbert := broadEnergyCut c D
      S = P * A * P)
    (hComm : ∀ R, NewtonHitSelected U (k+1) R →
      NewtonHitUniform U k (fun _ : ι => newtonHitQ m * (A * R - R * A) * newtonHitQ m)) :
    BroadColumns U hV n k (fun i => S * X i) := by
  let P : Op completedHilbert := broadEnergyCut c D
  let B := broadBandQ hH m
  have hB := broad_band_project hH m
  have hBP : B * P = P := hAux
  have hPB : P * B = P := by
    have adjP : IsSelfAdjoint P := (base c).F.energy.symm _ measurableSet_Iic
    simpa only [star_mul,adjP.star_eq,hB.isSelfAdjoint.star_eq,B] using congrArg star hBP
  have hIn := hX.energy hU c (fun _ => D)
  have hIn' : BroadColumns U hH m (k+1) (fun i => P * X i) :=
    ⟨hIn.bounded,fun i => by rw [← mul_assoc,hBP],hIn.uniform⟩
  have hRow : BroadColumns U hH m k (fun i => (B*A*B) * (P * X i)) :=
    hIn'.fixed (B*A*B)
      (by simp only [← mul_assoc,show B * B = B from hB.isIdempotentElem.eq,B])
      (fun R hR => broad_row_square_high hUH A hA hR (hComm R hR))
  have hOut := hRow.energy hUH c (fun _ => D)
  have he : ∀ i, S * X i = P * ((B*A*B) * (P * X i)) := by
    intro i
    change S = P*A*P at hS
    rw [hS]
    calc
      _ = (P * B) * A * (B * P) * X i := by rw [hPB,hBP]
      _ = _ := by simp only [mul_assoc]
  simp_rw [he]
  exact ⟨hOut.bounded,fun i => by rw [← mul_assoc,show broadBandQ hV n * P = P from hP],
    hOut.uniform⟩

end QG.Scalar.Dynamics.Radiation
