import QG.Scalar.Measurements.Stations.Recovery.StationShiftExtend
import QG.Scalar.Measurements.Stations.Pulses.StationSkewCorrectAxes
import QG.Scalar.Fields.Operators.Ladders
import QG.Canonical.Stations

/-! Install corrected columns in the physical oscillator representation. -/

noncomputable section
open scoped Classical Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags QG.Canonical.StationSources
open QG.Scalar.Fields (oscillatorFrame)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

/-- The quantitative conditions for a full list or the charged sublist,
using that list's own real axis count. -/
def StationFrameCorrectionBounds (ι : Type) [Fintype ι] (M η ε : ℝ) : Prop :=
  let P := 1 + ‖canonicalSkew ι‖
  let n : ℝ := Fintype.card (AxisIndex ι)
  let d := n * stationPrefixPerturbedSkew M η
  let ρ := P * d
  8 * P^3 * d ≤ 1 ∧ ρ ≤ ε ∧ η + n * (M + η) * ρ ≤ ε

variable {c : Constants} {x : Realized c} (w : Field x)
  (a : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
  (hx : x.θ.boundary = a.boundary sectors basis)
variable {ι : Type} [Fintype ι]
include hx

theorem stationOscillatorFrame_extend (I : Finset ι) {q p : ↥I → Amp}
    (h : Shift q p) :
    ∃ F : OscFrame w ι, ∀ j : ↥I, F.q j.val = q j ∧ F.p j.val = p j := by
  obtain ⟨Q,P,hQP,hKeep⟩ := stationShift_extend I h
  obtain ⟨F,hQ,hP⟩ := oscillatorFrame a sectors basis hx w hQP
  exact ⟨F, fun j => by rw [hQ,hP]; exact hKeep j⟩

theorem stationOscillatorFrame_corrected (ideal raw : AxisIndex ι → Amp) {b L M η ε : ℝ}
    (hM : 0 ≤ M) (hη : 0 ≤ η) (hε : 0 < ε)
    (hShift : Shift (fun i => ideal (i,false)) (fun i => ideal (i,true)))
    (hNorm : ∀ i, normAmp (ideal i) ≤ M)
    (hEnergy : ∀ i,
      Amplitude (weightedAmp (ideal i) (fun p => Real.sqrt (b*L*‖p‖))) ∧
      normAmp (weightedAmp (ideal i) (fun p => Real.sqrt (b*L*‖p‖))) ≤ M)
    (hData : ∀ i, axisError b L η (raw i) (ideal i))
    (hSmall : StationFrameCorrectionBounds ι M η ε) :
    ∃ F : OscFrame w ι, corrected b L ε ideal raw (StationFlags.axis F) := by
  obtain ⟨installed,hCorr,hInstalled⟩ :=
    stationSources_corrected_of_axisError ideal raw hM hη hε hShift hNorm hEnergy hData
      hSmall.1 hSmall.2.1 hSmall.2.2
  obtain ⟨F,hq,hp⟩ := oscillatorFrame a sectors basis hx w hInstalled
  have hAxis : StationFlags.axis F = installed := by
    funext j
    rcases j with ⟨j,_|_⟩ <;> simp [StationFlags.axis,hq,hp]
  exact ⟨F,hAxis.symm ▸ hCorr⟩

theorem stationOscillatorFrame_correctedOn (I : Finset ι)
    (ideal raw : AxisIndex ↥I → Amp) {b L M η ε : ℝ}
    (hM : 0 ≤ M) (hη : 0 ≤ η) (hε : 0 < ε)
    (hShift : Shift (fun i => ideal (i,false)) (fun i => ideal (i,true)))
    (hNorm : ∀ i, normAmp (ideal i) ≤ M)
    (hEnergy : ∀ i,
      Amplitude (weightedAmp (ideal i) (fun p => Real.sqrt (b*L*‖p‖))) ∧
      normAmp (weightedAmp (ideal i) (fun p => Real.sqrt (b*L*‖p‖))) ≤ M)
    (hData : ∀ i, axisError b L η (raw i) (ideal i))
    (hSmall : StationFrameCorrectionBounds ↥I M η ε) :
    ∃ F : OscFrame w ι,
      corrected b L ε ideal raw (fun j => if j.2 then F.p j.1.val else F.q j.1.val) := by
  obtain ⟨installed,hCorr,hInstalled⟩ :=
    stationSources_corrected_of_axisError ideal raw hM hη hε hShift hNorm hEnergy hData
      hSmall.1 hSmall.2.1 hSmall.2.2
  obtain ⟨F,hF⟩ := stationOscillatorFrame_extend w a sectors basis hx I hInstalled
  have hAxis : (fun j : AxisIndex ↥I => if j.2 then F.p j.1.val else F.q j.1.val) = installed := by
    funext j
    rcases j with ⟨j,_|_⟩ <;> simp [(hF j).1,(hF j).2]
  exact ⟨F,hAxis.symm ▸ hCorr⟩

variable {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
  {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N} {L : ℝ}

/-- The selected compact sources furnish the literal installed writer
columns at the writer's stationary mark. -/
theorem stationWriterFrame_corrected (A : Slots P k) (θ : P.box) (σ : ℝ)
    (sources : A.layout.Ports → Bool → StationPlacement.CompactAxis (P.D θ.val) S L (2*σ) σ)
    {M η ε : ℝ} (hM : 0 ≤ M) (hη : 0 ≤ η) (hε : 0 < ε)
    (hSmall : StationFrameCorrectionBounds k.Ports M η ε) :
    let ideal (j : AxisIndex k.Ports) := held S P θ L (2*σ) (A.sample θ j.1 j.2)
    let raw (j : AxisIndex k.Ports) := A.layout.selected (fun i => (sources i j.2).axis) j.1
    Shift (fun i => ideal (i,false)) (fun i => ideal (i,true)) →
    (∀ i, normAmp (ideal i) ≤ M) →
    (∀ i, Amplitude (weightedAmp (ideal i) (fun p => Real.sqrt (b*L*‖p‖))) ∧
      normAmp (weightedAmp (ideal i) (fun p => Real.sqrt (b*L*‖p‖))) ≤ M) →
    (∀ i, axisError b L η (raw i) (ideal i)) →
    ∃ F : OscFrame w k.Ports, corrected b L ε ideal raw (fun j => if j.2 then F.p j.1 else F.q j.1) := by
  intro ideal raw hShift hNorm hEnergy hData
  exact stationOscillatorFrame_corrected w a sectors basis hx ideal raw hM hη hε
    hShift hNorm hEnergy hData hSmall

end QG.Scalar.Measurements.Stations
