import QG.Scalar.Fields.Flight.Instruments.FlightBoxSum
import QG.Scalar.Fields.Flight.Instruments.FlightCorrection
import QG.Scalar.Fields.Flight.Instruments.FlightLines

/-! Carry compactness and exact spherical cancellation through installation. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Shares Boson Canonical.StationFlags Canonical.StationSources

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- This includes the corrected axes on any reader group. -/
theorem flight_corrected_labels {ι : Type} [Fintype ι] (E : ℝ)
    {K : Set Amp} (hK : IsCompact (ampLp '' K)) (hValid : ∀ f ∈ K, Amplitude f) :
    ∃ D : Set Amp, IsCompact (ampLp '' D) ∧ (∀ f ∈ D, Amplitude f) ∧
      ∀ {b l ε : ℝ}, 0 < l → ε ≤ E →
      ∀ {ideal raw installed : AxisIndex ι → Amp}, corrected b l ε ideal raw installed →
      (∀ i, dilate l⁻¹ (raw i) ∈ K ∧ FlightZeroMean (dilate l⁻¹ (raw i))) →
      ∀ j, dilate l⁻¹ (installed j) ∈ D ∧ FlightZeroMean (dilate l⁻¹ (installed j)) := by
  obtain ⟨M,hM⟩ := flight_correction (ι := ι) E
  obtain ⟨D,hD,hd,hSum⟩ := flight_box_sum (ι := AxisIndex ι) M hK hValid
  refine ⟨D,hD,hd,?_⟩
  intro b l ε hl hε ideal raw installed hc hr j
  obtain ⟨c,hc',he⟩ := hM hl hε hc j
  obtain ⟨hm,hz⟩ := hSum c (fun i => dilate l⁻¹ (raw i)) hc' (fun i => (hr i).1) _ he
  exact ⟨hm,fun a ha h => hz a ha (fun i => (hr i).2 a ha h)⟩

/-- The writer first mixes the raw rows and then corrects its
stationary axes. A fixed tolerance bound works at every scale. -/
theorem flight_writer_labels {N : ℕ} {k : Scale N} (A : Canonical.StationRows.Layout k)
    (E : ℝ) {K : Set Amp} (hK : IsCompact (ampLp '' K)) (hValid : ∀ f ∈ K, Amplitude f) :
    ∃ D : Set Amp, IsCompact (ampLp '' D) ∧ (∀ f ∈ D, Amplitude f) ∧
      ∀ {b l ε : ℝ}, 0 < l → ε ≤ E →
      ∀ {ideal installed : AxisIndex k.Ports → Amp} (raw : A.Ports → Bool → Amp),
      corrected b l ε ideal (fun i => A.selected (fun j => raw j i.2) i.1) installed →
      (∀ j s, dilate l⁻¹ (raw j s) ∈ K ∧ FlightZeroMean (dilate l⁻¹ (raw j s))) →
      ∀ i, dilate l⁻¹ (installed i) ∈ D ∧ FlightZeroMean (dilate l⁻¹ (installed i)) := by
  obtain ⟨M,hM⟩ := flight_selection A
  obtain ⟨R,hR,hr,hSum⟩ := flight_box_sum (ι := Fin A.rows) M hK hValid
  obtain ⟨D,hD,hd,hCorr⟩ := flight_corrected_labels (ι := k.Ports) E hR hr
  refine ⟨D,hD,hd,?_⟩
  intro b l ε hl hε ideal installed raw hc hRaw
  refine hCorr hl hε hc ?_
  intro i
  obtain ⟨c,p,hc',he⟩ := hM l (fun j => raw j i.2) i.1
  obtain ⟨hm,hz⟩ := hSum c (fun j => dilate l⁻¹ (raw (p j) i.2)) hc'
    (fun j => (hRaw _ _).1) _ he
  exact ⟨hm,fun a ha h => hz a ha (fun j => (hRaw _ _).2 a ha h)⟩

end QG.Scalar.Fields
