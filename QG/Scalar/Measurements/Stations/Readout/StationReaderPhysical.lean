import QG.Scalar.Measurements.Stations.Pulses.StationPhysicalSynthesis
import QG.Scalar.Measurements.Stations.Readout.StationReaderReference
import QG.Scalar.Measurements.Stations.Readout.StationReaderApart

/-! Compute the incoming physical stock on the installed reader from the
actual compact sources and the one ideal array at every fitted geometry. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares QG.Boson Canonical Canonical.Stations Canonical.StationFlags
open QG.Scalar.Geometry
open ScalarModel.Stations (Record groupAt)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 3072

variable {c : Constants} {x : Realized c} {F : EinsteinFlow c}
  {e : Canonical.Background x} {S : History → Tangent} {w : Field x}
  {χ : Test} {b L C : ℝ} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {k : Scale N} {A : Slots P k} {T : PilotPlan w P N L C}
  {C₅ : Encoder} {E : Code k C₅}

open Spectral

/-- Per-column level coefficient, fixed independently of the number
of cells, pulse width, occupation cut and fitted record. -/
def stationPhysicalReaderRate (R : ℝ) (level : ℕ) : ℝ :=
  2 * stationArrayCovarianceCap R level * R^2 * (1+R^2)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- The numerical moment test is on undilated installed columns.
All returns, slopes, earlier exchanges, gaps and stationary idle
conditions are derived on this equipment, whose battery calibration is retained. -/
theorem stationReader_physicalKept (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S)
    (a : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary sectors basis) :
    ∃ δ > 0, ∃ M > 0, ∀ {χ : Test} {b : ℝ} {H : Harmonics} {P : Prior e χ b H}
      {N : ℕ} {k : Scale N} (A : Slots P k) {K R : ℝ}, 0 ≤ K → K < R →
      ∃ ε > 0, ∀ {C₅ : Encoder} {E : Code k C₅} {L C : ℝ} {T : PilotPlan w P N L C}
        (D : Reader w S A T) (W : ∀ θ, Writer w S P A E θ L C) (hL : 0 < L),
      D.approximationError ≤ ε → (∀ θ, (W θ).approximationError ≤ ε) →
      (∀ θ : P.box, Nonempty (StationEquatorFamily (P.D θ.val))) →
      (∀ θ : P.box, xNorm 6 (energyData c (P.z θ.val)) ≤ δ) →
      (∀ θ, stationBoundedAxesOn N b K (fun i s => stationEquatorialReaderAxis A θ (i,s))) →
      (∀ r ∈ T.records, ∀ i (j : AxisIndex ↥(A.layout.group i)),
        let q := stationColumnEnergy L (D.frame r i) (j.1.val,j.2)
        M * (normAmp q * xNorm 1 q) ≤ (R*((N:ℝ)/b))^2) →
      ∃ D' : Reader w S A T, StationReaderApart D' ∧
        D'.date = D.date ∧ D'.frame = D.frame ∧ D'.allow = D.allow ∧
        D'.σ = D.σ ∧ D'.h = D.h ∧ D'.cell = D.cell ∧ D'.approximationError = D.approximationError ∧
        HEq D'.sources D.sources ∧
        (∀ i, (D'.battery i).incomingEnergy = stationPhysicalReaderRate R k.level * N * k.cols / b) ∧
        (∃ (ι : Type) (B : HilbertBasis ι ℂ D'.lab.equipment.E) (p : ι → ℝ),
          Countable ι ∧ Diagonal D'.lab.A B p) ∧
        (∀ t z, D'.flagIncoming.spectrum.bounded (forward c.hbar t) z = z) ∧
        MeanBound D'.stock D'.lab.A (stationCalibratedReaderIncomingCap c A.layout L
          (stationReaderLevel (stationArrayCovarianceCap R k.level) R b k)) ∧
        (∀ M r, r ∈ T.records → ∀ i, predictedBattery D' (W (T.estimate r)) M r i) ∧
        ∃ (e₀ : ℝ) (he₀ : 0 ≤ e₀)
          (bound : ∀ M r, r ∈ T.records → ∀ i, stationReferenceReaderGap D W M r i ≤ e₀),
          D' = stationCalibratedReader D W a sectors basis hx hL e₀ he₀ bound ∧
          e₀ = stationPhysicalReaderRate R k.level * N * k.cols / b := by
  obtain ⟨δ,hδ,M,hM,hv⟩ := stationReader_velocity_bound w hF
  refine ⟨δ,hδ,M,hM,?_⟩
  intro χ b H P N k A K R hK hKR
  obtain ⟨ε,hε,h⟩ := stationReader_covariance_bound w hF A hK hKR
  refine ⟨ε,hε,?_⟩
  intro C₅ E L C T D W hL he hew hU hz hRows hm
  have hb : 0 < b := (P.D (T.estimate 0).val).regular.2.2.2.2.1
  have hR := hK.trans hKR.le
  let K' := stationArrayCovarianceCap R k.level
  have hK' : 0 ≤ K' := stationArrayCovarianceCap_nonneg R k.level
  let e₀ := stationReaderLevel K' R b k
  have he₀ : 0 ≤ e₀ := by unfold e₀ stationReaderLevel; positivity
  have hLevel (mask r) (hr : r ∈ T.records) (i : StationRows.Group k A.layout.rows) :
      stationReferenceReaderGap D W mask r i ≤ e₀ := by
    obtain ⟨hs,hB⟩ := h D W hL he r hr (hew _) (hRows _)
    exact (le_abs_self _).trans (stationReaderGap_le D W hL hR hK' mask r hr i (hs i)
      (hv D hL r hr (hz _) (hU _) i R hR (hm r hr i)) hB)
  have hIncoming : e₀ = stationPhysicalReaderRate R k.level * N * k.cols / b := by
    unfold e₀ stationReaderLevel K' stationPhysicalReaderRate
    ring
  let charge := readerBatteryData T.records e₀ he₀ (stationReferenceReaderGap D W) hLevel
  refine ⟨stationCalibratedReader D W a sectors basis hx hL e₀ he₀ hLevel,
    stationCalibratedReader_apart D W a sectors basis hx hL e₀ he₀ hLevel,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,HEq.rfl,(fun _ => hIncoming),?_,
    stationBatteryIncoming_idle (ι := A.layout.Ports) x charge (stationReaderFlagKey A.layout) hL,
    stationCalibratedReader_stockBound D W a sectors basis hx hL _ he₀ hLevel,
    stationCalibratedReader_predicted D W a sectors basis hx hL _ he₀ hLevel,
    ⟨e₀,he₀,hLevel,rfl,hIncoming⟩⟩
  exact ⟨_,_,_,inferInstance,stationBattery_diagonal (ι := A.layout.Ports)
    x charge (stationReaderFlagKey A.layout) hL⟩

theorem stationReader_physicalWithBands (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S)
    (a : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary sectors basis) :
    ∃ δ > 0, ∃ M > 0, ∀ {χ : Test} {b : ℝ} {H : Harmonics} {P : Prior e χ b H}
      {N : ℕ} {k : Scale N} (A : Slots P k) {K R : ℝ}, 0 ≤ K → K < R →
      ∃ ε > 0, ∀ {C₅ : Encoder} {E : Code k C₅} {L C : ℝ} {T : PilotPlan w P N L C}
        (D : Reader w S A T) (W : ∀ θ, Writer w S P A E θ L C), 0 < L →
      D.approximationError ≤ ε → (∀ θ, (W θ).approximationError ≤ ε) →
      (∀ θ : P.box, Nonempty (StationEquatorFamily (P.D θ.val))) →
      (∀ θ : P.box, xNorm 6 (energyData c (P.z θ.val)) ≤ δ) →
      (∀ θ, stationBoundedAxesOn N b K (fun i s => stationEquatorialReaderAxis A θ (i,s))) →
      (∀ r ∈ T.records, ∀ i (j : AxisIndex ↥(A.layout.group i)),
        let q := stationColumnEnergy L (D.frame r i) (j.1.val,j.2)
        M * (normAmp q * xNorm 1 q) ≤ (R*((N:ℝ)/b))^2) →
      ∃ D' : Reader w S A T, StationReaderApart D' ∧
        D'.date = D.date ∧ D'.frame = D.frame ∧ D'.allow = D.allow ∧
        D'.σ = D.σ ∧ D'.h = D.h ∧ D'.cell = D.cell ∧ D'.approximationError = D.approximationError ∧
        HEq D'.sources D.sources ∧
        (∀ i, (D'.battery i).incomingEnergy = stationPhysicalReaderRate R k.level * N * k.cols / b) ∧
        (∃ (ι : Type) (B : HilbertBasis ι ℂ D'.lab.equipment.E) (p : ι → ℝ),
          Countable ι ∧ Diagonal D'.lab.A B p) ∧
        (∀ t z, D'.flagIncoming.spectrum.bounded (forward c.hbar t) z = z) ∧
        MeanBound D'.stock D'.lab.A (stationCalibratedReaderIncomingCap c A.layout L
          (stationReaderLevel (stationArrayCovarianceCap R k.level) R b k)) ∧
        ∀ M r, r ∈ T.records → ∀ i, predictedBattery D' (W (T.estimate r)) M r i := by
  obtain ⟨δ,hδ,M,hM,hBuild⟩ := stationReader_physicalKept w hF a sectors basis hx
  refine ⟨δ,hδ,M,hM,?_⟩
  intro χ b H P N k A K R hK hKR
  obtain ⟨ε,hε,hReader⟩ := hBuild (P := P) A hK hKR
  refine ⟨ε,hε,?_⟩
  intro C₅ E L C T D W hL he hew hU hz hRows hm
  obtain ⟨D',hApart,hDate,hFrame,hAllow,hσ,hh,hCell,hError,hSources,hIncoming,
    hDiag,hIdle,hStock,hPredicted,_⟩ := hReader D W hL he hew hU hz hRows hm
  exact ⟨D',hApart,hDate,hFrame,hAllow,hσ,hh,hCell,hError,hSources,hIncoming,
    hDiag,hIdle,hStock,hPredicted⟩

theorem stationReader_physical (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S)
    (a : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary sectors basis) :
    ∃ δ > 0, ∃ M > 0, ∀ {χ : Test} {b : ℝ} {H : Harmonics} {P : Prior e χ b H}
      {N : ℕ} {k : Scale N} (A : Slots P k) {K R : ℝ}, 0 ≤ K → K < R →
      ∃ ε > 0, ∀ {C₅ : Encoder} {E : Code k C₅} {L C : ℝ} {T : PilotPlan w P N L C}
        (D : Reader w S A T) (W : ∀ θ, Writer w S P A E θ L C), 0 < L →
      D.approximationError ≤ ε → (∀ θ, (W θ).approximationError ≤ ε) →
      (∀ θ : P.box, Nonempty (StationEquatorFamily (P.D θ.val))) →
      (∀ θ : P.box, xNorm 6 (energyData c (P.z θ.val)) ≤ δ) →
      (∀ θ, stationBoundedAxesOn N b K (fun i s => stationEquatorialReaderAxis A θ (i,s))) →
      (∀ r ∈ T.records, ∀ i (j : AxisIndex ↥(A.layout.group i)),
        let q := stationColumnEnergy L (D.frame r i) (j.1.val,j.2)
        M * (normAmp q * xNorm 1 q) ≤ (R*((N:ℝ)/b))^2) →
      ∃ D' : Reader w S A T, D'.date = D.date ∧ D'.frame = D.frame ∧ D'.allow = D.allow ∧
        D'.σ = D.σ ∧ D'.h = D.h ∧ D'.cell = D.cell ∧ D'.approximationError = D.approximationError ∧
        HEq D'.sources D.sources ∧
        (∀ i, (D'.battery i).incomingEnergy = stationPhysicalReaderRate R k.level * N * k.cols / b) ∧
        (∃ (ι : Type) (B : HilbertBasis ι ℂ D'.lab.equipment.E) (p : ι → ℝ),
          Countable ι ∧ Diagonal D'.lab.A B p) ∧
        (∀ t z, D'.flagIncoming.spectrum.bounded (forward c.hbar t) z = z) ∧
        MeanBound D'.stock D'.lab.A (stationCalibratedReaderIncomingCap c A.layout L
          (stationReaderLevel (stationArrayCovarianceCap R k.level) R b k)) ∧
        ∀ M r, r ∈ T.records → ∀ i, predictedBattery D' (W (T.estimate r)) M r i := by
  obtain ⟨δ,hδ,M,hM,h⟩ := stationReader_physicalWithBands w hF a sectors basis hx
  refine ⟨δ,hδ,M,hM,?_⟩
  intro χ b H P N k A K R hK hKR
  obtain ⟨ε,hε,hBuild⟩ := h (P := P) A hK hKR
  refine ⟨ε,hε,?_⟩
  intro C₅ E L C T D W hL he hew hU hz hRows hm
  obtain ⟨D',_,hd⟩ := hBuild D W hL he hew hU hz hRows hm
  exact ⟨D',hd⟩

end QG.Scalar.Measurements.Stations
