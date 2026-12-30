import QG.Scalar.Measurements.Stations.Pulses.StationPhysicalSynthesis
import QG.Scalar.Measurements.Stations.Writing.StationCalibratedWriter
import QG.Scalar.Measurements.Stations.Optics.StationLaunchExtend
import QG.Scalar.Measurements.Stations.Writing.StationWriterApart

/-! Set the writer levels from its physical columns before the final cap.
The fixed stock bound is retained for the price on the occupied trial. -/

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

def stationPhysicalWriterRate (R : ℝ) (level : ℕ) : ℝ :=
  max 1 (stationGapCap R level)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- Use a reference bank with zero charge to evaluate the central
quadratic. The written field, mixed columns and the equipment charged
to the design rate are retained with the calibration of this writer. -/
theorem stationWriter_physicalKept (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S)
    (a : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary sectors basis) :
    ∃ δ > 0, ∃ M > 0, ∀ {χ : Test} {b : ℝ} {H : Harmonics} {P : Prior e χ b H}
      {N : ℕ} {k : Scale N} (A : Slots P k) {K R : ℝ}, 0 ≤ K → K < R →
      ∃ ε > 0, ∀ {C₅ : Encoder} (E : Code k C₅) (θ : P.box) {L C κ σ : ℝ} {h : ℝ → ℝ},
      ∀ (hL : 0 < L), stationPhysicalWriterRate R k.level ≤ C →
      1 + stationVacuumFactor R ≤ (2*(k.level:ℝ)+1)*κ/2 →
      ∀ (hwidth : let r := k.s*b/((N:ℝ)*k.m)
        r/C ≤ 2*σ ∧ 2*σ ≤ C*r ∧ pulse h σ ∧ 3*σ < P.time),
      stationBoundedAxesOn N b K (fun i s => (P.right θ.val θ.property).f (A.rowSample θ i s)) →
      Nonempty (StationEquatorFamily (P.D θ.val)) →
      xNorm 6 (energyData c (P.z θ.val)) ≤ δ →
      ∀ (sources : A.layout.Ports → Bool →
        StationPlacement.CompactAxis (P.D θ.val) S L (2*σ) σ),
      ∀ (hclear : ∀ i s, StationLaunchClearance (sources i s)),
      ∀ (X : OscFrame w k.Ports) {η : ℝ}, η ≤ ε →
      ∀ (hc : StationSources.corrected b L η
        (fun i => held S P θ L (2*σ) (A.sample θ i.1 i.2))
        (fun i => A.layout.selected (fun j => (sources j i.2).axis) i.1) (axis X)),
      (∀ i, let q := stationColumnEnergy L X i
        c.hbar*κ*((N:ℝ)/b) ≤ normAmp q ^ 2 ∧
        M * (normAmp q * xNorm 1 q) ≤ (R*((N:ℝ)/b))^2) →
      ∃ W : Writer w S P A E θ L C, StationWriterApart W ∧
        W.σ = σ ∧ W.h = h ∧ W.T = X ∧ W.approximationError = η ∧ HEq W.sources sources ∧
        W.field = stationEntranceBlank w (P.z θ.val) L ∧
        (∀ j, (W.battery j).incomingEnergy ≤ stationPhysicalWriterRate R k.level * N * k.m / (k.s*b)) ∧
        (∃ (ι : Type) (B : HilbertBasis ι ℂ W.lab.equipment.E) (p : ι → ℝ),
          Countable ι ∧ Diagonal W.lab.A B p) ∧
        (∀ t z, W.flagIncoming.spectrum.bounded (forward c.hbar t) z = z) ∧
        ∃ (ref : Apparatus x)
          (Q : ∀ j, Central (w := w) ref (returnedGroup w S (P.z θ.val) L (2*σ) X (groupAt k j none)))
          (hC : 0 < C)
          (hscale : ∀ j,
            let scale := (N:ℝ)*k.m/(b*k.s)
            let gap := stationBeforeMean (Q j) - stationAfterMean (Q j)
            scale/C ≤ gap ∧ gap ≤ C*scale),
          W = stationCalibratedWriter A E θ hL X a sectors basis hx hC hwidth sources hclear η hc Q hscale ∧
          ∀ j, (W.battery j).incomingEnergy =
            stationBeforeMean (W.quadratic j) - stationAfterMean (W.quadratic j) := by
  obtain ⟨δ,hδ,M,hM,hq⟩ := stationWriter_energy w hF
  refine ⟨δ,hδ,M,hM,?_⟩
  intro χ b H P N k A K R hK hKR
  obtain ⟨ε,hε,hs⟩ := stationWriter_synthesis w hF A hKR
  refine ⟨ε,hε,?_⟩
  intro C₅ E θ L C κ σ h hL hCap hlevel hwidth hRows hU hz sources hclear X η hη hc hm
  have hb : 0 < b := (P.D θ.val).regular.2.2.2.2.1
  have hσ := hwidth.2.2.1.1
  have ht : 2*σ ∈ Ioo 0 P.time := ⟨by positivity, by linarith only [hσ,hwidth.2.2.2]⟩
  have hreg := stationWriterColumns_regular (A := A) (P := P) hF θ hU hL
    (Ioo_subset_Icc_self ht) X sources hc
  have hsynth := hs θ hRows _ (Ioo_subset_Icc_self ht) _ hL X _ hη hc
  let rate := stationPhysicalWriterRate R k.level
  have hRate : 1 ≤ rate := le_max_left _ _
  have hPos : 0 < rate := zero_lt_one.trans_le hRate
  let ref := stationBatteryApparatus (ι := k.Ports) x
    (writerBatteryData (fun _ => 0) (fun _ => le_rfl)) (stationWriterFlagKey k) hL
  obtain ⟨Q,hQ⟩ := hq (P := P) θ hz _ ht _ hL k ref X (hK.trans hKR.le)
    hlevel hRate (le_max_right _ _) (fun i => ⟨hreg i,hm i⟩) hsynth
  let scale := (N:ℝ)*k.m/(b*k.s)
  let gap j := stationBeforeMean (Q j) - stationAfterMean (Q j)
  have hScale : 0 ≤ scale := by unfold scale; positivity
  have hBounds (j) : scale/C ≤ gap j ∧ gap j ≤ C*scale :=
    ⟨(div_le_div_of_nonneg_left hScale hPos hCap).trans (hQ j).1,
      (hQ j).2.trans (mul_le_mul_of_nonneg_right hCap hScale)⟩
  have hg (j) : 0 ≤ gap j := (div_nonneg hScale hPos.le).trans (hQ j).1
  let charge := writerBatteryData gap hg
  refine ⟨stationCalibratedWriter A E θ hL X a sectors basis hx (hPos.trans_le hCap)
    hwidth sources hclear η hc Q hBounds,
    stationCalibratedWriter_apart A E θ hL X a sectors basis hx (hPos.trans_le hCap)
      hwidth sources hclear η hc Q hBounds, rfl,rfl,rfl,rfl,HEq.rfl,rfl,?_,?_,
    stationBatteryIncoming_idle (ι := k.Ports) x charge (stationWriterFlagKey k) hL,
    ⟨ref,Q,hPos.trans_le hCap,hBounds,rfl,fun _ => rfl⟩⟩
  · intro j
    change gap j ≤ _
    exact (hQ j).2.trans_eq (by unfold rate; ring)
  · exact ⟨_,_,_,inferInstance,stationBattery_diagonal (ι := k.Ports)
      x charge (stationWriterFlagKey k) hL⟩

theorem stationWriter_physicalWithBands (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S)
    (a : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary sectors basis) :
    ∃ δ > 0, ∃ M > 0, ∀ {χ : Test} {b : ℝ} {H : Harmonics} {P : Prior e χ b H}
      {N : ℕ} {k : Scale N} (A : Slots P k) {K R : ℝ}, 0 ≤ K → K < R →
      ∃ ε > 0, ∀ {C₅ : Encoder} (E : Code k C₅) (θ : P.box) {L C κ σ : ℝ} {h : ℝ → ℝ},
      0 < L → stationPhysicalWriterRate R k.level ≤ C →
      1 + stationVacuumFactor R ≤ (2*(k.level:ℝ)+1)*κ/2 →
      (let r := k.s*b/((N:ℝ)*k.m)
       r/C ≤ 2*σ ∧ 2*σ ≤ C*r ∧ pulse h σ ∧ 3*σ < P.time) →
      stationBoundedAxesOn N b K (fun i s => (P.right θ.val θ.property).f (A.rowSample θ i s)) →
      Nonempty (StationEquatorFamily (P.D θ.val)) →
      xNorm 6 (energyData c (P.z θ.val)) ≤ δ →
      ∀ (sources : A.layout.Ports → Bool →
        StationPlacement.CompactAxis (P.D θ.val) S L (2*σ) σ),
      (∀ i s, StationLaunchClearance (sources i s)) →
      ∀ (X : OscFrame w k.Ports) {η : ℝ}, η ≤ ε →
      StationSources.corrected b L η
        (fun i => held S P θ L (2*σ) (A.sample θ i.1 i.2))
        (fun i => A.layout.selected (fun j => (sources j i.2).axis) i.1) (axis X) →
      (∀ i, let q := stationColumnEnergy L X i
        c.hbar*κ*((N:ℝ)/b) ≤ normAmp q ^ 2 ∧
        M * (normAmp q * xNorm 1 q) ≤ (R*((N:ℝ)/b))^2) →
      ∃ W : Writer w S P A E θ L C, StationWriterApart W ∧
        W.σ = σ ∧ W.h = h ∧ W.T = X ∧ W.approximationError = η ∧ HEq W.sources sources ∧
        W.field = stationEntranceBlank w (P.z θ.val) L ∧
        (∀ j, (W.battery j).incomingEnergy ≤ stationPhysicalWriterRate R k.level * N * k.m / (k.s*b)) ∧
        (∃ (ι : Type) (B : HilbertBasis ι ℂ W.lab.equipment.E) (p : ι → ℝ),
          Countable ι ∧ Diagonal W.lab.A B p) ∧
        ∀ t z, W.flagIncoming.spectrum.bounded (forward c.hbar t) z = z := by
  obtain ⟨δ,hδ,M,hM,hBuild⟩ := stationWriter_physicalKept w hF a sectors basis hx
  refine ⟨δ,hδ,M,hM,?_⟩
  intro χ b H P N k A K R hK hKR
  obtain ⟨ε,hε,hWriter⟩ := hBuild (P := P) A hK hKR
  refine ⟨ε,hε,?_⟩
  intro C₅ E θ L C κ σ h hL hCap hlevel hwidth hRows hU hz sources hclear X η hη hc hm
  obtain ⟨W,hApart,hσ,hh,hX,hError,hSources,hField,hEnergy,hDiag,hIdle,_⟩ :=
    hWriter E θ hL hCap hlevel hwidth hRows hU hz sources hclear X hη hc hm
  exact ⟨W,hApart,hσ,hh,hX,hError,hSources,hField,hEnergy,hDiag,hIdle⟩

theorem stationWriter_physical (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S)
    (a : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary sectors basis) :
    ∃ δ > 0, ∃ M > 0, ∀ {χ : Test} {b : ℝ} {H : Harmonics} {P : Prior e χ b H}
      {N : ℕ} {k : Scale N} (A : Slots P k) {K R : ℝ}, 0 ≤ K → K < R →
      ∃ ε > 0, ∀ {C₅ : Encoder} (E : Code k C₅) (θ : P.box) {L C κ σ : ℝ} {h : ℝ → ℝ},
      0 < L → stationPhysicalWriterRate R k.level ≤ C →
      1 + stationVacuumFactor R ≤ (2*(k.level:ℝ)+1)*κ/2 →
      (let r := k.s*b/((N:ℝ)*k.m)
       r/C ≤ 2*σ ∧ 2*σ ≤ C*r ∧ pulse h σ ∧ 3*σ < P.time) →
      stationBoundedAxesOn N b K (fun i s => (P.right θ.val θ.property).f (A.rowSample θ i s)) →
      Nonempty (StationEquatorFamily (P.D θ.val)) →
      xNorm 6 (energyData c (P.z θ.val)) ≤ δ →
      ∀ (sources : A.layout.Ports → Bool →
        StationPlacement.CompactAxis (P.D θ.val) S L (2*σ) σ),
      (∀ i s, StationLaunchClearance (sources i s)) →
      ∀ (X : OscFrame w k.Ports) {η : ℝ}, η ≤ ε →
      StationSources.corrected b L η
        (fun i => held S P θ L (2*σ) (A.sample θ i.1 i.2))
        (fun i => A.layout.selected (fun j => (sources j i.2).axis) i.1) (axis X) →
      (∀ i, let q := stationColumnEnergy L X i
        c.hbar*κ*((N:ℝ)/b) ≤ normAmp q ^ 2 ∧
        M * (normAmp q * xNorm 1 q) ≤ (R*((N:ℝ)/b))^2) →
      ∃ W : Writer w S P A E θ L C,
        W.σ = σ ∧ W.h = h ∧ W.T = X ∧ W.approximationError = η ∧ HEq W.sources sources ∧
        W.field = stationEntranceBlank w (P.z θ.val) L ∧
        (∀ j, (W.battery j).incomingEnergy ≤ stationPhysicalWriterRate R k.level * N * k.m / (k.s*b)) ∧
        (∃ (ι : Type) (B : HilbertBasis ι ℂ W.lab.equipment.E) (p : ι → ℝ),
          Countable ι ∧ Diagonal W.lab.A B p) ∧
        ∀ t z, W.flagIncoming.spectrum.bounded (forward c.hbar t) z = z := by
  obtain ⟨δ,hδ,M,hM,h⟩ := stationWriter_physicalWithBands w hF a sectors basis hx
  refine ⟨δ,hδ,M,hM,?_⟩
  intro χ b H P N k A K R hK hKR
  obtain ⟨ε,hε,hBuild⟩ := h (P := P) A hK hKR
  refine ⟨ε,hε,?_⟩
  intro C₅ E θ L C κ σ h hL hCap hlevel hwidth hRows hU hz sources hclear X η hη hc hm
  obtain ⟨W,_,hw⟩ := hBuild E θ hL hCap hlevel hwidth hRows hU hz sources hclear X hη hc hm
  exact ⟨W,hw⟩

end QG.Scalar.Measurements.Stations
