import QG.Scalar.Measurements.Stations.Writing.StationPilotPaths
import QG.Scalar.Measurements.Stations.Writing.StationJointComparison

/-! Ordinary instrument bound for the six observed arms and the full data word. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson QG.Approximation
open QG.Recognition QG.Witness
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open Barriers (modes)
open Canonical Canonical.Stations Canonical.StationFlags Canonical.StationSources
open ScalarModel.Stations (Record groupAt probeShape)
open QG.Scalar.Laboratory.NativePilotAdmission (GrazingTensorHigh GrazingTensorInfrared)

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {b : ℝ} {χ : Test} {Q : Prior e χ b modes} {N : ℕ} {L C : ℝ}
    {S : History → Tangent} {Φ : Geometry.EinsteinFlow c}

/-- Complete instrument test on one ordinary field and the band
product, with separate pilot stops and a record-dependent reader stop. -/
def StationOrdinaryWord {K Y : Hilbert} {α : Type} [Fintype α]
    (R : Split x.H K Y) (T : PilotPlan w Q N L C) (he : ∀ i r, T.authorized i r)
    (V : ∀ i r, Fin (T.arms i r).P → ℝ → Unitary x.H x.H)
    (G : α → ℝ → Op Y) (F : ↥T.records → α → ℝ → Op Y) (b₀ ε : ℝ) : Prop :=
  ∃ (W : ℝ → Unitary Y Y) (D : ↥T.records → ℝ → Unitary Y Y)
    (W₁ : α → ℝ → Unitary Y Y) (D₁ : ↥T.records → α → ℝ → Unitary Y Y),
    StationSolution (fun s => ∑ i, G i s) 0 W ∧
    (∀ r, StationSolution (fun s => ∑ i, F r i s) T.finish (D r)) ∧
    (∀ i, StationSolution (G i) 0 (W₁ i)) ∧
    (∀ r i, StationSolution (F r i) T.finish (D₁ r i)) ∧
    ∀ (d : Fin 6 → Record → ℝ),
      (∀ i r, d i r ∈ Icc (T.arms i r).start (T.arms i r).stop) →
      let U := fun i r j => V i r j (d i r)
      ∀ (t : ↥T.records → ℝ), (∀ r, t r ∈ Icc T.finish Q.time) →
      ∀ E : ↥T.records → Op K, (∀ r, ‖E r‖ ≤ 1) →
      ‖(∑ r : ↥T.records, stationVacuum x R
          (sandwich (stationOrdinaryTrial R T U r.val (D r (t r)) (W b₀)) (R.right.pull (E r)))) -
        (∑ r : ↥T.records, pilotCyclicWeight (pilotOrdinaryKernel T U he) r.val •
          (Finset.univ : Finset α).toList.foldl (fun B i => stationVacuum x R
            (sandwich (unitaryOp (D₁ r i (t r)) * unitaryOp (W₁ i b₀)) (R.right.pull B))) (E r))‖
        ≤ ε

/-- Use the same rapid tolerance for the instrument with the six pilot arms
and the deterministic data comparison at each fixed record. -/
theorem stationOrdinaryProduct_kept (Q : Prior e χ b modes) (w : Field x) (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
    (a : Shear c) (F : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary F basis)
    {ρ B : ℝ} (hb : 0 < b) (hρ : 0 < ρ) (hB : 0 < B)
    (D₀ : PilotSettings.Design) {h : ℝ → ℝ} (hh : probeShape h)
    {K R M : ℝ} (hK : 1 ≤ K) (hC : 1 ≤ C) (hR : 0 ≤ R) (hM : 0 < M)
    (costs : PilotGrazingInstalledCosts)
    {η ζ : ℕ → ℝ} (hη : ∀ N, 0 < η N) (hr : rapid atTop (fun N : ℕ => (N:ℝ)) η)
    (hζ : ∀ N, 0 < ζ N) (ht : rapid atTop (fun N : ℕ => (N:ℝ)) ζ)
    (hS : StationAngularTransport S Q K) :
    ∃ ε : ℕ → ℝ, (∀ N, 0 < ε N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) ε ∧
    ∀ᶠ N : ℕ in atTop, ∀ {k : Scale N} (A : Slots Q k),
      (A.layout.rows:ℝ) ≤ ρ*N → (k.cols:ℝ)*k.s ≤ ρ*(N:ℝ)^2 →
      ∀ {L : ℝ} (hL : 0 < L) (T : PilotPlan w Q N L C)
        (Z : StationAzimuthBasis modes) (q : Finset ℕ),
      (∀ i, Disjoint q (T.bands i).band) → ∀ u : ℝ, 0 < u →
      ∀ he : ∀ i r, T.authorized i r,
      T.design = D₀ → T.h₀ = h → T.localizationError ≤ ζ N →
      (∀ i r, pairedFlight S T i r) →
      (∀ i r, ∀ {f y p}, T.sites i r = .rim f y p →
        normAmp ((T.arms i r).axis (T.arms i r).start) ≤ R) →
      (∀ i r, ∀ {y p v date E}, T.sites i r = .grazing y p v date E →
        ∀ side, GrazingTensorHigh (E side) (T.K i) costs.high ∧
          GrazingTensorInfrared (E side) (T.K i) costs.infrared) →
      ∀ β : Q.box, (∀ i r, returnedBand S T i r β) →
      (∀ i r, ∀ {y p v date E}, T.sites i r = .grazing y p v date E →
        ∀ side s, s ∈ bumpDates v (date side) →
          StationBandFrame (Z.space (T.bands i).band univ) N M (η N)
            (pilotBandAxes (S [(Q.z β.val,s)]) (E side) (T.K i))) →
      ∃ V₀ : ∀ i r, Fin (T.arms i r).P → ℝ → Unitary x.H x.H,
      (∀ i r, StationPilotPath S T β i r (V₀ i r)) ∧
      ∀ {C₅ : Encoder} {E : Code k C₅} {θ : Q.box}
        (W : Writer w S Q A E θ L C) (D : Reader w S A T),
      StationWriterApart W → StationReaderApart D →
      StationPulseBounds W.h W.σ B → StationPulseBounds D.h D.σ B →
      (∀ i, ∀ s ∈ Icc (-W.σ) W.σ, StationBandFrame (Z.space q (stationAzimuthWindow N u i))
        N M (η N) (returnedGroup w S (Q.z β.val) L (2*W.σ) W.T (groupAt k i none) s)) →
      (∀ r ∈ T.records, ∀ i : StationRows.Group k A.layout.rows, ∀ s ∈ Icc (-D.σ) D.σ,
        StationBandFrame (Z.space q (stationAzimuthWindow N u i.1)) N M (η N)
          (returnedGroup w S (Q.z β.val) L (D.date r i) (D.frame r i) (A.layout.group i) s)) →
      ∀ {K I V Y : Hilbert} (X : Split W.lab.equipment D.lab.equipment K)
        (U : Split K I V) (R : Split x.H V Y) (z : I.E), ‖z‖ = 1 →
      ∃ (I₁ I₂ : Hilbert) (J₁ : Split W.lab.H I₁ Y) (J₂ : Split D.lab.H I₂ Y),
        (∀ B, R.left.pull B = J₁.left.pull (W.lab.split.left.pull B)) ∧
        (∀ B, R.left.pull B = J₂.left.pull (D.lab.split.left.pull B)) ∧
        (∀ B, J₁.left.pull (W.lab.split.right.pull B) = R.right.pull (U.left.pull (X.left.pull B))) ∧
        (∀ B, J₂.left.pull (D.lab.split.right.pull B) = R.right.pull (U.left.pull (X.right.pull B))) ∧
        ∀ mask : Mask, StationOrdinaryWord R T he V₀
          (fun i s => J₁.left.pull (stationWriterCommand a F basis hx W β hL i s))
          (fun r i s => J₂.left.pull
            (∑ j, stationReaderCommand a F basis hx D β hL r.val mask (i,j) s))
          (3*W.σ) (ε N) ∧
          StationDataTest R T
            (fun i s => J₁.left.pull (stationWriterCommand a F basis hx W β hL i s))
            (fun r i s => J₂.left.pull
              (∑ j, stationReaderCommand a F basis hx D β hL r.val mask (i,j) s))
            (3*W.σ) (ε N) := by
  obtain ⟨H,hH,δ,hδ,hd,hPilot⟩ := stationPilotPaths w hΦ a F basis hx D₀ hh hK hC hR hM
    costs hη hr hζ ht hS
  obtain ⟨ε,hε,heps,hJoint⟩ :=
    stationJointComparison_kept Q w hΦ a F basis hx hb hC hρ hM hB hη hr hH 20 hδ hd
  refine ⟨ε,hε,heps,?_⟩
  filter_upwards [hPilot,hJoint] with N hp hj
  intro k A hrows hcols L hL T Z q hq u hu he hD hhT hζT hfl hrim hbanks β hband hframe
  obtain ⟨V₀,hV,hchange⟩ := hp hL T Z hD hhT hζT hfl hrim hbanks β hband hframe
  obtain ⟨P,hP⟩ := hj A hrows hcols hL T Z q hq u hu
  refine ⟨V₀,hV,?_⟩
  intro C₅ E θ W D hw hd₀ hpw hpd hfw hfd K₁ I V Y X U R₁ z hz
  obtain ⟨I₁,I₂,J₁,J₂,h₁,h₂,h₃,h₄,hm⟩ :=
    hP β W D hw hd₀ hpw hpd hfw hfd X U R₁ z hz
  refine ⟨I₁,I₂,J₁,J₂,h₁,h₂,h₃,h₄,?_⟩
  intro mask
  obtain ⟨joint,data⟩ := hm mask
  refine ⟨?_,data⟩
  obtain ⟨Xw,Xd,Xw₁,Xd₁,hw',hd',hw₁,hd₁,h⟩ := joint
  refine ⟨Xw,Xd,Xw₁,Xd₁,hw',hd',hw₁,hd₁,?_⟩
  intro d hstop V'
  exact h V' he (hchange q u k.s P R₁ d hstop)

/-- For this prior and design, choose the error before fixing the
scale. The pilot paths and their law precede the data word, mask
and any entangled input and idle. -/
theorem stationOrdinaryProduct (Q : Prior e χ b modes) (w : Field x) (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
    (a : Shear c) (F : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary F basis)
    {ρ B : ℝ} (hb : 0 < b) (hρ : 0 < ρ) (hB : 0 < B)
    (D₀ : PilotSettings.Design) {h : ℝ → ℝ} (hh : probeShape h)
    {K R M : ℝ} (hK : 1 ≤ K) (hC : 1 ≤ C) (hR : 0 ≤ R) (hM : 0 < M)
    (costs : PilotGrazingInstalledCosts)
    {η ζ : ℕ → ℝ} (hη : ∀ N, 0 < η N) (hr : rapid atTop (fun N : ℕ => (N:ℝ)) η)
    (hζ : ∀ N, 0 < ζ N) (ht : rapid atTop (fun N : ℕ => (N:ℝ)) ζ)
    (hS : StationAngularTransport S Q K) :
    ∃ ε : ℕ → ℝ, (∀ N, 0 < ε N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) ε ∧
    ∀ᶠ N : ℕ in atTop, ∀ {k : Scale N} (A : Slots Q k),
      (A.layout.rows:ℝ) ≤ ρ*N → (k.cols:ℝ)*k.s ≤ ρ*(N:ℝ)^2 →
      ∀ {L : ℝ} (hL : 0 < L) (T : PilotPlan w Q N L C)
        (Z : StationAzimuthBasis modes) (q : Finset ℕ),
      (∀ i, Disjoint q (T.bands i).band) → ∀ u : ℝ, 0 < u →
      ∀ he : ∀ i r, T.authorized i r,
      T.design = D₀ → T.h₀ = h → T.localizationError ≤ ζ N →
      (∀ i r, pairedFlight S T i r) →
      (∀ i r, ∀ {f y p}, T.sites i r = .rim f y p →
        normAmp ((T.arms i r).axis (T.arms i r).start) ≤ R) →
      (∀ i r, ∀ {y p v date E}, T.sites i r = .grazing y p v date E →
        ∀ side, GrazingTensorHigh (E side) (T.K i) costs.high ∧
          GrazingTensorInfrared (E side) (T.K i) costs.infrared) →
      ∀ β : Q.box, (∀ i r, returnedBand S T i r β) →
      (∀ i r, ∀ {y p v date E}, T.sites i r = .grazing y p v date E →
        ∀ side s, s ∈ bumpDates v (date side) →
          StationBandFrame (Z.space (T.bands i).band univ) N M (η N)
            (pilotBandAxes (S [(Q.z β.val,s)]) (E side) (T.K i))) →
      ∃ V₀ : ∀ i r, Fin (T.arms i r).P → ℝ → Unitary x.H x.H,
      (∀ i r, StationPilotPath S T β i r (V₀ i r)) ∧
      ∀ {C₅ : Encoder} {E : Code k C₅} {θ : Q.box}
        (W : Writer w S Q A E θ L C) (D : Reader w S A T),
      StationWriterApart W → StationReaderApart D →
      StationPulseBounds W.h W.σ B → StationPulseBounds D.h D.σ B →
      (∀ i, ∀ s ∈ Icc (-W.σ) W.σ, StationBandFrame (Z.space q (stationAzimuthWindow N u i))
        N M (η N) (returnedGroup w S (Q.z β.val) L (2*W.σ) W.T (groupAt k i none) s)) →
      (∀ r ∈ T.records, ∀ i : StationRows.Group k A.layout.rows, ∀ s ∈ Icc (-D.σ) D.σ,
        StationBandFrame (Z.space q (stationAzimuthWindow N u i.1)) N M (η N)
          (returnedGroup w S (Q.z β.val) L (D.date r i) (D.frame r i) (A.layout.group i) s)) →
      ∀ {K I V Y : Hilbert} (X : Split W.lab.equipment D.lab.equipment K)
        (U : Split K I V) (R : Split x.H V Y) (z : I.E), ‖z‖ = 1 →
      ∃ (I₁ I₂ : Hilbert) (J₁ : Split W.lab.H I₁ Y) (J₂ : Split D.lab.H I₂ Y),
        (∀ B, R.left.pull B = J₁.left.pull (W.lab.split.left.pull B)) ∧
        (∀ B, R.left.pull B = J₂.left.pull (D.lab.split.left.pull B)) ∧
        (∀ B, J₁.left.pull (W.lab.split.right.pull B) = R.right.pull (U.left.pull (X.left.pull B))) ∧
        (∀ B, J₂.left.pull (D.lab.split.right.pull B) = R.right.pull (U.left.pull (X.right.pull B))) ∧
        ∀ mask : Mask, StationOrdinaryWord R T he V₀
          (fun i s => J₁.left.pull (stationWriterCommand a F basis hx W β hL i s))
          (fun r i s => J₂.left.pull
            (∑ j, stationReaderCommand a F basis hx D β hL r.val mask (i,j) s))
          (3*W.σ) (ε N) := by
  obtain ⟨ε,hε,heps,h⟩ := stationOrdinaryProduct_kept Q w hΦ a F basis hx hb hρ hB D₀ hh
    hK hC hR hM costs hη hr hζ ht hS
  refine ⟨ε,hε,heps,?_⟩
  filter_upwards [h] with N hN
  intro k A hrows hcols L hL T Z q hq u hu he hD hhT hζT hfl hrim hbanks β hband hframe
  obtain ⟨V₀,hV,hProduct⟩ :=
    hN A hrows hcols hL T Z q hq u hu he hD hhT hζT hfl hrim hbanks β hband hframe
  refine ⟨V₀,hV,?_⟩
  intro C₅ E θ W D hw hd hpw hpd hfw hfd K₁ I V Y X U R₁ z hz
  obtain ⟨I₁,I₂,J₁,J₂,h₁,h₂,h₃,h₄,hTest⟩ :=
    hProduct W D hw hd hpw hpd hfw hfd X U R₁ z hz
  exact ⟨I₁,I₂,J₁,J₂,h₁,h₂,h₃,h₄,fun mask => (hTest mask).1⟩

end QG.Scalar.Measurements.Stations
