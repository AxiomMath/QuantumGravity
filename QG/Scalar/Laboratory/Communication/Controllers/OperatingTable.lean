import QG.Scalar.Laboratory.Communication.Controllers.ControllerCosts
import QG.Scalar.Laboratory.Communication.WorkingSpace.CorrectedTable
import QG.Scalar.Laboratory.Communication.Controllers.PlacedBand
import QG.Scalar.Laboratory.Communication.Controllers.IncidentStock
import QG.Scalar.Laboratory.Communication.Offers.PositionBudget
import QG.Scalar.Fields.Returns.Closing.RareReturnKickPower

/-! The announced controller on a single covered placement. The same corrected
low frame and state family supply the two timetables and all supplementary offers. -/

noncomputable section
open Filter
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel Boson Recognition Canonical.InstalledSupply Canonical.Timing
open ScalarModel.Lab (Program Labels projection installedStock demodulated)
open private Fields.fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {c : Constants} {x : Realized c} {w₀ w : Field x} {k m r j : ℕ}
  {E₀ : Equipment w₀ 1 (linkCount k)} {install₀ : Program → State x.H}
  {F₀ : Canonical.Spares.Frame E₀.D m} {M ρ κ δ R η : ℝ}
  {P : UnitTable E₀ install₀ F₀ (tolerance k) M ρ κ δ}

/-- Retain the exact scaled and corrected axes, installed states, trajectory,
operational costs and incident tests for use on every guarded date. -/
structure OperatingTable (E : Equipment w (physicalS j) (linkCount k))
    (U : StockBand E.modes j (tolerance k))
    (K : UnitController E₀ install₀ F₀ P R η U.r)
    (e : ℕ ≃ Occupations (StageIndex (linkCount k)) m U.r) where
  ordinary : E.D = ScaledSpares.stageOrdinary E₀ E
  installed : U.D = E.D
  triangle : U.B = QG.Scalar.Laboratory.LabTriangle.triangle
  bank : U.modes = ScaledBank.bank E₀.B (PresetScale.unit_fock E₀) E.hS K.bank
  drive : U.d = carry (E₀.B.scaling (physicalS j)) K.d
  F : Canonical.Spares.Frame U.D m
  q : F.q = dilate (physicalS j) ∘ F₀.q
  p : F.p = dilate (physicalS j) ∘ F₀.p
  disjoint : Canonical.Spares.disjointClock F U.modes
  Z : Frame U F (graphOrder k)
  cutoff : Z.χ = QG.Scalar.Laboratory.lowCutoff x
  clock : Z.clock = clockAmp U.modes
  correctedQ : Z.q = dilate (physicalS j) ∘ referenceQ x (physicalS j) F₀.q
  correctedP : Z.p = dilate (physicalS j) ∘ referenceP x (physicalS j) F₀.q F₀.p
  state : Preset → State x.H
  preset : ∀ s, InstalledPreset E K e Z state s
  costs : ∀ s, ProgrammeCosts U (graphOrder k) E.ordinaryRows (state s) (K.scaledPulse e j s)
  stock : ∀ s, installedStock x j (state s) (tolerance k)
  demod : ∀ s, demodulated U.labels U.E (state s) (K.scaledPulse e j s) (tolerance k)
  position : PositionBudget U η

variable (K : UnitController E₀ install₀ F₀ P R η r)
  (e : ℕ ≃ Occupations (StageIndex (linkCount k)) m r)

/-- Equipment and its exact request are fixed before the projection. -/
def UnitController.Placeable (w : Field x) {f : Factors x} (hA : Assigned x f)
    (b : Budget k) (j : ℕ) : Prop :=
  ∃ (E : Equipment w (physicalS j) (linkCount k)) (hj : 2 ≤ j)
    (hc : ‖carry (E₀.B.scaling (physicalS j)) K.d‖ ≤ physicalS j),
    E.a = E₀.a ∧ E.B = E₀.B ∧ E.b = E₀.b ∧
    E.D = ScaledSpares.stageOrdinary E₀ E ∧
    ∀ (labels : Labels x j) (cut : Op x.H) (support : projection labels cut)
      (fixed : ∀ v, QG.Scalar.Integration.registeredLateProduct f (cut v) = cut v)
      (fit : (K.request E b labels hj hc e).PriorFit c x.F.energy (QG.Scalar.Integration.registeredPrincipalProduct f) cut),
      (K.request E b labels hj hc e).Covers cut →
      Nonempty (OperatingTable E (K.placedBand E b labels hj hc e cut support hA fixed fit) K e)

/-- Width before scale, equipment before placement. Both fitted programmes
and all adjoint returns use the one projection satisfying the prior fit. -/
theorem UnitController.eventually_placed (H : SparePlan x (linkCount k))
    {F₀ : Canonical.Spares.Frame E₀.D H.m}
    {P : UnitTable E₀ install₀ F₀ (tolerance k) M ρ κ δ}
    (K : UnitController E₀ install₀ F₀ P R η r)
    (e : ℕ ≃ Occupations (StageIndex (linkCount k)) H.m r)
    (hFq : F₀.q = H.Q.q) (hFp : F₀.p = H.Q.p)
    (hUses : ∀ s, uses (P s).circle (StageParity.drive E₀.D 1))
    (w : Field x) (hOrders : QG.Scalar.Integration.RegisteredCutOrders x) {f : Factors x} (hA : Assigned x f)
    (hη : 2 * η ^ 2 < tolerance k ^ 2) :
    ∃ ξ₀ > (0 : ℝ), ∀ b : Budget k, b.width ≤ ξ₀ →
      ∀ᶠ j : ℕ in atTop, K.Placeable e w hA b j := by
  obtain ⟨ξ₀,hξ₀,hPosition⟩ := K.positionBudget hη
  refine ⟨ξ₀,hξ₀,fun b hb => ?_⟩
  have ho : x.o = E₀.B.vac := by
    change x.C.D.S.vacuum = E₀.B.vac
    rw [x.Q.vacuum, E₀.hx]
    rfl
  have hJ : x.J E₀.B.vac = x.o := ho ▸ Fields.fieldMap_preserves_vacuum hA
  obtain ⟨C,_,hSupply⟩ := QG.Scalar.Laboratory.normalizedPacketSupply x
  have hξ : ∀ᶠ j : ℕ in atTop, (j : ℝ)⁻¹ ≤ b.width :=
    b.eventually_ready.mono fun _ hj => hj.2.1
  obtain ⟨hConfined,hPacket⟩ := hSupply (fun _ => b.width) (fun _ => b.pos) hξ
  have hCosts := K.eventually_costs e w hOrders hJ b.packet (hConfined 0) (graphOrder k)
  filter_upwards [K.eventually_scaledDrive_norm, b.eventually_ready, hPacket,
    H.eventually_correctedReady w b E₀.a E₀.B E₀.b E₀.hx, hCosts,
    eventually_incident_tests (w := w) k] with j hc hBudget hPackets hReady hCost hIncident
  obtain ⟨E',ha,hB,hb'⟩ := Equipment.exists_at w E₀.a E₀.B E₀.b E₀.hx E₀.hn
    (QG.Scalar.Laboratory.physicalS_pos_score j)
  let E := { E' with D := ScaledSpares.stageOrdinary E₀ E' }
  have hD : E.D = ScaledSpares.stageOrdinary E₀ E := rfl
  have hj := hBudget.1
  refine ⟨E,hj,hc,ha,hB,hb',hD,?_⟩
  intro labels cut support fixed fit hCover
  let U := K.placedBand E b labels hj hc e cut support hA fixed fit
  obtain ⟨F,hq,hp,hDisc,Z,hχ,hClock,hZq,hZp,state,hState⟩ :=
    UnitController.exists_correctedTable H E U K b hFq hFp hD rfl e hJ rfl rfl rfl rfl hUses hReady
  have hCost' (s : Preset) : ProgrammeCosts U (graphOrder k) E.ordinaryRows
      (state s) (K.scaledPulse e j s) :=
    hCost E U hD rfl rfl rfl hj hc hCover Z hZq hZp s (state s) (hState s).2
  have hInitial (s : Preset) := hIncident U (fun i p hp => ((hPackets.1 i).2.2 p hp).2.2)
    (le_refl (-physicalS j)) ((hCost' s).before _ (by linarith [E.hS]))
  exact ⟨⟨hD, rfl, rfl, rfl, rfl, F, hq, hp, hDisc, Z, hχ, hClock, hZq, hZp,
    state, fun s => (hState s).1, hCost', fun s => (hInitial s).1, fun s => (hInitial s).2,
    hPosition b.width b.pos hb U rfl rfl⟩⟩

end QG.Scalar.Measurements.Laboratory
