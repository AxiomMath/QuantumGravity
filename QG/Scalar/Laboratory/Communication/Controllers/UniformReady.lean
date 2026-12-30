import QG.Scalar.Laboratory.Communication.Controllers.UniformCharge
import QG.Scalar.Laboratory.Communication.Controllers.UniformOpeningCosts
import QG.Scalar.Laboratory.Communication.Controllers.UniformMonitor
import QG.Scalar.Laboratory.Communication.Controllers.UniformFrameReady
import QG.Scalar.Laboratory.Communication.Controllers.MonitoredTable
import QG.Scalar.Laboratory.Communication.Controllers.RetainDesign

/-! Assemble the preannounced programme at the later registration.
Only the two signed wait prices and the residual graph are used here. -/

noncomputable section
open Filter
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Recognition Canonical.InstalledSupply Canonical.Timing
open ScalarModel.Lab (Envelopes)
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4096

variable {c : Constants} {k j : ℕ}

/-- Assignment is inherited on the smaller chart, at every registration. -/
theorem Registration.assigned (r : Registration c) : Assigned r.x r.factors :=
  (r.F.finalLaws.registeredAssignment r.p r.o
    (QG.Scalar.Integration.registeredFactors r.F r.p r.o) rfl rfl).1.2.2

private theorem Registration.presentation (r : Registration c) (A : StageDesign (baseField c) k)
    {E : Envelopes} {s : Preset} {σ : State r.x.H}
    (h : (r.design A).K.Presented (r.design A).encoding r.field j E s σ) :
    A.Presents r j E s σ := by
  have hψ : ((r.design A).P s).circle.ψ = (A.P s).circle.ψ := rfl
  have hMeans : PresetTable.means (r.design A).E (fun _ => QG.Scalar.Laboratory.labSpareVacuumReset (r.design A).F) =
      PresetTable.means A.E (fun _ => QG.Scalar.Laboratory.labSpareVacuumReset A.F) := r.means A
  intro T hT
  obtain ⟨D,hD,hState⟩ := h T hT
  refine ⟨D,hD,?_⟩
  simpa only [Circle.weight, Circle.initial, hψ, hMeans] using! hState

private theorem Registration.ground (r : Registration c) (A : StageDesign (baseField c) k) :
    r.x.J A.E.B.vac = r.x.o := by
  have hVac := Canonical.BH.assignedCutGround r.assigned
  have hF := PresetScale.unit_fock (r.equipment A.E)
  exact (r.x.J.symm_apply_eq.mp (hVac.trans (congrArg (fun F => F.o) hF))).symm

/-- At fixed width the displacement, compact flight, clock and opening
tests have a common tail. Every priced continuation passes them on its
own installed frame, with the original enumeration of presets. -/
theorem StageDesign.uniform_ready (A : StageDesign (baseField c) k)
    (hS : A.E.B = completedSectors) (K p l : ℝ) (hp : 0 ≤ p) (hl : 0 ≤ l) :
    ∃ ξ > (0 : ℝ), ∀ b : Budget k, b.width ≤ ξ →
      ∃ (radius : ℝ) (bound : ℕ), ∀ᶠ j in atTop, ∀ r : Registration c,
        WaitBound r.x A.E.B j (2 * graphOrder k) p →
        WaitBound r.x A.E.B j (openingDepth (linkCount k) (meterDepth (StageIndex (linkCount k))) p) l →
        ∀ {m : ℕ}, m ≤ graphOrder k → ChargeResidualBound r.x m K →
          (r.design A).K.Ready (r.design A).encoding r.field r.assigned
            { b with radius := radius, dimension := bound } j := by
  have hJ : (base c).J A.E.B.vac = (base c).o := by rw [hS]; rfl
  obtain ⟨ξ,hξ,hCharge⟩ := A.uniform_charge K
  refine ⟨ξ, hξ, fun b hb => ?_⟩
  obtain ⟨radius, bound, hMonitor⟩ := A.uniform_monitored b p hp
  let b' := { b with radius := radius, dimension := bound }
  obtain ⟨_, _, hSupply⟩ := QG.Scalar.Laboratory.normalizedPacketSupply (base c)
  have hξ' : ∀ᶠ j : ℕ in atTop, (j : ℝ)⁻¹ ≤ b'.width :=
    b'.eventually_ready.mono fun _ h => h.2.1
  obtain ⟨_, hPacket⟩ := hSupply (fun _ => b'.width) (fun _ => b'.pos) hξ'
  refine ⟨radius, bound, ?_⟩
  filter_upwards [A.K.eventually_scaledDrive_norm, b'.eventually_ready, hPacket,
    A.uniform_correctedReady b', A.uniform_costs hJ b' p l hp hl,
    uniform_incident_tests k, hMonitor, hCharge b' hb]
    with j hc hBudget hPackets hReady hCost hIncident hFlight hPrice
  intro r hWait hOpen m hm hResidual
  let D := r.design A
  have hCharged := hPrice r hm hResidual
  refine D.K.ready_of_monitored D.encoding ?_ ?_ (hFlight r hWait)
  · obtain ⟨E',ha,hB,hb'⟩ := Equipment.exists_at r.field D.E.a D.E.B D.E.b D.E.hx D.E.hn
      (QG.Scalar.Laboratory.physicalS_pos_score j)
    let E := { E' with D := ScaledSpares.stageOrdinary D.E E' }
    have hD : E.D = ScaledSpares.stageOrdinary D.E E := rfl
    have hj := hBudget.1
    refine ⟨E,hj,hc,ha,hB,hb',hD,?_⟩
    intro labels cut support fixed fit hCover
    let U := D.K.placedBand E b' labels hj hc D.encoding cut support r.assigned fixed fit
    obtain ⟨F,hq,hp',hDisc,Z,hχ,hClock,hZq,hZp,state,hState⟩ :=
      UnitController.exists_correctedTable D.H E U D.K b' D.hq D.hp hD rfl D.encoding
        (r.ground A) rfl rfl rfl rfl D.use (hReady r)
    have hCost' (s : Preset) : ProgrammeCosts U (graphOrder k) E.ordinaryRows
        (state s) (D.K.scaledPulse D.encoding j s) :=
      hCost r hWait hOpen E U hD rfl rfl rfl hj hc hCover Z hZq hZp s (state s)
        (r.presentation A (hState s).2)
    have hInitial (s : Preset) := hIncident U (fun i p hp => ((hPackets.1 i).2.2 p hp).2.2)
      (le_refl (-physicalS j)) ((hCost' s).before _ (by linarith [E.hS]))
    exact ⟨⟨hD, rfl, rfl, rfl, rfl, F, hq, hp', hDisc, Z, hχ, hClock, hZq, hZp,
      state, fun s => (hState s).1, hCost', fun s => (hInitial s).1, fun s => (hInitial s).2,
      (hCharged E U hD rfl rfl rfl r.assigned).1⟩⟩
  · intro E U hD hTriangle hPacket hDrive
    exact (hCharged E U hD hTriangle hPacket hDrive r.assigned).2

end QG.Scalar.Measurements.Laboratory
