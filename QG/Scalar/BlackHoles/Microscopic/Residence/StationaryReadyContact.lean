import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerPortsAssembly
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryLossAxes
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryReadySelection
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryDesignDiagonal

/-! Physical ports and stationary contact data before selecting the
occupied entrance mixer. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open QG.Canonical.PartnerPorts
open scoped Classical ComplexConjugate Matrix Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Microscopic.PhysicalStationaryOpening

open QG.Canonical.BH.IdleLaw (Live entry)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {s : IdleLaw.Setting} {d : Mesh s}

/-- The six-pair ports at the literal reserve price on the opening's
Haar frame. -/
def openingPorts (B : QG.Canonical.BH.System w f J F)
    (L : LivePartnerLayout B.clock.s s) (hprice : L.price = d.partner) :
    PartnerPorts.Data x B.H F d (partnerFrame B s) :=
  physicalPartnerPorts x B.H F d L.integers (by decide : (0 : ℕ) < 6) L.codeBound L.scales
    (partnerFrame B s) PhysicalOpeningFrames.frameHaar_uniform hprice

theorem openingPorts_layout (L : LivePartnerLayout B.clock.s s) (hprice : L.price = d.partner) :
    let P := openingPorts B L hprice
    P.topLine = L.layout.topLine ∧ P.layout.code = L.layout.code ∧
      P.layout.lineList = L.layout.lineList :=
  ⟨rfl, rfl, rfl⟩

/-- The preselection contact supplies the exact allocation, exterior
completion, and original physical ports. Its trace estimate is uniform
over the contact installed after the draw. -/
structure ReadyContact (B : QG.Canonical.BH.System w f J F)
    (d : Mesh s) (L : LivePartnerLayout B.clock.s s) (hprice : L.price = d.partner) where
  base : StationaryContactData d
  allocation : Allocation d
  exterior : ExteriorFallbackMargins d
  design : StationaryPartnerDesign (openingPorts B L hprice)
  clearance : 3 * ((openingPorts B L hprice).C * bandScale s) +
    (7/2 : ℝ) * spacing s ≤ threshold s
  radiates : ∀ m, main d m ∨ lowRange d m → ∃ i, ordinaryVacuumResidual allocation F m i < 1
  trace : ∀ (G : StationaryContactData d) m, main d m ∨ lowRange d m →
    traceLaw (stationaryGates G allocation F) m (Real.exp (-length₂ s / d.C))
  entryBand : mass s (entry d B) ∈ Icc (d.x₀ * s.2.1) (2 * s.2.1)
  entryHigh : threshold s < mass s (entry d B)
  separation : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1

/-- Install the actual ports, comparison and transmitted tables at the
chosen mixer and terminal. The occupation input retains the same
entrance and original physical price. -/
def ReadyContact.selectedInputs {L : LivePartnerLayout B.clock.s s} {hprice : L.price = d.partner}
    (A : ReadyContact B d L hprice) (C : Entrance B d) (hframe : Real.pi ^ 4 / 4 ≤ d.C)
    (G : StationaryContactData d)
    (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
      ‖visitVacuumMatrix d (stationaryGates G A.allocation F) m ^ n‖) atTop (𝓝 0))
    (T : Terminal B G A.allocation A.exterior) : Inputs B s where
  d := d
  contact := G
  allocation := A.allocation
  exterior := A.exterior
  entrance := C
  frameMargin := hframe
  ports := openingPorts B L hprice
  partnerDesign := A.design
  partnerClearance := A.clearance
  decay := decay
  trace := A.trace G
  thresholdGap := A.separation
  entryBand := A.entryBand
  entryHigh := A.entryHigh
  packetProfile := physicalPartnerPorts_profile x B.H F d L.integers (by decide : (0 : ℕ) < 6)
    L.codeBound L.scales (partnerFrame B s) PhysicalOpeningFrames.frameHaar_uniform hprice
  terminal := T

/-- At a fixed stage one lower margin on the mesh constant pays for
both radiation and the stationary trace. Above a common dyad threshold
the default contact, exterior margins, finite terminal word fit and
physical partner ports exist for each live key with the original
rounded reserve price. -/
theorem eventually_readyContact_uniform
    (ρ a x₀ Hmax K width Amax : ℝ)
    (hρ : 0 < ρ) (ha : 0 < a) (hx₀ : 0 < x₀) (hH : 0 ≤ Hmax)
    (hK : 0 ≤ K) (hwidth : 0 < width) (hA : 0 ≤ Amax) :
    ∃ C₀ : ℝ, ∀ Cmax : ℝ, 1 ≤ Cmax →
      ∀ᶠ j : ℕ in atTop, ∀ {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
        (B : QG.Canonical.BH.System w f J F), ∀ l : Live B, l.val.1 = j →
        ∀ d : Mesh l.val, ρ ≤ d.rate → a ≤ d.low → x₀ ≤ d.x₀ → d.high ≤ Hmax →
          (d.list.card : ℝ) ≤ K → width ≤ d.high - d.low →
          C₀ ≤ d.C → d.C ≤ Cmax → d.A ≤ Amax →
          ∀ (L : LivePartnerLayout B.clock.s l.val) (hprice : L.price = d.partner),
            Nonempty (ReadyContact B d L hprice) := by
  obtain ⟨Closs, loss⟩ := stationaryAllocation_lossAxes_uniform_largeMass ρ a x₀ Hmax K width
    hρ ha hx₀ hH hK hwidth
  obtain ⟨Ctrace, trace⟩ := stationaryTrace_uniform_largeMass ρ a x₀ Hmax K hρ ha hx₀ hH hK
  refine ⟨max Closs Ctrace, fun Cmax hCmax => ?_⟩
  obtain ⟨Mloss, loss⟩ := loss Cmax
  obtain ⟨Mtrace, trace⟩ := trace Cmax
  obtain ⟨Mfit, fit⟩ := terminalFit_largeMass Amax Cmax hA
  obtain ⟨Msep, separate⟩ := terminal_not_main_largeMass Cmax x₀ hx₀
  let Cp := partnerPortWindowConstant 6
  let M₀ := max (max Mloss Mtrace) (max Mfit Msep)
  have hR : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hR.eventually_ge_atTop (3 * M₀),
    eventually_stationaryOpeningEntry_uniform (x := x) Cmax x₀ hx₀,
    eventually_stationaryOpeningMargins Cmax Hmax Cp ρ hCmax hH (partnerPortWindowConstant_gt_one 6).le hρ]
    with j hlarge hEntry hMargins w f J F B l hl d hr hlo hx hhi hcard hwide hCl hCu hAu L hprice
  have hlow : r j / 3 ≤ l.val.2.1 := by
    rw [← hl]
    linarith only [l.property.2.1.1, show 0 ≤ r l.val.1 by unfold r; positivity]
  have hhigh : l.val.2.1 ≤ 3 * r j := by
    rw [← hl]
    linarith only [l.property.2.1.2, show 0 ≤ r l.val.1 by unfold r; positivity]
  have hM₀ : M₀ ≤ l.val.2.1 := by linarith only [hlarge, hlow]
  obtain ⟨hM, hlog, lossAxis⟩ := loss ((le_max_left _ _).trans ((le_max_left _ _).trans hM₀))
    d hr hlo hx hhi hcard hwide ((le_max_left _ _).trans hCl) hCu
  let G : StationaryContactData d :=
    ⟨L.spacingPositive, hM, fun _ => 1, fun _ => one_mem _,
      separate ((le_max_right _ _).trans ((le_max_right _ _).trans hM₀)) d hCu hx,
      fit ((le_max_left _ _).trans ((le_max_right _ _).trans hM₀)) d hAu hCu⟩
  let A := stationaryAllocation (d := d) hM hlog
  obtain ⟨_, hBand, hHigh, hThreshold⟩ := hEntry B l hl d hCu hx
  obtain ⟨hLength, hOrdinary, hLower, hUpper, hCross, hCrossUpper, E, hClearance⟩ :=
    hMargins l.val hl hlow hhigh d hCu hhi hr
  have hDesign : StationaryPartnerDesign (openingPorts B L hprice) :=
    ⟨hLength, hOrdinary, hLower, hUpper, hCross, hCrossUpper,
      physicalPartnerPorts_real x B.H F d L.integers (by decide : (0 : ℕ) < 6)
        L.codeBound L.scales (partnerFrame B l.val) PhysicalOpeningFrames.frameHaar_uniform hprice⟩
  refine ⟨⟨G, A, E, hDesign, hClearance, ?_, ?_, hBand, hHigh, hCross.trans_lt hThreshold⟩⟩
  · intro m hm
    obtain ⟨_, _, _, _, hRadiates⟩ := lossAxis m hm
    exact hRadiates F
  · intro G' m hm
    exact trace ((le_max_right _ _).trans ((le_max_left _ _).trans hM₀)) d hr hlo hx hhi hcard
      ((le_max_right _ _).trans hCl) hCu (stationaryGates G' A F) m hm

/-- Contact readiness specialized to the given field and system. -/
theorem eventually_readyContact
    (ρ a x₀ Hmax K width Amax : ℝ)
    (hρ : 0 < ρ) (ha : 0 < a) (hx₀ : 0 < x₀) (hH : 0 ≤ Hmax)
    (hK : 0 ≤ K) (hwidth : 0 < width) (hA : 0 ≤ Amax) :
    ∃ C₀ : ℝ, ∀ Cmax : ℝ, 1 ≤ Cmax →
      ∀ᶠ j : ℕ in atTop, ∀ l : Live B, l.val.1 = j →
        ∀ d : Mesh l.val, ρ ≤ d.rate → a ≤ d.low → x₀ ≤ d.x₀ → d.high ≤ Hmax →
          (d.list.card : ℝ) ≤ K → width ≤ d.high - d.low →
          C₀ ≤ d.C → d.C ≤ Cmax → d.A ≤ Amax →
          ∀ (L : LivePartnerLayout B.clock.s l.val) (hprice : L.price = d.partner),
            Nonempty (ReadyContact B d L hprice) := by
  obtain ⟨C₀, h⟩ := eventually_readyContact_uniform (x := x) ρ a x₀ Hmax K width Amax
    hρ ha hx₀ hH hK hwidth hA
  exact ⟨C₀, fun Cmax hCmax => (h Cmax hCmax).mono fun _ hj => hj B⟩

end QG.Scalar.Microscopic.PhysicalStationaryOpening
