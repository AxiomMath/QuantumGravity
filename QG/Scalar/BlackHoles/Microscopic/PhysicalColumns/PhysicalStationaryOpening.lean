import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOpeningFrames
import QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalPartnerFrame
import QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalPartnerHistoryData
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalShapeDyads
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalWaveJoin
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryOpeningCrossing
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryTerminalSlots

/-! Install the selected exterior walk and the physical chart in one
canonical opening. The compressed old action and the constructed physical
history refer to that opening's Haar law and selected walk. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open QG.Canonical.BH.IdleLaw (Opening Live Table entry)
open QG.Scalar.Microscopic.PhysicalOpeningFrames (frameHaar frameHaar_uniform)
open scoped Classical Topology InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic.PhysicalStationaryOpening

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting} {d : Mesh s}

/-- The installed exterior blocks leave the entire numerical comparison
in the main and low regimes unchanged, including the conditional law. -/
theorem exterior_traceLaw_iff (G : StationaryContactData d) (A : Allocation d)
    (E : ExteriorFallbackMargins d) {m : ℕ} (hm : main d m ∨ lowRange d m) (δ : ℝ) :
    traceLaw (stationaryGatesWithExterior (F := F) G A E) m δ ↔
      traceLaw (stationaryGates G A F) m δ := by
  have h (ν : IdleLaw.Word) :=
    StationaryExterior.transition_on_used (F := F) G A E
      (show m ∈ stationaryUsed d from Or.inr (hm.imp_right Or.inl)) ν
  have hc (u : ℝ) (ν : IdleLaw.Word) :
      conditional (stationaryGatesWithExterior (F := F) G A E) m u ν =
        conditional (stationaryGates G A F) m u ν := rfl
  simp only [traceLaw, h, hc]

/-- The finite compressed old rotation and its isometric entrance into the
original initial body level. -/
structure Entrance (B : QG.Canonical.BH.System w f J F) (d : Mesh s) where
  orient : ℕ
  rotate : Mat3 → Unitary (Dits orient) (Dits orient)
  action : ∀ g h, spinFrame g → spinFrame h →
    rotate (g * h) = (rotate h).trans (rotate g)
  spin : ∀ v w, ∃ p ∈ Driven.degree ⌊r s.1 ^ 2⌋₊,
    ∀ g, spinFrame g → p g = ⟪v, rotate g w⟫_ℂ
  enter : Iso (Dits orient) (Dits (dimension d (entry d B)))

theorem Entrance.orient_le (C : Entrance B d) : C.orient ≤ dimension d (entry d B) := by
  simpa only [Dits, finrank_euclideanSpace_fin] using
    LinearMap.finrank_le_finrank_of_injective C.enter.injective

/-- Use the original old action and entry with the actual proper-frame
kernel and Haar probability. -/
def Entrance.frames (C : Entrance B d) :
    Canonical.BH.IdleLaw.Frames s C.orient (dimension d (entry d B)) :=
  PhysicalOpeningFrames.frames s C.rotate C.action C.spin C.enter

/-- The frame used by the physical partner wave on the very same Haar law. -/
def partnerFrame (B : QG.Canonical.BH.System w f J F) (s : IdleLaw.Setting) :
    PartnerFrame.Data s frameHaar :=
  physicalPartnerFrame frameHaar_uniform B.H

/-- Numerical conditions for the physical first-arrival bound. -/
structure Terminal (B : QG.Canonical.BH.System w f J F) (G : StationaryContactData d)
    (A : Allocation d) (E : ExteriorFallbackMargins d) where
  cutoff : ℕ
  K : ℝ
  p : ℝ
  cost : 1 + d.A * d.C ^ 2 / 2 ≤ K
  largeRadius : 2 ≤ r s.1
  logRadius : 1 ≤ Real.log (r s.1)
  logMass : 1 ≤ Real.log s.2.1
  compare : Real.log (r s.1) / 2 ≤ Real.log s.2.1
  retention : ((25 : ℝ) * K ^ 3) ^ 2 ≤ Real.log (r s.1)
  exponent : p + 1 ≤ Real.log (Real.log (r s.1))
  firstArrival : StationaryTerminalCutoff x B.H
    (visitStep x B.H d G.spacing_pos (stationaryGatesWithExterior (F := F) G A E))
    (entry d B) cutoff p

/-- On the live mass interval, the numerical margins for the fixed
first-zero exponent are automatic at sufficiently late dyads. -/
theorem eventually_terminalMargins_uniform (K : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
      (B : QG.Canonical.BH.System w f J F), ∀ l : Live B, l.val.1 = j →
      2 ≤ r l.val.1 ∧ 1 ≤ Real.log (r l.val.1) ∧ 1 ≤ Real.log l.val.2.1 ∧
      Real.log (r l.val.1) / 2 ≤ Real.log l.val.2.1 ∧
      ((25 : ℝ) * K ^ 3) ^ 2 ≤ Real.log (r l.val.1) ∧
      2 + 1 ≤ Real.log (Real.log (r l.val.1)) := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hlog := Real.tendsto_log_atTop.comp hr
  have hloglog := Real.tendsto_log_atTop.comp hlog
  filter_upwards [hr.eventually_ge_atTop 9, hlog.eventually_ge_atTop 2,
      hlog.eventually_ge_atTop (((25 : ℝ) * K ^ 3) ^ 2),
      hloglog.eventually_ge_atTop 3] with j hrj hlj hK hp w f J F B l hl
  have hmass := l.property.2.1.1
  change 0.45 * r l.val.1 ≤ l.val.2.1 at hmass
  rw [hl] at hmass ⊢
  have hR : 0 < r j := by linarith
  have hs : Real.sqrt (r j) ≤ r j / 3 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity, by nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hrj)]⟩
  have hM : Real.sqrt (r j) ≤ l.val.2.1 := hs.trans (by linarith)
  have hc := Real.log_le_log (Real.sqrt_pos.2 hR) hM
  rw [Real.log_sqrt hR.le] at hc
  change 2 ≤ Real.log (r j) at hlj
  exact ⟨by linarith, by linarith, by linarith, hc, hK, by norm_num at hp ⊢; exact hp⟩

/-- Terminal margins on the given physical system. -/
theorem eventually_terminalMargins (K : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ l : Live B, l.val.1 = j →
      2 ≤ r l.val.1 ∧ 1 ≤ Real.log (r l.val.1) ∧ 1 ≤ Real.log l.val.2.1 ∧
      Real.log (r l.val.1) / 2 ≤ Real.log l.val.2.1 ∧
      ((25 : ℝ) * K ^ 3) ^ 2 ≤ Real.log (r l.val.1) ∧
      2 + 1 ≤ Real.log (Real.log (r l.val.1)) :=
  (eventually_terminalMargins_uniform (x := x) K).mono fun _ h => h B

/-- A successful first-zero test on the very same selected contact
provides the exact original cutoff at sufficiently late scales. -/
theorem eventually_selectedTerminal (K : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ l : Live B, l.val.1 = j →
    ∀ (d : Mesh l.val) (G : StationaryContactData d) (A : Allocation d)
      (E : ExteriorFallbackMargins d),
      1 + d.A * d.C ^ 2 / 2 ≤ K →
      StationaryTerminalCutoff x B.H
        (visitStep x B.H d G.spacing_pos (stationaryGatesWithExterior (F := F) G A E))
        (entry d B) (entry d B + 1) 2 →
      ∃ T : Terminal B G A E, T.cutoff = entry d B + 1 := by
  filter_upwards [eventually_terminalMargins (B := B) K] with j hj l hl d G A E hcost hfirst
  obtain ⟨hR, hlog, hmass, hcompare, hret, hp⟩ := hj l hl
  exact ⟨⟨entry d B + 1, K, 2, hcost, hR, hlog, hmass, hcompare, hret, hp, hfirst⟩, rfl⟩

/-- Inputs at one live key prior to forming its canonical opening. The
walk, both exits, partner crossing, tapers and chart are constructed from
these inputs. -/
structure Inputs (B : QG.Canonical.BH.System w f J F) (s : IdleLaw.Setting) where
  d : Mesh s
  contact : StationaryContactData d
  allocation : Allocation d
  exterior : ExteriorFallbackMargins d
  entrance : Entrance B d
  frameMargin : Real.pi ^ 4 / 4 ≤ d.C
  ports : PartnerPorts.Data x B.H F d (partnerFrame B s)
  partnerDesign : StationaryPartnerDesign ports
  partnerClearance : 3 * (ports.C * PartnerPorts.bandScale s) + (7/2 : ℝ) * spacing s ≤ threshold s
  decay : ∀ m > 0, Tendsto
    (fun n : ℕ => ‖visitVacuumMatrix d (stationaryGates contact allocation F) m ^ n‖) atTop (𝓝 0)
  trace : ∀ m, main d m ∨ lowRange d m →
    traceLaw (stationaryGates contact allocation F) m (Real.exp (-length₂ s / d.C))
  thresholdGap : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1
  entryBand : mass s (entry d B) ∈ Icc (d.x₀ * s.2.1) (2 * s.2.1)
  entryHigh : threshold s < mass s (entry d B)
  packetProfile : ∀ slot j n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n (ports.packet slot j) k σ ≠ 0 →
    (∀ l, σ l = sc) ∧ PartnerCode.Profile d (ports.layout.lineList j.2) (fun l => frequency c (k l))
  terminal : Terminal B contact allocation exterior

variable {copies : ℕ} (D : PhysicalShapeDyads.Family B copies)
  (q : Fin copies) (l : D.Late) (E : Inputs B l.val.val)

/-- The canonical opening on the chosen stationary walk, with the exact
old Haar measure and original live and spent shape assignments. -/
def opening : Opening B l.val.val where
  d := E.d
  initial := entry E.d B
  starting := rfl
  gates := stationaryGatesWithExterior E.contact E.allocation E.exterior
  walk := StationaryExterior.walk E.contact E.allocation E.exterior E.decay
  trace := fun m hm => (exterior_traceLaw_iff E.contact E.allocation E.exterior hm _).2 (E.trace m hm)
  orient := E.entrance.orient
  frame := E.entrance.frames
  resolution := PhysicalOpeningFrames.resolution E.d E.entrance.rotate E.entrance.action
    E.entrance.spin E.entrance.enter E.frameMargin
  partnerFrame := partnerFrame B l.val.val
  ports := E.ports
  axes := physicalHistoryAxes E.ports
  history := stationaryPartnerHistoryData E.ports E.contact E.allocation E.exterior E.decay
  transport := StationaryExterior.data E.contact E.allocation E.partnerDesign E.exterior
    E.partnerClearance E.decay
  crossing := StationaryExterior.entry_partnerCode E.contact E.allocation E.exterior B
    E.partnerDesign E.partnerClearance E.decay E.thresholdGap E.entryBand E.entryHigh E.packetProfile
  join := openingWaveCombine x B.H l.val.val
  joinAmplitude := fun b _ _ hf hg => openingWaveCombine_amplitude x B.H l.val.val b hf hg
  working := fun _ => openingWaveCombine_working x B.H l.val.val
  packed := D.packed q l
  image := PhysicalPolygonMirror.shape
  polygonChart := D.chart frameHaar_uniform q l
  polygonShapes := D.shapes frameHaar_uniform q l
  radial := openingAge l.val.val (B.clock.s.h l.val.val.1)
  guard := openingAge_guard l.val.val ((B.clock.s.slow B.clock.s.h (by simp)).2.2 l.val.val.1)
  turn := openingTurn
  shape := openingTurn_shape
  χ := openingRamp
  ramp := openingRamp_shape
  noSlots := E.terminal.cutoff + terminalExtraSlots (r l.val.val.1)
  terminal := stationaryExterior_opening_terminal x B.H E.contact E.allocation F E.exterior E.decay
    E.terminal.cost E.terminal.largeRadius E.terminal.logRadius E.terminal.logMass E.terminal.compare
    E.terminal.retention E.terminal.exponent E.terminal.firstArrival

section Table

variable (hfloor : D.floor ≤ B.clock.s.floor)

private def late (l : Live B) : D.Late :=
  ⟨l, hfloor.trans l.property.1.1⟩

/-- One choice of opening inputs at every live key, with a fixed chart
copy. The quantitative conditions use the same chosen inputs throughout. -/
structure Family (B : QG.Canonical.BH.System w f J F) where
  copies : ℕ
  charts : PhysicalShapeDyads.Family B copies
  copy : Fin copies
  floor : charts.floor ≤ B.clock.s.floor
  atKey : ∀ l : Live B, Inputs B l.val
  codes : Pairwise fun l k => PartnerCode.Distinct (atKey l).ports (atKey k).ports
  size : ∃ C : ℝ, ∃ pairs : ℕ, ∀ l, (atKey l).ports.C ≤ C ∧ (atKey l).ports.pairs = pairs
  physical : ∀ a > (0 : ℝ), ∀ n : ℕ, ∀ᶠ j in atTop, ∀ l : Live B, l.val.1 = j →
    let E := atKey l
    (∀ m, PartnerPorts.crosses l.val m → 1 - E.ports.transmission m ≤ r j ^ (-a)) ∧
    PartnerComparison.Close
      (StationaryExterior.data E.contact E.allocation E.partnerDesign E.exterior E.partnerClearance E.decay)
      (entry E.d B) openingTurn (r j ^ n) (r j ^ (-a))
  dense : ∀ i, ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ l : Live B, l.val.1 = j →
    let d := (atKey l).d
    i ∈ d.list ∧ d.low ≤ ε ∧ 1 / ε ≤ d.high ∧ 0 < d.x₀ ∧ d.x₀ ≤ ε ∧
      d.ε ≤ ε ∧ 4 * Real.pi - d.rate ≤ ε
  cutoff : ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ l : Live B, l.val.1 = j →
    ((atKey l).terminal.cutoff : ℝ) ≤ r j ^ (2 + ε)
  degree : ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ l : Live B, l.val.1 = j →
    ∀ i ∈ (atKey l).d.list, i.degree ≤ r j ^ ε

/-- Assemble the table. The uniform Haar bound has a fixed constant,
the orientation count follows from injectivity of the entrance, and the
physical taper and extra terminal slots preserve the required bounds. -/
def Family.table (A : Family B) : Table B where
  atKey l := opening A.charts A.copy (late A.charts A.floor l) (A.atKey l)
  resolution := ⟨Real.pi ^ 4 / 4, by positivity, fun l =>
    openingOrientationKernel_resolution frameHaar_uniform l.val⟩
  codes := A.codes
  size := A.size
  physical := A.physical
  dense := A.dense
  bounds := by
    intro n ε hε
    filter_upwards [terminalSlots_eventually_le (fun l : Live B => l.val.1)
        (fun l => (A.atKey l).terminal.cutoff) A.cutoff ε hε,
      openingFrequency_deriv_eventually n hε, openingFrequency_support_eventually hε,
      A.degree ε hε] with j hslots hderiv hsupport hdegree l hl
    exact ⟨hslots l hl, (A.atKey l).entrance.orient_le, hderiv l.val hl, hsupport l.val hl, hdegree l hl⟩

theorem Family.readsTT (A : Family B) (l : Live B) :
    PhysicalPolygonOccupationScreen.ReadsTT ((A.table.atKey l).polygonChart) :=
  A.charts.readsTT frameHaar_uniform A.copy (late A.charts A.floor l)

theorem Family.scalarClockBand (A : Family B) (l : Live B) :
    PhysicalPolygonOccupationScreen.ScalarClockBand ((A.table.atKey l).polygonChart) :=
  A.charts.scalarClockBand frameHaar_uniform A.copy (late A.charts A.floor l)

end Table

end QG.Scalar.Microscopic.PhysicalStationaryOpening
