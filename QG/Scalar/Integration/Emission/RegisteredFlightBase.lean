import QG.Scalar.Integration.Emission.RegisteredContactReady
import QG.Scalar.Integration.ClockLines.RegisteredLineActive
import QG.Scalar.Integration.Shapes.RegisteredNativeCopies

/-! Ready contacts on the original stopped flights before installing a system. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PartnerPorts
open QG.Scalar.Records (degreeLines refiningMesh)
open scoped Classical Topology

namespace QG.Scalar.Integration.RegisteredEmission

open QG.Scalar.Microscopic
open QG.Scalar.Microscopic.PhysicalOpeningFrames (frameHaar_uniform)
open QG.Scalar.Microscopic.PhysicalStationaryOpening (DatedExitBandGap StageDesign)
open RegisteredClockBlocks (LineFlights)
open RawCopies (initialIndex)
open private meshReciprocal meshReciprocal_bounds from QG.Scalar.BlackHoles.Records.Histories.Mesh
open private eventually_rawOpeningEntry from QG.Scalar.Integration.Emission.RegisteredContactEntry
open private eventually_exitBandGap from QG.Scalar.Integration.Emission.RegisteredContactExit

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {c : Constants} {x : Realized c} {σ : Schedule}

/-- The six-pair ports use the original flight's harmonics, barrier, and rounded charge. -/
def flightPorts (P : LineFlights x σ) (t : P.Live) (L : LivePartnerLayout σ t.val)
    (k : ℕ) (D : StageDesign) :
    PartnerPorts.Data x P.H P.F (D.mesh L k) (physicalPartnerFrame frameHaar_uniform P.H) :=
  physicalPartnerPorts x P.H P.F (D.mesh L k) L.integers (by decide : (0 : ℕ) < 6)
    L.codeBound L.scales (physicalPartnerFrame frameHaar_uniform P.H) frameHaar_uniform rfl

/-- The ready contact and dated-exit band gap for one original live flight. -/
structure FlightBase (P : LineFlights x σ) (t : P.Live) (L : LivePartnerLayout σ t.val)
    (k : ℕ) (D : StageDesign) where
  base : StationaryContactData (D.mesh L k)
  allocation : Allocation (D.mesh L k)
  exterior : ExteriorFallbackMargins (D.mesh L k)
  design : StationaryPartnerDesign (flightPorts P t L k D)
  clearance : 3 * ((flightPorts P t L k D).C * bandScale t.val) +
    (7/2 : ℝ) * spacing t.val ≤ threshold t.val
  radiates : ∀ m, main (D.mesh L k) m ∨ lowRange (D.mesh L k) m →
    ∃ i, ordinaryVacuumResidual allocation P.F m i < 1
  trace : ∀ (G : StationaryContactData (D.mesh L k)) m,
    main (D.mesh L k) m ∨ lowRange (D.mesh L k) m →
      traceLaw (stationaryGates G allocation P.F) m (Real.exp (-length₂ t.val / (D.mesh L k).C))
  entryBand : mass t.val (initialIndex (D.mesh L k) P.stopped) ∈
    Icc ((D.mesh L k).x₀ * t.val.2.1) (2 * t.val.2.1)
  entryHigh : threshold t.val < mass t.val (initialIndex (D.mesh L k) P.stopped)
  separation : (D.mesh L k).C * Real.sqrt (length₂ t.val) < (D.mesh L k).x₀ * t.val.2.1
  gap : DatedExitBandGap (D.mesh L k)

/-- Each stage has a lower mesh-constant bound and a uniform late floor for each design. -/
theorem eventually_flightBase (k : ℕ) :
    ∃ Cmin : ℝ, ∀ D : StageDesign, Cmin ≤ D.C →
      ∀ᶠ j : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {σ : Schedule}
        (P : LineFlights x σ) (t : P.Live), t.val.1 = j →
        ∀ L : LivePartnerLayout σ t.val, Nonempty (FlightBase P t L k D) := by
  let ρ := (refiningMesh k).rate
  let a := meshReciprocal k
  let H := (k : ℝ) + 2
  let K := ((degreeLines k).card : ℝ)
  have hρ : 0 < ρ := (refiningMesh k).positive.2.2.2.2.2.1
  have ha : 0 < a := (meshReciprocal_bounds k).1
  have hx₀ : 0 < a / 2 := half_pos ha
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hK : 0 ≤ K := Nat.cast_nonneg _
  obtain ⟨Closs, loss⟩ := stationaryAllocation_lossAxes_uniform_largeMass ρ a (a / 2) H K 1
    hρ ha hx₀ hH hK zero_lt_one
  obtain ⟨Ctrace, trace⟩ := stationaryTrace_uniform_largeMass ρ a (a / 2) H K hρ ha hx₀ hH hK
  refine ⟨max Closs Ctrace, fun D hC => ?_⟩
  have hA : 0 ≤ D.A := by linarith only [D.A_large, Real.pi_pos]
  obtain ⟨Mloss, loss⟩ := loss D.C
  obtain ⟨Mtrace, trace⟩ := trace D.C
  obtain ⟨Mfit, fit⟩ := terminalFit_largeMass D.A D.C hA
  obtain ⟨Msep, separate⟩ := terminal_not_main_largeMass D.C (a / 2) hx₀
  let Cp := partnerPortWindowConstant 6
  let M₀ := max (max Mloss Mtrace) (max Mfit Msep)
  have hR : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [eventually_exitBandGap D.C D.A H hA, hR.eventually_ge_atTop (3 * M₀),
    eventually_rawOpeningEntry D.C (a / 2) hx₀,
    eventually_stationaryOpeningMargins D.C H Cp ρ D.C_gt_one.le hH
      (partnerPortWindowConstant_gt_one 6).le hρ] with j hExit hlarge hEntry hMargins c x σ P t ht L
  let d := D.mesh L k
  have hband : t.val.2.1 ∈ Icc (0.45 * r j) (2.1 * r j) := by
    rw [← ht]
    exact P.band t
  have hwidth : 1 ≤ d.high - d.low := by
    change 1 ≤ (k : ℝ) + 2 - meshReciprocal k
    linarith only [(meshReciprocal_bounds k).2, Nat.cast_nonneg (α := ℝ) k]
  have hr : 0 ≤ r j := by unfold r; positivity
  have hlow : r j / 3 ≤ t.val.2.1 := by linarith only [hband.1, hr]
  have hhigh : t.val.2.1 ≤ 3 * r j := by linarith only [hband.2, hr]
  have hM₀ : M₀ ≤ t.val.2.1 := by linarith only [hlarge, hlow]
  obtain ⟨hM, hlog, lossAxis⟩ := loss ((le_max_left _ _).trans ((le_max_left _ _).trans hM₀))
    d le_rfl le_rfl le_rfl le_rfl le_rfl hwidth ((le_max_left _ _).trans hC) le_rfl
  let G : StationaryContactData d :=
    ⟨L.spacingPositive, hM, fun _ => 1, fun _ => one_mem _,
      separate ((le_max_right _ _).trans ((le_max_right _ _).trans hM₀)) d le_rfl le_rfl,
      fit ((le_max_left _ _).trans ((le_max_right _ _).trans hM₀)) d le_rfl le_rfl⟩
  let allocation := stationaryAllocation (d := d) hM hlog
  obtain ⟨_, hBand, hHigh, hThreshold⟩ :=
    hEntry t.val ht hband d (P.stopped t.val) t.property.2.2.2.1 le_rfl le_rfl
  obtain ⟨hLength, hOrdinary, hLower, hUpper, hCross, hCrossUpper, E, hClearance⟩ :=
    hMargins t.val ht hlow hhigh d le_rfl le_rfl le_rfl
  have hDesign : StationaryPartnerDesign (flightPorts P t L k D) :=
    ⟨hLength, hOrdinary, hLower, hUpper, hCross, hCrossUpper,
      physicalPartnerPorts_real x P.H P.F d L.integers (by decide : (0 : ℕ) < 6)
        L.codeBound L.scales (physicalPartnerFrame frameHaar_uniform P.H) frameHaar_uniform rfl⟩
  refine ⟨⟨G, allocation, E, hDesign, hClearance, ?_, ?_, hBand, hHigh, hCross.trans_lt hThreshold,
    hExit t.val hband.1 d le_rfl le_rfl le_rfl⟩⟩
  · intro m hm
    obtain ⟨_, _, _, _, hRadiates⟩ := lossAxis m hm
    exact hRadiates P.F
  · intro G' m hm
    exact trace ((le_max_right _ _).trans ((le_max_left _ _).trans hM₀)) d
      le_rfl le_rfl le_rfl le_rfl le_rfl ((le_max_right _ _).trans hC) le_rfl
      (stationaryGates G' allocation P.F) m hm

end QG.Scalar.Integration.RegisteredEmission
