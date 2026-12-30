import QG.Scalar.Laboratory.Communication.Controllers.ControllerCosts
import QG.Scalar.Laboratory.Communication.Controllers.UniformOpening
import QG.Scalar.Laboratory.Communication.Controllers.UniformRowDifference
import QG.Scalar.Laboratory.Communication.Controllers.UniformFlight
import QG.Scalar.Laboratory.Communication.Controllers.UniformEntrance

/-! Common signed programme costs for each admissible registered installation. -/

noncomputable section

open Filter Set
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Recognition Canonical.InstalledSupply Canonical.Timing
open ScalarModel.Lab (confined)
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- Choose the dyad threshold from the elementary design and the two
wait orders, then give all signed costs on the registered stock. -/
theorem StageDesign.uniform_costs {c : Constants} {k : ℕ} (A : StageDesign (baseField c) k)
    (hJ : (base c).J A.E.B.vac = (base c).o) (b : Budget k) (p l : ℝ) (hp : 0 ≤ p) (hl : 0 ≤ l) :
    let q := graphOrder k
    ∀ᶠ j : ℕ in atTop, ∀ r : Registration c,
      WaitBound r.x A.E.B j (2*q) p →
      WaitBound r.x A.E.B j (openingDepth (linkCount k) (meterDepth (StageIndex (linkCount k))) p) l →
      ∀ (E : Equipment r.field (physicalS j) (linkCount k)) (U : StockBand E.modes j (tolerance k)),
        E.D = ScaledSpares.stageOrdinary (r.equipment A.E) E →
        U.B = QG.Scalar.Laboratory.LabTriangle.triangle → U.E = b.packet →
        U.d = carry (A.E.B.scaling (physicalS j)) A.K.d →
        ∀ (hj : 2 ≤ j) (hc : ‖U.d‖ ≤ physicalS j),
          (E.request U.labels hj U.E U.d U.symmetry.1 hc (A.K.scaledPulse A.encoding j)).Covers U.P →
          ∀ {F : Canonical.Spares.Frame U.D A.H.m} {order : ℕ} (Z : Frame U F order),
          Z.q = dilate (physicalS j) ∘ referenceQ r.x (physicalS j) A.F.q →
          Z.p = dilate (physicalS j) ∘ referenceP r.x (physicalS j) A.F.q A.F.p →
          ∀ (s : Preset) (σ : State r.x.H), A.Presents r j U.E s σ →
            ProgrammeCosts U q E.ordinaryRows σ (A.K.scaledPulse A.encoding j s) := by
  dsimp only
  let _ : Finite Preset := Fields.preset_finite
  let q := graphOrder k
  let m := meterDepth (StageIndex (linkCount k))
  have hF := PresetScale.unit_fock A.E
  obtain ⟨C, _, hPacket⟩ := QG.Scalar.Laboratory.packetEnvelopes_confined
  have hConfined : confined b.packet C := hPacket b.width b.pos
  have hRows₀ := Equipment.ordinary_orders (j := 0) A.E
  have hFlight (D : ℕ) := uniform_scaledFrames (I := Preset) hF A.K.conjugate hRows₀
    (A.K.pulse_orders A.encoding) b.packet hConfined q D p hp
  obtain ⟨d, hGraphs⟩ := uniform_openingGraphs A.E m p l
  obtain ⟨D, hEntry⟩ := A.uniform_entrance hJ (max l p) (hl.trans (le_max_left _ _))
  let N := comparisonOrder q (D+d+1)+3
  obtain ⟨α, hα, hTests⟩ := uniform_programmeDifferences A.E A.F
  obtain ⟨j₀, h₀⟩ := exists_nat_ge ‖A.K.d‖
  have hUnit := eventually_unitFlight (baseField c) hF A.K.conjugate hRows₀ (A.K.pulse_orders A.encoding) m
  have hRows := uniform_row_departures (I := Preset) m q (D+d) p hα
  filter_upwards [eventually_ge_atTop j₀, hFlight (D+d), hFlight (N+15),
    hEntry (N+11), hGraphs, hTests, hUnit, eventually_separatedBands (base c),
    eventually_flightPrice (w := baseField c) (N+8), hRows]
    with j hj₀ hRule hList hEntrance hPrices hTest hUnits hBand hPre hRow
  intro r hWait hWaitOpening E U hD hB hA hd hj hc hCovers F order Z hq hp' s σ hσ
  let τ := A.K.scaledPulse A.encoding j
  have hj₁ : 1 ≤ j := by omega
  have hDrive : ‖U.d‖ ≤ (j : ℝ) := by
    rw [hd]
    exact (carryBound _ _).trans (h₀.trans (Nat.cast_le.mpr hj₀))
  have hRowsScale : carry (A.E.B.scaling (physicalS j)) '' (Equipment.ordinaryRows (j := 0) A.E) =
      E.ordinaryRows :=
    (congrArg (Set.image (carry (A.E.B.scaling (physicalS j))))
      (r.rows A.E (r.equipment A.E) rfl rfl)).trans
      (ScaledList.ordinaryRows_scale (r.equipment A.E) E hD)
  obtain ⟨hFlightj, hFrames⟩ := hRule r hWait U hB hA hd (hj := hj) (hs := U.symmetry.1) (hc := hc)
    (hW := E.ordinaryRows_compact) (A.K.scaledPulse_vec A.encoding j) hRowsScale E.ordinaryRows_norm hCovers
  have hLong := (hList r hWait U hB hA hd (hj := hj) (hs := U.symmetry.1) (hc := hc)
    (hW := E.ordinaryRows_compact) (A.K.scaledPulse_vec A.encoding j) hRowsScale E.ordinaryRows_norm hCovers).2
  have hCover : CoveredFrames U (N+15) τ E.ordinaryRows :=
    hLong.lower hj₁ (by unfold comparisonOrder; omega)
  obtain ⟨hGraph, hIn⟩ := hEntrance r E U Z hCover s σ hσ
  obtain ⟨G, hG⟩ := QG.Scalar.Laboratory.labWorkingGauge_exists E.a E.B E.b E.hx E.modes
  refine hFrames.programmeCosts hFlightj hG s ⟨?_, hIn.lower hj₁ (show N ≤ N+11 by omega)⟩ ?_
  · exact (hGraph.lower (le_max_right _ _)).enlarge
      (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ (by exact_mod_cast hj₁) (Nat.le_add_right D d)))
  intro t ht Q hQ
  obtain ⟨T, hT⟩ := exists_bandReader (x := r.x) A.E.B (r.fock.trans hF) hBand
  have hPre' := preOpening_of_price (I := Preset) (N+8) hj U hB (hPre (r.baseFlightBand U) hB hDrive)
    (hCover.lower hj₁ (show N+11 ≤ N+15 by omega)) s σ hIn t ht
  have hZero : ∀ Q ∈ returns E.ordinaryRows,
      UnitGraph (x := r.x) A.E.B j m (afterRow U (τ s) Q t 0) (ENNReal.ofReal j) := by
    intro R hR
    have hR₀ : R ∈ returns (carry (A.E.B.scaling (physicalS j)) '' (Equipment.ordinaryRows (j := 0) A.E)) :=
      by rwa [hRowsScale]
    let U₀ := r.baseFlightBand U
    have hUnit₀ := hUnits U₀ hd τ (A.K.scaledPulse_vec A.encoding j) s R hR₀ t 0
    change UnitGraph (x := base c) A.E.B j m (afterRow U₀ (τ s) R t 0) (ENNReal.ofReal j)
    exact hUnit₀
  obtain ⟨hBare, hAll⟩ := hPrices r hWaitOpening E hD G hG D σ (hGraph.lower (le_max_left _ _)) t
  obtain ⟨hOpen, hPair⟩ := hAll Q hQ
  have hDiff := hTest r E hD U Z hq hp' G hG
  obtain ⟨hOne, hAdj⟩ := hRow (x := r.x) A.E.B U hT s ht σ
    (hCover.lower hj₁ (show N+8 ≤ N+15 by omega)) hZero hPre' hBare
    (W := carry G Q) hQ (hDiff Q hQ).1 hOpen
  exact ⟨hOne, fun R hR => hAdj (carry G R) R hR (hDiff R hR).2 (hPair R hR)⟩

end QG.Scalar.Measurements.Laboratory
