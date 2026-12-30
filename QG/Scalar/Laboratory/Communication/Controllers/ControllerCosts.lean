import QG.Scalar.Laboratory.Communication.Offers.ProgrammeCosts
import QG.Scalar.Laboratory.Communication.Controllers.ControllerEntrance
import QG.Scalar.Laboratory.Communication.Controllers.ControllerOrders
import QG.Scalar.Laboratory.Communication.Controllers.PreOpening
import QG.Scalar.Laboratory.Communication.Offers.ProgrammeDifference
import QG.Scalar.Laboratory.Communication.Controllers.OpeningGraphs
import QG.Scalar.Laboratory.Communication.WorkingSpace.RowDepartures

/-! Simultaneous signed comparisons for one installed controller.
All prices and orders are chosen before the placement and opening dates. -/

noncomputable section
open Filter Set
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel Boson Recognition Canonical.InstalledSupply Canonical.Timing
open ScalarModel.Lab (Program Envelopes confined)

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

variable {c : Constants} {x : Realized c} {w₀ : Field x} {n m r : ℕ}
  {E₀ : Equipment w₀ 1 n} {install₀ : Program → State x.H}
  {F₀ : Canonical.Spares.Frame E₀.D m} {ε M ρ κ δ R η : ℝ}
  {P : UnitTable E₀ install₀ F₀ ε M ρ κ δ}

/-- One common scale threshold suffices for every installed state with
the exact pulse presentation, for every preset, opening and signed return. -/
theorem UnitController.eventually_costs (K : UnitController E₀ install₀ F₀ P R η r)
    (e : ℕ ≃ Occupations (StageIndex n) m r) (w : Field x)
    (hOrders : QG.Scalar.Integration.RegisteredCutOrders x) (hJ : x.J E₀.B.vac = x.o)
    (A : Envelopes) {C : ℝ} (hC : confined A C) (q : ℕ) :
    ∀ᶠ j : ℕ in atTop,
      ∀ (E : Equipment w (physicalS j) n) (U : StockBand E.modes j ε),
        E.D = ScaledSpares.stageOrdinary E₀ E →
        U.B = QG.Scalar.Laboratory.LabTriangle.triangle → U.E = A →
        U.d = carry (E₀.B.scaling (physicalS j)) K.d →
        ∀ (hj : 2 ≤ j) (hc : ‖U.d‖ ≤ physicalS j),
          (E.request U.labels hj U.E U.d U.symmetry.1 hc (K.scaledPulse e j)).Covers U.P →
          ∀ {F : Canonical.Spares.Frame U.D m} {order : ℕ} (Z : Frame U F order),
          Z.q = dilate (physicalS j) ∘ referenceQ x (physicalS j) F₀.q →
          Z.p = dilate (physicalS j) ∘ referenceP x (physicalS j) F₀.q F₀.p →
          ∀ (s : Preset) (σ : State x.H), K.Presented e w j U.E s σ →
            ProgrammeCosts U q E.ordinaryRows σ (K.scaledPulse e j s) := by
  let _ : Finite Preset := Fields.preset_finite
  let k := meterDepth (StageIndex n)
  have hF := PresetScale.unit_fock E₀
  obtain ⟨p, hp, hFlight⟩ := K.eventually_controller_flight e w hOrders A hC q
  obtain ⟨l, hl, d, hGraphs⟩ := eventually_openingGraphs E₀ w hOrders k p hp
  obtain ⟨D, hEntry⟩ := K.eventually_entrance e w hJ (max l p) (hl.trans (le_max_left _ _))
  let N := comparisonOrder q (D+d+1)+3
  obtain ⟨α, hα, hTests⟩ := eventually_programmeDifferences E₀ F₀ w
  obtain ⟨j₀,h₀⟩ := exists_nat_ge ‖K.d‖
  have hUnit := eventually_unitFlight w hF K.conjugate (Equipment.ordinary_orders (j := 0) E₀)
    (K.pulse_orders e) k
  have hRows := eventually_row_departures (I := Preset) E₀.B k q (D+d) p hα
  filter_upwards [eventually_ge_atTop j₀, hFlight (D+d), hFlight (N+15),
    hEntry (N+11), hGraphs, hTests, hUnit, eventually_separatedBands x,
    eventually_preOpening_columnComparison (I := Preset) w (N+8), hRows]
    with j hj₀ hRule hList hEntrance hPrices hTest hUnits hBand hPre hRow
  intro E U hD hB hA hd hj hc hCovers F order Z hq hp' s σ hσ
  let τ := K.scaledPulse e j
  have hj₁ : 1 ≤ j := by omega
  have hDrive : ‖U.d‖ ≤ (j : ℝ) := by
    rw [hd]
    exact (carryBound _ _).trans (h₀.trans (Nat.cast_le.mpr hj₀))
  obtain ⟨hFlightj,hFrames⟩ := hRule E U hD hB hA hd τ hj hc (K.scaledPulse_vec e j) hCovers
  have hLong := (hList E U hD hB hA hd τ hj hc (K.scaledPulse_vec e j) hCovers).2
  have hCover : CoveredFrames U (N+15) τ E.ordinaryRows :=
    hLong.lower hj₁ (by unfold comparisonOrder; omega)
  obtain ⟨hGraph,hIn⟩ := hEntrance E U Z hCover s σ hσ
  obtain ⟨G,hG⟩ := QG.Scalar.Laboratory.labWorkingGauge_exists E.a E.B E.b E.hx E.modes
  refine hFrames.programmeCosts hFlightj hG s ⟨?_, hIn.lower hj₁ (show N ≤ N+11 by omega)⟩ ?_
  · exact (hGraph.lower (le_max_right _ _)).enlarge
      (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ (by exact_mod_cast hj₁) (Nat.le_add_right D d)))
  intro t ht Q hQ
  obtain ⟨T,hT⟩ := exists_bandReader E₀.B hF hBand
  have hPre' := hPre U hB hDrive (hCover.lower hj₁ (show N+11 ≤ N+15 by omega)) s σ hIn t ht
  have hZero : ∀ Q ∈ returns E.ordinaryRows,
      UnitGraph E₀.B j k (afterRow U (τ s) Q t 0) (ENNReal.ofReal j) := by
    intro R hR
    rw [← ScaledList.ordinaryRows_scale E₀ E hD] at hR
    exact hUnits U hd τ (K.scaledPulse_vec e j) s R hR t 0
  obtain ⟨hBare,hAll⟩ := hPrices E hD G hG D σ (hGraph.lower (le_max_left _ _)) t
  obtain ⟨hOpen,hPair⟩ := hAll Q hQ
  have hDiff := hTest E hD U Z hq hp' G hG
  obtain ⟨hOne,hAdj⟩ := hRow U hT s ht σ (hCover.lower hj₁ (show N+8 ≤ N+15 by omega))
    hZero hPre' hBare hQ (hDiff Q hQ).1 hOpen
  exact ⟨hOne, fun R hR => hAdj _ _ hR (hDiff R hR).2 (hPair R hR)⟩

end QG.Scalar.Measurements.Laboratory
