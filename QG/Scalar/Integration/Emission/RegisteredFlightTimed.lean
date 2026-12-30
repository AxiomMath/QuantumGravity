import QG.Scalar.Integration.Emission.RegisteredFlightEarly
import QG.Scalar.Integration.Emission.RegisteredContactTimed

/-! Pay both early errors with the actual entry on the stopped
flight. The net and the deadline are fixed before any mixer draw. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.IdleLaw
open QG.Scalar.Microscopic QG.Scalar.Microscopic.StationaryFirstZeroTrace QG.Scalar.Microscopic.StationaryFirstZeroSelection
open QG.Scalar.Microscopic.PhysicalStationaryOpening QG.Scalar.Microscopic.MainMassReference QG.Scalar.Microscopic.MainMassFlight QG.Scalar.Evaporation.TerminalSparseFlight
open Records (degreeLines refiningMesh)
open RegisteredClockBlocks (LineFlights)
open RawCopies (initialIndex)
open private meshReciprocal meshReciprocal_bounds from QG.Scalar.BlackHoles.Records.Histories.Mesh
open private survival_on_net from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalTimedEntrance
open private roundedCutoffExponent_pos from QG.Scalar.BlackHoles.Microscopic.Residence.RoundedStageTable

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

universe u

variable {c : Constants} {x : Realized c} {σ : Schedule} {J : ℝ}

def FlightEarly.onTime {P : LineFlights x σ} {t : P.Live} {L : LivePartnerLayout σ t.val}
    {k : ℕ} {D : StageDesign} {R : FlightReady P t L k D}
    {U : FlightMenu.{u} P t k (D.mesh L k)} {q : ℝ} (T : FlightEarly R U q) (δ : ℝ) : Prop :=
  let d := D.mesh L k
  ((T.cutoff + 1 : ℕ) : ℝ) * period d ≤ (1 + d.ε) * t.val.2.1 ^ 3 *
    (travelTime (mainMassRate d P.F) (mass t.val (initialIndex d P.stopped) / t.val.2.1) d.x₀ +
      sparseTime k + δ)

def TimedFlight (P : LineFlights x σ) (t : P.Live) (L : LivePartnerLayout σ t.val)
    (k : ℕ) (D : StageDesign) (q δ : ℝ) : Prop :=
  ∃ R : FlightReady P t L k D, ∀ U : FlightMenu.{u} P t k (D.mesh L k),
    ∃ T : FlightEarly R U q, T.onTime δ

/-- A single lower bound on the mesh constant works for all later
designs. The floor may depend on the chosen design. The entrance
and its two tests use only the pair, barrier, stopped flights and
admitted finite data. -/
theorem eventually_timed_flight (F : Barrier) (k : ℕ) {δ : ℝ} (q : ℝ) (hδ : 0 < δ) :
    ∃ Cmin : ℝ, ∀ D : StageDesign, Cmin ≤ D.C →
      ∀ᶠ j : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {σ : Schedule} {J : ℝ}
        (_ : Canonical.BH.Pair J) (P : LineFlights x σ), P.F = F → sigmaRate F ≤ 0.0036 →
        ∀ t : P.Live, t.val.1 = j → ∀ L : LivePartnerLayout σ t.val, TimedFlight.{u} P t L k D q δ := by
  let ρ := (refiningMesh k).rate
  let a := meshReciprocal k
  have hρ : 0 < ρ := (refiningMesh k).positive.2.2.2.2.2.1
  have ha : 0 < a := (meshReciprocal_bounds k).1
  have hthird : 0 < a / 2 / 3 := by positivity
  obtain ⟨Cf, hf⟩ := staged_survival F k hδ
  obtain ⟨Cl, hl⟩ := stationaryTransition_zero_uniform_largeMass ρ a (a/2)
    ((k : ℝ)+2) ((degreeLines k).card : ℝ) 1 hρ ha (half_pos ha) (by positivity)
    (Nat.cast_nonneg _) zero_lt_one
  obtain ⟨Cb, hb⟩ := eventually_flightBase k
  refine ⟨max Cb (max Cf Cl), fun D hD => ?_⟩
  have hC := (le_max_right _ _).trans hD
  obtain ⟨Mt, γ, hγ, hhit⟩ := hf D ((le_max_left _ _).trans hC)
  obtain ⟨Ml, β, hβ, hzero⟩ := hl D.C (zero_lt_one.trans D.C_gt_one)
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hr.eventually_ge_atTop (3 * max Mt Ml), hb D ((le_max_left _ _).trans hD),
    eventually_flightEntryCapacity k D, eventually_flightEntryCutoffGrowth k D
      (roundedCutoffExponent_pos k), eventually_flightEntryCutoffGrowth k D zero_lt_one,
    eventually_exists_occupiedEntranceRows (show (0 : ℝ) < 1/16 by norm_num) hρ hthird,
    eventually_logical_net hρ hthird hβ q, survival_on_net (F := F) hρ hthird hγ q]
    with j hj hbase hcap hgrowth hcount hnet hfirst hs c x σ J pair P hF hσ t ht L
  subst F
  obtain ⟨Q⟩ := hbase P t ht L
  let d := D.mesh L k
  let R : FlightReady P t L k D :=
    ⟨Q, flight_admission_bound pair hσ t k, hcap P t ht L,
      by rw [← ht] at hgrowth; exact hgrowth P t rfl L⟩
  refine ⟨R, fun U => ?_⟩
  have hM : r t.val.1 / 3 ≤ t.val.2.1 := by
    have hr₀ : 0 ≤ r t.val.1 := by unfold r; positivity
    linarith only [(P.band t).1, hr₀]
  have hmax : max Mt Ml ≤ t.val.2.1 := by rw [← ht] at hj; linarith only [hM, hj]
  have hm : a / 2 / 3 * r j ≤ mass t.val R.root.val := by
    rw [← ht]
    exact (show a / 2 / 3 * r t.val.1 = (a / 2) * (r t.val.1 / 3) by ring).le.trans
      ((mul_le_mul_of_nonneg_left hM (half_pos ha).le).trans R.entryBand.1)
  have hw : 1 ≤ d.high - d.low := by
    change 1 ≤ (k : ℝ) + 2 - meshReciprocal k
    linarith only [(meshReciprocal_bounds k).2, Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨N, hN, htail, hdate⟩ := hhit L ((le_max_left _ _).trans hmax)
    R.allocation R.root R.base R.exterior R.entryBand
  have gap : t.val.2.1 ^ 2 + 1/16 * r j ^ 2 ≤ d.rate * mass t.val R.root.val ^ 2 := by
    rw [← ht]
    exact R.cap
  have rank : (Module.finrank ℂ (Dits U.orient).E : ℝ) ≤ Real.exp (t.val.2.1 ^ 2) := by
    simpa only [Dits, finrank_euclideanSpace_fin] using (Nat.cast_le.mpr U.admitted).trans R.rank
  let _ : NeZero U.orient := ⟨U.positive.ne'⟩
  let _ : Nontrivial (Dits U.orient).E :=
    inferInstanceAs (Nontrivial (EuclideanSpace ℂ (Fin U.orient)))
  obtain ⟨net, hn, _, half, hunit, hsize⟩ := hnet t.val ht d R.root.val (t.val.2.1 ^ 2)
    (Dits U.orient) le_rfl hm rank gap (U.enter R.rank R.cap)
  let _ : Nonempty net := hn.to_subtype
  rw [← ht] at hsize
  have hc : ((R.root.val + 1 : ℕ) : ℝ) ≤ r j ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num]
    exact hcount P t ht L
  have hlogical := hfirst t.val ht hM d R.allocation R.root R.base R.exterior le_rfl hm hc
    R.separation (F := P.F) (hzero ((le_max_right _ _).trans hmax) d le_rfl le_rfl le_rfl le_rfl
      le_rfl hw ((le_max_right _ _).trans hC) le_rfl) x P.H R.levels R.upper (R.rows U net) hunit hsize
  have hsurvive := hs t.val ht hM d R.allocation R.root R.base R.exterior N le_rfl hm htail
    R.levels R.upper (R.rows U net) hunit hsize
  exact ⟨⟨N, hN, net, hn, half, hlogical, hsurvive⟩, hdate⟩

end QG.Scalar.Integration.RegisteredEmission
