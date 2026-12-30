import QG.Scalar.Integration.Emission.RegisteredFlightTable
import QG.Scalar.Integration.Emission.RegisteredFlightContact

/-! Pay the early entrance, sparse flight, measured tests and mounted
widths with the same cofinal stage schedule at one clock floor. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson QG.Approximation
open Canonical.BH (sourceEnd)
open Canonical.BH.Page (pageDate)
open RegisteredClockBlocks (LineFlights)
open QG.Scalar.Microscopic.PhysicalStationaryOpening (StageDesign)
open private eventually_setting_step from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerSettingCode

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option quotPrecheck false

universe u

/-- The signed contact selection is available on the original bank
before the cut. Its two Haar tests, full orientation and the hard
bodies have one stage and one stopped price at every live setting.
The same tail installs every draw from that original bank. -/
theorem exists_mounted_flight_bank_late (c : Constants) {J : ℝ} {a : Canonical.BH.Pair J}
    {A : ScheduleInputs} {extra : StageSchedule A → ScheduleInputs}
    (clock : RegisteredClockStarts a A extra) (H : Barrier)
    {τ p q maxTime : ℝ} (hτ : τ ∈ Ioc 0 (1/2048))
    (hp : 8 * Real.pi + 2 < p) (hq : 5 ≤ q) (δ Cmin : ℕ → ℝ) (hδ : ∀ k, 0 < δ k)
    (hmax₀ : 0 < maxTime) (hmax : ∀ i, pageDate a H i - sourceEnd a i < maxTime)
    (available : ℕ → StageDesign → ℕ → Prop) (ready : ℕ → ℕ → Prop)
    (supply : ∀ k D, D.A = p → Cmin k ≤ D.C → ∀ᶠ j in atTop, available k D j)
    (hready : ∀ k, ∀ᶠ j in atTop, ready k j) :
    ∃ (D : ℕ → StageDesign) (stage : ℕ → ℕ) (shell : ℕ → OriginalStage),
      (∀ k, (D k).A = p ∧ Cmin k ≤ (D k).C) ∧ Monotone stage ∧ Tendsto stage atTop atTop ∧
      (∀ ε > (0 : ℝ), ∀ᶠ j in atTop, (stage j : ℝ) ≤ r j ^ ε) ∧
    ∀ᶠ N : ℕ in atTop,
      (∀ j ≥ N, available (stage j) (D (stage j)) j ∧ ready (stage j) j) ∧
      (∀ j ≥ N, InstallsDraw.{u} (stage j) (D (stage j)) j) ∧
    ∀ P : LineFlights (elementaryInputs c).witness (clock.schedule N),
      ∃ R : MountedBank P N D stage shell τ,
        R.Installs.{u} a H p q δ hmax₀ available ready ∧
        (P.F = H → sigmaRate H ≤ 0.0036 → R.Flights.{u} q δ) := by
  choose price timed using fun k => eventually_timed_flight.{u} H k q (hδ k)
  let test (k : ℕ) (D : StageDesign) (j : ℕ) : Prop :=
    InstallsDraw.{u} k D j ∧
    ∀ {σ : Schedule} (P : LineFlights (elementaryInputs c).witness σ),
      P.F = H → sigmaRate H ≤ 0.0036 →
      ∀ t : P.Live, t.val.1 = j → ∀ L : QG.Scalar.Microscopic.LivePartnerLayout σ t.val, TimedFlight.{u} P t L k D q (δ k)
  have pay (k : ℕ) (D : StageDesign) (_ : D.A = p) (hD : max (Cmin k) (price k) ≤ D.C) :
      ∀ᶠ j in atTop, test k D j := by
    filter_upwards [eventually_installsDraw.{u} k D, timed k D ((le_max_right _ _).trans hD)]
      with j draw flight
    exact ⟨draw, fun P => flight a P⟩
  obtain ⟨D, stage, shell, hD, mono, cofinal, slow, bank⟩ :=
    exists_requested_mounted_bank.{u} c clock H hτ hp hq δ (fun k => max (Cmin k) (price k))
      hδ hmax₀ hmax available ready (fun k D h h' => supply k D h ((le_max_left _ _).trans h'))
      hready test pay
  obtain ⟨j₀, hstep⟩ := eventually_atTop.mp
    (eventually_setting_step _ (clock.timing 0).2.2.2.2.2.2.1)
  refine ⟨D, stage, shell, fun k => ⟨(hD k).1, (le_max_left _ _).trans (hD k).2⟩,
    mono, cofinal, slow, ?_⟩
  filter_upwards [bank, eventually_ge_atTop j₀, eventually_ge_atTop 3] with N hbank h₀ h₃
  refine ⟨fun j hj => ⟨(hbank.1 j hj).1, (hbank.1 j hj).2.1⟩,
    fun j hj => (hbank.1 j hj).2.2.1, ?_⟩
  intro P
  obtain ⟨grid, layout, cost, entry, mounts, _, install⟩ := hbank.2 P
  let R : MountedBank P N D stage shell τ :=
    ⟨(clock.timing N).1.symm, hτ.2, grid, layout, cost, entry, mounts⟩
  refine ⟨R, install, fun hF hσ => R.flights hq (clock.timing N).2.2.2.2.2.2.1
    (fun j hj => ?_) (fun j hj => hstep j (h₀.trans hj)) ?_⟩
  · exact (by norm_num : (8 : ℝ) ≤ 2 ^ (3 : ℕ)).trans
      (pow_le_pow_right₀ (by norm_num) (h₃.trans hj))
  · exact fun j hj t ht => (hbank.1 j hj).2.2.2 P hF hσ t ht (R.layout t)

/-- Select the same mounted bank and flight supply on the common tail. -/
theorem exists_mounted_flight_bank (c : Constants) {J : ℝ} {a : Canonical.BH.Pair J}
    {A : ScheduleInputs} {extra : StageSchedule A → ScheduleInputs}
    (clock : RegisteredClockStarts a A extra) (H : Barrier)
    {τ p q maxTime : ℝ} (hτ : τ ∈ Ioc 0 (1/2048))
    (hp : 8 * Real.pi + 2 < p) (hq : 5 ≤ q) (δ Cmin : ℕ → ℝ) (hδ : ∀ k, 0 < δ k)
    (hmax₀ : 0 < maxTime) (hmax : ∀ i, pageDate a H i - sourceEnd a i < maxTime)
    (available : ℕ → StageDesign → ℕ → Prop) (ready : ℕ → ℕ → Prop)
    (supply : ∀ k D, D.A = p → Cmin k ≤ D.C → ∀ᶠ j in atTop, available k D j)
    (hready : ∀ k, ∀ᶠ j in atTop, ready k j) :
    ∃ (D : ℕ → StageDesign) (stage : ℕ → ℕ) (shell : ℕ → OriginalStage),
      (∀ k, (D k).A = p ∧ Cmin k ≤ (D k).C) ∧ Monotone stage ∧ Tendsto stage atTop atTop ∧
      (∀ ε > (0 : ℝ), ∀ᶠ j in atTop, (stage j : ℝ) ≤ r j ^ ε) ∧
    ∀ᶠ N : ℕ in atTop,
      (∀ j ≥ N, available (stage j) (D (stage j)) j ∧ ready (stage j) j) ∧
    ∀ P : LineFlights (elementaryInputs c).witness (clock.schedule N),
      ∃ R : MountedBank P N D stage shell τ,
        R.Installs.{u} a H p q δ hmax₀ available ready ∧
        (P.F = H → sigmaRate H ≤ 0.0036 → R.Flights.{u} q δ) := by
  obtain ⟨D, stage, shell, hD, mono, cofinal, slow, bank⟩ :=
    exists_mounted_flight_bank_late.{u} c clock H hτ hp hq δ Cmin hδ hmax₀ hmax
      available ready supply hready
  exact ⟨D, stage, shell, hD, mono, cofinal, slow, bank.mono fun _ h => ⟨h.1, h.2.2⟩⟩

end QG.Scalar.Integration.RegisteredEmission
