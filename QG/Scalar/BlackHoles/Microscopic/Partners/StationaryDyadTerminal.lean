import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryDyadMenu

/-! Install the early terminal from the very contact chosen by the
dyadic tests. This construction is pointwise in the selected contact
and hence allows arbitrary shared tests across the dyad. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Microscopic.PhysicalStationaryOpening

open QG.Canonical.BH.IdleLaw (Live entry)
open StationaryFirstZeroTrace StationaryFirstZeroSelection

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}

set_option maxHeartbeats 900000 in
/-- Convert the two successful early tests into the literal terminal
of the selected comparison gate. The original menu remains true on
this very gate, and the same selected port data are used in both
exterior-completed gate tables. -/
theorem eventually_selectedInputs_of_dyadMenu_uniform (Cmax x₀ K : ℝ) (hx : 0 < x₀) :
    ∀ᶠ j : ℕ in atTop, ∀ {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
      (B : QG.Canonical.BH.System w f J F), ∀ l : Live B, l.val.1 = j →
      ∀ (d : Mesh l.val), d.C ≤ Cmax → x₀ ≤ d.x₀ → 1 + d.A * d.C^2 / 2 ≤ K →
      ∀ (L : LivePartnerLayout B.clock.s l.val) (hp : L.price = d.partner)
        (R : ReadyContact B d L hp) (U : Entrance B d),
      ∀ (V : Hilbert) (enter : Iso V (Dits U.orient)) (levels : Finset ℕ) (q : ℝ)
        (A : EarlyEntrance R U enter levels q) (fibre : QG.Scalar.Evaporation.ClockTest → Hilbert)
        (κ : Type*) [Fintype κ]
        (menu : OriginalMenu (fun m : levels => dimension d m.val) (r l.val.1)
          U.frames.μ fibre κ),
      ∀ (G : StationaryContactData d)
        (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
          ‖visitVacuumMatrix d (stationaryGates G R.allocation F) m ^ n‖) atTop (𝓝 0))
        (hframe : Real.pi ^ 4 / 4 ≤ d.C),
        let z (m : levels) : LevelMixer (dimension d m.val) := ⟨G.mix m.val, G.unitary m.val⟩
        z ∈ menu.accepts A.cost (EarlyEntrance.outer l.val) →
        ∃ T : Terminal B G R.allocation R.exterior,
          let E := R.selectedInputs U hframe G decay T
          E.terminal.cutoff = A.cutoff + 1 ∧
          E.terminal.cutoff ≤ entry E.d B ∧
          z ∈ strictVisitMenu menu.tape menu.grid menu.error menu.scalarOuter menu.clock menu.clockOuter ∧
          (∀ a, menu.extra a z < menu.extraOuter a) := by
  filter_upwards [eventually_openingTerminal_of_firstHitMenu_uniform (x := x) Cmax x₀ K hx]
    with j h w f J F B l hl d hCd hxd hK L hp R U V enter levels q A fibre κ _ menu G decay hframe
  intro z hz
  let _ : Nonempty A.net := A.nonempty.to_subtype
  let rows := entranceTestRows (fun i : A.net => U.frames.enter (enter i))
  have hf := (hz.2 false).le
  have hs := (hz.2 true).le
  obtain ⟨T, ht⟩ := h B l hl d hCd hxd hK R.allocation (EarlyEntrance.root (R := R)) rfl
    R.base G R.exterior R.separation A.cutoff A.early levels A.upper z
    (fun _ => rfl) _ rows (fun i => ⟨Sum.inr i, rfl⟩) hf hs
  exact ⟨T, ht, ht ▸ A.early, hz.1.1, hz.1.2⟩

/-- The selected terminal on the specified physical system. -/
theorem eventually_selectedInputs_of_dyadMenu (Cmax x₀ K : ℝ) (hx : 0 < x₀) :
    ∀ᶠ j : ℕ in atTop, ∀ l : Live B, l.val.1 = j →
      ∀ (d : Mesh l.val), d.C ≤ Cmax → x₀ ≤ d.x₀ → 1 + d.A * d.C^2 / 2 ≤ K →
      ∀ (L : LivePartnerLayout B.clock.s l.val) (hp : L.price = d.partner)
        (R : ReadyContact B d L hp) (U : Entrance B d),
      ∀ (V : Hilbert) (enter : Iso V (Dits U.orient)) (levels : Finset ℕ) (q : ℝ)
        (A : EarlyEntrance R U enter levels q) (fibre : QG.Scalar.Evaporation.ClockTest → Hilbert)
        (κ : Type*) [Fintype κ]
        (menu : OriginalMenu (fun m : levels => dimension d m.val) (r l.val.1)
          U.frames.μ fibre κ),
      ∀ (G : StationaryContactData d)
        (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
          ‖visitVacuumMatrix d (stationaryGates G R.allocation F) m ^ n‖) atTop (𝓝 0))
        (hframe : Real.pi ^ 4 / 4 ≤ d.C),
        let z (m : levels) : LevelMixer (dimension d m.val) := ⟨G.mix m.val, G.unitary m.val⟩
        z ∈ menu.accepts A.cost (EarlyEntrance.outer l.val) →
        ∃ T : Terminal B G R.allocation R.exterior,
          let E := R.selectedInputs U hframe G decay T
          E.terminal.cutoff = A.cutoff + 1 ∧
          E.terminal.cutoff ≤ entry E.d B ∧
          z ∈ strictVisitMenu menu.tape menu.grid menu.error menu.scalarOuter menu.clock menu.clockOuter ∧
          (∀ a, menu.extra a z < menu.extraOuter a) :=
  (eventually_selectedInputs_of_dyadMenu_uniform (x := x) Cmax x₀ K hx).mono fun _ h => h B

end QG.Scalar.Microscopic.PhysicalStationaryOpening
