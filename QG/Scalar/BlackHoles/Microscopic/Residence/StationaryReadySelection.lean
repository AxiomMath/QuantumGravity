import QG.Scalar.BlackHoles.Microscopic.Residence.RoundedFirstHitSelection
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryInstalledTerminal

/-! A single draw for the original menu and the two early tests on the
physical entrance and all microscopic directions. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical ENNReal Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Microscopic.PhysicalStationaryOpening

open StationaryFirstZeroTrace StationaryFirstZeroSelection MainMassReference MainMassFlight

/-- The fixed scalar, clock and supplementary menus before the early
tests are added. The failure budget reserves space for both early tests. -/
structure OriginalMenu {L : Type*} [Fintype L] (dim : L → ℕ) (R : ℝ)
    (frame : Measure ScalarModel.Mat3) (fibre : QG.Scalar.Evaporation.ClockTest → ScalarModel.Hilbert)
    (κ : Type*) [Fintype κ] where
  tape : RecordTape.Tape
  grid : QG.Scalar.Evaporation.Grid
  error : QG.Scalar.Evaporation.TestKind → QG.Scalar.Evaporation.GridPoint tape grid → MixerTuple dim → ℝ
  scalarInner : QG.Scalar.Evaporation.TestKind → QG.Scalar.Evaporation.GridPoint tape grid → ℝ
  scalarOuter : QG.Scalar.Evaporation.TestKind → QG.Scalar.Evaporation.GridPoint tape grid → ℝ
  continuousError : ∀ j p, Continuous (error j p)
  clock : QG.Scalar.Evaporation.GridPoint tape grid → QG.Scalar.Evaporation.ClockTests (MixerTuple dim) frame fibre
  clockInner : QG.Scalar.Evaporation.ClockTest → QG.Scalar.Evaporation.GridPoint tape grid → ℝ
  clockOuter : QG.Scalar.Evaporation.ClockTest → QG.Scalar.Evaporation.GridPoint tape grid → ℝ
  continuousClock : ∀ j p, Continuous ((clock p).loss j)
  scalarSlack : ∀ j p, scalarInner j p < scalarOuter j p
  clockSlack : ∀ j p, clockInner j p < clockOuter j p
  widthOrder : ℕ
  accuracy : ℕ
  mesh : ∀ w ∈ grid.widths tape, (w : ℝ≥0∞) ≤ ENNReal.ofReal R ^ widthOrder
  scalarBudget : ∀ j p, mixerTupleHaar dim {U | scalarInner j p < error j p U} ≤
    QG.Scalar.Evaporation.selectionAllowance (ENNReal.ofReal R) (7 + widthOrder * (14 + grid.order)) accuracy
  clockPos : ∀ j p, 0 < clockInner j p
  clockBudget : ∀ j p,
    (∫⁻ U, ENNReal.ofReal ((clock p).loss j U) ∂mixerTupleHaar dim) ≤
      ENNReal.ofReal ((clockInner j p) ^ 2) *
        QG.Scalar.Evaporation.selectionAllowance (ENNReal.ofReal R) (7 + widthOrder * (14 + grid.order)) accuracy
  extra : κ → MixerTuple dim → ℝ
  extraInner : κ → ℝ
  extraOuter : κ → ℝ
  continuousExtra : ∀ a, Continuous (extra a)
  extraSlack : ∀ a, extraInner a < extraOuter a
  budget : κ → ℝ≥0∞
  extraBudget : ∀ a, mixerTupleHaar dim {U | extraInner a < extra a U} ≤ budget a
  room : ∑ a, budget a ≤ 1 / 2

/-- The selected upper levels come from the literal rounded entry. -/
def entryUpperRoot {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    {s : IdleLaw.Setting} {d : Mesh s} (G : StationaryContactData d)
    (hmain : main d (QG.Canonical.BH.IdleLaw.entry d B)) :
    UpperLevel (d := d) (QG.Canonical.BH.IdleLaw.entry d B) :=
  ⟨_, le_rfl, Or.inl hmain, ordinary_upper G (Or.inl hmain)⟩

private theorem early_budget_room {R : ℝ} (hR : 8 ≤ R) {k : ℕ}
    {budget : ℝ≥0∞} (hb : budget ≤ 1 / 2) :
    budget + (ENNReal.ofReal (R ^ (-1 : ℝ)) + ENNReal.ofReal (R ^ (-1 : ℝ))) <
      1 - (ENNReal.ofReal R ^ (k + 2))⁻¹ := by
  have hR₀ : 0 < R := by linarith
  have hinv : R⁻¹ ≤ 8⁻¹ := (inv_le_inv₀ hR₀ (by norm_num)).mpr hR
  have h₈ : (8 : ℝ≥0∞) ≤ ENNReal.ofReal R := by exact_mod_cast ENNReal.ofReal_le_ofReal hR
  have hpow : (8 : ℝ≥0∞) ≤ ENNReal.ofReal R ^ (k + 2) :=
    h₈.trans (le_self_pow₀ ((by norm_num : (1 : ℝ≥0∞) ≤ 8).trans h₈) (by omega))
  have hrem : (ENNReal.ofReal R ^ (k + 2))⁻¹ ≤ (8 : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr hpow
  have ofReal_eight_inv : ENNReal.ofReal (8⁻¹ : ℝ) = (8 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have ofReal_two_inv : ENNReal.ofReal (2⁻¹ : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hsmall : ENNReal.ofReal (R ^ (-1 : ℝ)) ≤ (8 : ℝ≥0∞)⁻¹ := by
    rw [Real.rpow_neg_one, ← ofReal_eight_inv]
    exact ENNReal.ofReal_le_ofReal hinv
  have hnum : (1 / 2 : ℝ≥0∞) + (8⁻¹ + 8⁻¹) < 1 - 8⁻¹ := by
    rw [one_div, ← ofReal_two_inv, ← ofReal_eight_inv, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (by norm_num)]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  exact lt_of_lt_of_le
    (lt_of_le_of_lt (add_le_add hb (add_le_add hsmall hsmall))
      hnum)
    (tsub_le_tsub_left hrem 1)

set_option maxHeartbeats 1600000 in
/-- The half-net and both early tests are constructed on the given
ordered entrance. One mixer tuple supplies the original finite menu,
the travel date and the terminal field of the exterior-completed walk.
The retained net and both passing tests are stated on that same tuple
for use at the signed physical admission. -/
theorem eventually_exists_entranceSelection
    {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J₀ : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J₀ F}
    (modes : Finset ModeIndex) (ρ a x₀ Hmax K width δ gap : ℝ)
    (hρ : 0 < ρ) (ha : 0 < a) (hx₀ : 0 < x₀) (hx₂ : x₀ ≤ 1/2)
    (hH : 0 < Hmax) (hK : 0 ≤ K) (hwidth : 0 < width) (hδ : 0 < δ) (hgap : 0 < gap) :
    ∃ C₀ : ℝ, ∀ Cmax Kmax : ℝ, 0 < Cmax → ∃ debit : ℝ, 0 < debit ∧
      ∀ᶠ j : ℕ in atTop, ∀ l : QG.Canonical.BH.IdleLaw.Live B, l.val.1 = j →
        ∀ d : Mesh l.val, ρ ≤ d.rate → a ≤ d.low → x₀ ≤ d.x₀ → d.high ≤ Hmax →
          (d.list.card : ℝ) ≤ K → d.list ⊆ modes → width ≤ d.high - d.low →
          C₀ ≤ d.C → d.C ≤ Cmax → 1 + d.A * d.C^2 / 2 ≤ Kmax →
          d.C * Real.sqrt (length₂ l.val) < d.x₀ * l.val.2.1 →
          ∀ (G : StationaryContactData d) (A : Allocation d) (E : ExteriorFallbackMargins d),
          (∀ m, main d m ∨ lowRange d m → ∃ i, ordinaryVacuumResidual A F m i < 1) →
          ∀ (hmain : main d (QG.Canonical.BH.IdleLaw.entry d B)),
          let initial := QG.Canonical.BH.IdleLaw.entry d B
          let root := entryUpperRoot G hmain
          ∀ (n : ℕ) (L : Canonical.BH.IdleLaw.Frames l.val n (dimension d initial))
            (V : Hilbert) [FiniteDimensional ℂ V.E] [Nontrivial V.E]
            (enter : Iso V (Dits n)) (entropy : ℝ),
            (Module.finrank ℂ V.E : ℝ) ≤ Real.exp entropy →
            entropy + gap * (r j)^2 ≤ d.rate * mass l.val initial ^ 2 →
            ∀ (levels : Finset ℕ) (hlevels : ∀ m : UpperLevel (d := d) initial, m.val ∈ levels)
              (fibre : QG.Scalar.Evaporation.ClockTest → ScalarModel.Hilbert) (κ : Type*) [Fintype κ]
              (menu : OriginalMenu (fun m : levels => dimension d m.val) (r j) L.μ fibre κ),
            ∃ (N : ℕ) (Q : Finset V.E) (hQ : Q.Nonempty)
              (G' : StationaryContactData d)
              (_decay : ∀ m > 0, Tendsto (fun n : ℕ =>
                ‖visitVacuumMatrix d (stationaryGates G' A F) m ^ n‖) atTop (𝓝 0))
              (T : Terminal B G' A E),
              let _ : Nonempty Q := hQ.to_subtype
              let z (m : levels) : LevelMixer (dimension d m.val) := ⟨G'.mix m.val, G'.unitary m.val⟩
              let rows := entranceTestRows (fun i : Q => L.enter (enter i))
              N + 1 ≤ initial ∧
              T.cutoff = N + 1 ∧
              ((N + 1 : ℕ) : ℝ) * period d ≤
                (1 + d.ε) * l.val.2.1^3 *
                  (travelTime (mainMassRate d F) (mass l.val initial / l.val.2.1) d.x₀ +
                    d.x₀^2 / debit + δ) ∧
              (∀ v : V.E, ‖v‖ = 1 → ∃ u ∈ Q, ‖v-u‖ ≤ 1/2) ∧
              z ∈ strictVisitMenu menu.tape menu.grid menu.error menu.scalarOuter menu.clock menu.clockOuter ∧
              (∀ a, menu.extra a z < menu.extraOuter a) ∧
              logicalMenuError x B.H A root (F := F) G E levels hlevels rows z ≤
                r j ^ (-6 : ℝ) * stationaryResidenceThreshold (r j) ∧
              survivalMenuError A root (F := F) G E N levels hlevels rows z ≤
                r j ^ (-2 : ℝ) * stationaryResidenceThreshold (r j) := by
  obtain ⟨C₀, htests⟩ := eventually_roundedFirstHit_pair (S := B) modes ρ a x₀ Hmax K width δ 1
    hρ ha hx₀ hx₂ hH hK hwidth hδ
  refine ⟨C₀, fun Cmax Kmax hCmax => ?_⟩
  obtain ⟨debit, hdebit, htests⟩ := htests Cmax hCmax
  refine ⟨debit, hdebit, ?_⟩
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [htests, eventually_exists_occupiedEntranceRows hgap hρ (div_pos hx₀ (by norm_num : (0 : ℝ) < 3)),
    eventually_openingTerminal_of_firstHitMenu (B := B) Cmax x₀ Kmax hx₀, hr.eventually_ge_atTop 8]
    with j htest hnet hterminal hR l hl d hrate hlo hx hhi hcard hmodes hwide hCl hCu hcost hsep
      G A E hrad hmain
  intro initial root n L V instfinite instnontrivial enter entropy hrank hgap' levels hlevels fibre κ instκ menu
  obtain ⟨root', N, hroot', hN, hdate, ht₀, ht₁, hbudget⟩ :=
    htest l hl d hrate hlo hx hhi hcard hmodes hwide hCl hCu B.H A G E
  have hroot : root' = root := Subtype.ext hroot'
  subst root'
  have hmass : x₀ / 3 * r j ≤ mass l.val initial := by
    have hLive : (0.45 : ℝ) * r j ≤ l.val.2.1 := by simpa only [hl] using l.property.2.1.1
    have hm : r j / 3 ≤ l.val.2.1 := by linarith only [hLive, hR]
    have hm' := mul_le_mul_of_nonneg_left hm hx₀.le
    have hxd := mul_le_mul_of_nonneg_right hx (by linarith only [hm, hR] : 0 ≤ l.val.2.1)
    have hmain' : d.x₀ * l.val.2.1 ≤ mass l.val initial := hmain.1
    calc
      _ = x₀ * (r j / 3) := by ring
      _ ≤ _ := hm'.trans (hxd.trans hmain')
  obtain ⟨Q, hQ, _, hhalf, hunit, hcap⟩ :=
    hnet l.val hl d initial entropy V hrate hmass hrank hgap' (L.enter.comp enter)
  let : Nonempty Q := hQ.to_subtype
  let rows := entranceTestRows (fun i : Q => L.enter (enter i))
  let t := stationaryResidenceThreshold (r j)
  let t₀ := r j ^ (-6 : ℝ) * t
  let t₁ := r j ^ (-2 : ℝ) * t
  rw [hl] at ht₀ ht₁
  have hbudget' := hbudget levels hlevels _ rows hunit (by simpa only [hl, root, entryUpperRoot] using hcap)
  rw [hl] at hbudget'
  obtain ⟨_, _, hfirst, hsurv⟩ := hbudget'
  have hR₂ : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (r j) := by
    simpa using ENNReal.ofReal_le_ofReal (show (2 : ℝ) ≤ r j by linarith)
  obtain ⟨G', _, hm, he, hf, hs, decay, _⟩ :=
    exists_stationaryWalk_with_firstHit (F := F) x B.H G A E hrad root levels hlevels hsep N rows
      menu.tape menu.grid menu.error menu.scalarInner menu.scalarOuter menu.continuousError
      menu.clock menu.clockInner menu.clockOuter menu.continuousClock menu.scalarSlack menu.clockSlack
      (ENNReal.ofReal (r j)) hR₂ ENNReal.ofReal_ne_top menu.widthOrder menu.accuracy menu.mesh
      menu.scalarBudget menu.clockPos menu.clockBudget menu.extra menu.extraInner menu.extraOuter
      menu.continuousExtra menu.extraSlack menu.budget menu.extraBudget
      (firstInner := t₀ / 2) (firstOuter := t₀) (survivalInner := t₁ / 2) (survivalOuter := t₁)
      (by linarith only [ht₀]) (by linarith only [ht₁]) hfirst hsurv (early_budget_room hR menu.room)
  let z (m : levels) : LevelMixer (dimension d m.val) := ⟨G'.mix m.val, G'.unitary m.val⟩
  obtain ⟨T, hcut⟩ := hterminal l hl d hCu hx hcost A root rfl G G' E hsep N hN
    levels hlevels z (fun _ => rfl) _ rows (fun i => ⟨Sum.inr i, rfl⟩)
    (by simpa only [hl] using hf.le) (by simpa only [hl] using hs.le)
  exact ⟨N, Q, hQ, G', decay, T, hN, hcut, hdate, hhalf, hm, he, hf.le, hs.le⟩

end QG.Scalar.Microscopic.PhysicalStationaryOpening
