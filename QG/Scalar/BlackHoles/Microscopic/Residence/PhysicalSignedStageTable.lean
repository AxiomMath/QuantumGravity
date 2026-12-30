import QG.Scalar.BlackHoles.Microscopic.Residence.PhysicalSignedDyadSelection

/-! Keep the original signed event on the full chosen dyad when
passing from fixed-stage selection to the cofinal rounded table. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open scoped Classical ENNReal Matrix Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Microscopic.PhysicalStationaryOpening

open QG.Canonical.BH.IdleLaw (Live entry)
open QG.Canonical.PartnerPorts
open PhysicalShapeDemand (LiveKey)
open MainMassReference MainMassFlight

universe u

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}

/-- The original occupied entrance and reached menus have to be
available after the mesh is fixed and before choosing its mixers. -/
def SignedStageSupply (B : QG.Canonical.BH.System w f J F) (A : ℝ) (gap : ℕ → ℝ)
    (hmesh : mesh B.clock.s) : Prop :=
  ∀ (k : ℕ) (D : StageDesign), D.A = A →
    ∀ᶠ j : ℕ in atTop, ∀ hstep : 1 / 2 ≤ B.clock.s.ζ j * r j,
      letI := liveDyadFintype (B := B) (hmesh.2.2 j).1 hstep
      ∀ L : ∀ l : LiveKey B j, LivePartnerLayout B.clock.s l.val.val,
      ∃ M : ∀ l, OrderedStageMenu.{u} B (D.mesh (L l) k) (gap k),
        (∑ l, (M l).menu.signedRejection) ≤ 1 / 8

/-- Price the whole signed test using only the supplemental charges
on the original menus. The scalar and clock allowances are counted
by the actual live-key bound. -/
theorem SignedStageSupply.of_menuCosts {A : ℝ} {gap : ℕ → ℝ} {hmesh : mesh B.clock.s}
    (supply : ∀ (k : ℕ) (D : StageDesign), D.A = A →
      ∀ᶠ j : ℕ in atTop, ∀ hstep : 1 / 2 ≤ B.clock.s.ζ j * r j,
        letI := liveDyadFintype (B := B) (hmesh.2.2 j).1 hstep
        ∀ L : ∀ l : LiveKey B j, LivePartnerLayout B.clock.s l.val.val,
        ∃ M : ∀ l, OrderedStageMenu.{u} B (D.mesh (L l) k) (gap k),
          (∑ l, ∑ a, (M l).menu.budget a) ≤ ENNReal.ofReal (3 / 32)) :
    SignedStageSupply.{u} B A gap hmesh := by
  intro k D hA
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [supply k D hA, hr.eventually_ge_atTop 8] with j hs hR hstep
  let _ := liveDyadFintype (B := B) (hmesh.2.2 j).1 hstep
  intro L
  obtain ⟨M, hM⟩ := hs hstep L
  exact ⟨M, liveDyad_signedRejection_le_eighth hR (hmesh.2.2 j).1 hstep
    (fun l => (M l).menu) (fun l => (M l).accuracy) hM⟩

variable (D : ℕ → StageDesign) (gap δ debit : ℕ → ℝ)

abbrev terminalDateBudget (k : ℕ) (l : Live B) (L : LivePartnerLayout B.clock.s l.val)
    (E : RoundedContact B l L k (D k)) : Prop :=
  let d := (D k).mesh L k
  E.terminal.cutoff ≤ entry d B ∧
    (E.terminal.cutoff : ℝ) * period d ≤
      (1 + d.ε) * l.val.2.1 ^ 3 *
        (travelTime (mainMassRate d F) (mass l.val (entry d B) / l.val.2.1) d.x₀ +
          d.x₀ ^ 2 / debit k + δ k)

/-- The measured menus and the two simultaneous passes belong to
one entire chosen dyad, including the original entrance at every key. -/
def SignedSelection (hmesh : mesh B.clock.s) (q : ℝ) (k j : ℕ)
    (E : RoundedDyad (B := B) D (terminalDateBudget D δ debit) k j) : Prop :=
  ∃ hstep : 1 / 2 ≤ B.clock.s.ζ j * r j,
    letI := liveDyadFintype (B := B) (hmesh.2.2 j).1 hstep
    ∃ M : ∀ l : LiveKey B j, OrderedStageMenu.{u} B ((D k).mesh (E.layout l) k) (gap k),
      (∀ l, (E.select l).val.entrance = (M l).entrance) ∧
      (fun l => (E.select l).val.menuMixer (M l).levels) ∈ signedDyadEvent (fun l => (M l).menu) ∧
      ∀ l, ∃ (hp : (E.layout l).price = ((D k).mesh (E.layout l) k).partner)
        (R : ReadyContact B ((D k).mesh (E.layout l) k) (E.layout l) hp),
        HEq (E.select l).val.ready R ∧
        ∃ T : EarlyEntrance R (M l).entrance (M l).enter (M l).levels q,
          (E.select l).val.terminal.cutoff = T.cutoff + 1 ∧
          (E.select l).val.menuMixer (M l).levels ∈
            (M l).menu.accepts T.cost (EarlyEntrance.outer l.val.val)

/-- Choose the stage and the contact tuple jointly on the actual live
dyads, retaining the date bound and the signed menu on that same table. -/
theorem exists_roundedTail_signed (A q : ℝ) (hA : 8 * Real.pi + 2 < A) (hq : 5 ≤ q)
    (hδ : ∀ k, 0 < δ k) (hgap : ∀ k, 0 < gap k) (hmesh : mesh B.clock.s)
    (supply : SignedStageSupply.{u} B A gap hmesh)
    (ready : ℕ → ℕ → Prop) (hReady : ∀ k, ∀ᶠ j in atTop, ready k j) :
    ∃ (D : ℕ → StageDesign) (debit : ℕ → ℝ),
      (∀ k, (D k).A = A ∧ 0 < debit k) ∧
      ∃ R : RoundedTail (B := B) D (terminalDateBudget D δ debit),
        ∀ j (hj : R.floor ≤ j), ready (R.stage j) j ∧
          SignedSelection.{u} D gap δ debit hmesh q (R.stage j) j
            (R.dyad D (terminalDateBudget D δ debit) j hj) := by
  have h := fun k : ℕ => eventually_prepareAndSelectSignedLiveDyad (B := B) k A (δ k) (gap k) q
    hA (hδ k) (hgap k) hq hmesh
  choose D' hD debit' hdebit hready using h
  refine ⟨D', debit', fun k => ⟨hD k, hdebit k⟩, ?_⟩
  apply exists_roundedTail_joint D' (terminalDateBudget D' δ debit') hmesh
    (fun k j E => ready k j ∧ SignedSelection.{u} D' gap δ debit' hmesh q k j E)
  intro k
  filter_upwards [hready k, supply k (D' k) (hD k), eventually_livePartnerLayouts hmesh, hReady k]
    with j hj hs hL hR
  obtain ⟨hstep, hj⟩ := hj
  let _ := liveDyadFintype (B := B) (hmesh.2.2 j).1 hstep
  let L (l : LiveKey B j) := (hL.1 l.val.val l.val.property l.property).some
  obtain ⟨M, hM⟩ := hs hstep L
  obtain ⟨hp, R, hchoose⟩ := hj L
  obtain ⟨E, hEvent, hE⟩ := hchoose M hM
  let U : RoundedDyad D' (terminalDateBudget D' δ debit') k j :=
    ⟨L, fun l => ⟨E l, by
      obtain ⟨_, _, _, _, hc, hd, _, _⟩ := hE l
      exact ⟨hc, hd⟩⟩⟩
  refine ⟨U, hR, hstep, M, fun l => (hE l).1, hEvent, ?_⟩
  intro l
  obtain ⟨_, hReady, T, hcut, _, _, hMenu, _⟩ := hE l
  exact ⟨hp l, R l, hReady, T, hcut, hMenu⟩

end QG.Scalar.Microscopic.PhysicalStationaryOpening
