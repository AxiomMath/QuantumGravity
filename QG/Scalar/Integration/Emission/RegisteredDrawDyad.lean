import QG.Scalar.Integration.Emission.RegisteredContactTimed
import QG.Scalar.Integration.Emission.RegisteredDrawFinish
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalSignedTable

/-! Perform both signed tests on the original dyad with its prescribed
stage design, layouts and contact before assembling a cofinal table. -/

noncomputable section

open Filter Set
open scoped Classical ENNReal Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.IdleLaw
open QG.Scalar.Microscopic QG.Scalar.Microscopic.PhysicalStationaryOpening QG.Scalar.Microscopic.PhysicalShapeDemand
open QG.Scalar.Evaporation.TerminalSignedTable (success StageTests)
open QG.Scalar.Evaporation.TerminalSignedMenu (signed_budget)
open QG.Scalar.Evaporation.TerminalSelectedEntrance (fullFinish)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

universe u

def timedDebit (k : ℕ) : ℝ :=
  QG.Scalar.Evaporation.TerminalSparseDebit.sparseDebit (Records.refiningMesh k).rate

/-- Each key uses the prescribed layout. The deadline, the single
joint event and the full launch refer to exactly the selected gates. -/
theorem eventually_full_draw (D : ℕ → StageDesign) (δ : ℕ → ℝ) (k : ℕ) {q : ℝ} (hq : 5 ≤ q) :
    ∀ᶠ j : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
      {J : ℝ} {F : Barrier} (B : Canonical.BH.System w f J F), sigmaRate F ≤ 0.0036 →
      ∀ hmesh : mesh B.clock.s, 1/2 ≤ B.clock.s.ζ j * r j →
        TimedEntrance.{u} B k (D k) q (δ k) j →
      ∀ (L : ∀ l : LiveKey B j, LivePartnerLayout B.clock.s l.val.val)
        {available : ℕ → StageDesign → ℕ → Prop} (tests : StageTests.{u} B available),
        available k (D k) j →
        ∃ W : RoundedDyad D (terminalDateBudget D δ timedDebit) k j,
          W.layout = L ∧ FullSignedSelection.{u} D (fun _ => 1/16) δ timedDebit hmesh q k j W ∧
          ∀ l, success tests (W.select l).val := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [eventually_selectOriginalLiveDyad k (D k), hr.eventually_ge_atTop 8,
    eventually_fullFinish_of_selected k (D k)]
    with j hselect hR hfinish c x w f J F B hσ hmesh hstep htest L available tests hav
  let _ := liveDyadFintype (B := B) (hmesh.2.2 j).1 hstep
  choose R hRdy using fun l : LiveKey B j => (htest.2 l.val l.property (L l)).2.2
  let H (l : LiveKey B j) := (htest.2 l.val l.property (L l)).1
  let T (l : LiveKey B j) := tests k (D k) l.val (l.property.symm ▸ hav) (L l) (H l) (R l)
  let M (l : LiveKey B j) := (T l).ordered (l := l.val) hσ (H l)
  have hb : (∑ l, (M l).menu.signedRejection) ≤ 1/8 :=
    signed_budget hR (hmesh.2.2 j).1 hstep (d := fun l => (D k).mesh (L l) k) T
  choose X hdate using fun l => hRdy l (M l)
  let menu := fun l => (M l).menu
  have hlocal (l : LiveKey B j) : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (r l.val.val.1) := by
    rw [l.property]
    exact_mod_cast ENNReal.ofReal_le_ofReal ((by norm_num : (2 : ℝ) ≤ 8).trans hR)
  have hsupp : (∑ l, ∑ a, (menu l).budget a) ≤ 1/2 := by
    refine (Finset.sum_le_sum (s := Finset.univ) (fun l _ =>
      show (∑ a, (menu l).budget a) ≤ (menu l).signedRejection from
        le_add_of_nonneg_left (by positivity))).trans (hb.trans ?_)
    rw [one_div, one_div]
    exact ENNReal.inv_le_inv.mpr (by norm_num)
  obtain ⟨E, hevent, hE⟩ := hselect B (hmesh.2.2 j).1 hstep L (fun _ => rfl) R
    (fun l => (M l).entrance) (fun l => (M l).space) (fun l => (M l).enter)
    (fun l => (M l).levels) q hq X (fun l => (M l).fibre) (fun l => (M l).Supplement)
    menu (fun l => (M l).accuracy) hsupp (signedDyadEvent menu) (isOpen_signedDyadEvent menu)
    (measure_signedDyadEvent_compl_le_quarter menu hlocal hb)
  let W : RoundedDyad D (terminalDateBudget D δ timedDebit) k j :=
    ⟨L, fun l => ⟨E l, by
      obtain ⟨_, _, hcut, hentry, _⟩ := hE l
      exact ⟨hentry, hcut ▸ hdate l⟩⟩⟩
  refine ⟨W, rfl, ⟨hstep, M, fun _ y => ⟨y, rfl⟩, fun l => (hE l).1, hevent, ?_⟩, ?_⟩
  · intro l
    obtain ⟨_, heq, hcut, _, hmenu⟩ := hE l
    exact ⟨rfl, R l, heq, X l, hcut, hmenu⟩
  · intro l
    obtain ⟨hU, hRdy, hcut, _, hmenu⟩ := hE l
    constructor
    · refine ⟨l.property.symm ▸ hav, H l, ?_⟩
      have heq : (E l).ready = R l := eq_of_heq hRdy
      change (tests k (D k) l.val _ (L l) (H l) (E l).ready).passed (E l)
      rw [heq]
      exact ⟨hU, hevent l⟩
    · change fullFinish (E l).inputs (r l.val.val.1 ^ (-(k : ℝ)))
      rw [l.property]
      exact hfinish B l.val l.property (L l) (E l) (R l) (M l).entrance (M l).enter
        (fun y => ⟨y, rfl⟩) (M l).levels (X l) (M l).menu hU hRdy hcut hmenu

end QG.Scalar.Integration.RegisteredEmission
