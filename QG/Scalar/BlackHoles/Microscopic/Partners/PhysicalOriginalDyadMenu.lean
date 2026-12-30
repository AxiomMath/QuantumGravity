import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryDyadBudget
import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryDyadTerminal
import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryStageEntrance
import QG.Scalar.BlackHoles.Microscopic.Residence.RoundedDyadTable

/-! One original stationary menu and terminal selection on the actual live dyad. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PartnerPorts
open scoped Classical ENNReal Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Microscopic.PhysicalStationaryOpening

open QG.Canonical.BH.IdleLaw (Live entry)
open PhysicalShapeDemand (LiveKey liveKeyEmbedding)
open StationaryFirstZeroTrace MainMassReference MainMassFlight
open private meshReciprocal meshReciprocal_bounds from QG.Scalar.BlackHoles.Records.Histories.Mesh
open private eventually_setting_step from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerSettingCode

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}

/-- The finite product is indexed by all actual live keys, using the
original mixed-radix addresses on this dyad. -/
@[instance_reducible] def liveDyadFintype {j : ℕ} (hζ : 0 < B.clock.s.ζ j)
    (hstep : 1 / 2 ≤ B.clock.s.ζ j * r j) : Fintype (LiveKey B j) :=
  let e := liveKeyEmbedding hζ hstep
  Fintype.ofInjective e e.injective

/-- Read the level mixers of the selected rounded contact itself. -/
def RoundedContact.menuMixer {l : Live B} {L : LivePartnerLayout B.clock.s l.val}
    {k : ℕ} {D : StageDesign} (E : RoundedContact B l L k D) (levels : Finset ℕ) :
    MixerTuple (fun m : levels => dimension (D.mesh L k) m.val) :=
  fun m => ⟨E.contact.mix m.val, E.contact.unitary m.val⟩

/-- The cardinality and per-test allowances of the finite supplemental menu also give a
budget on the whole live dyad. -/
theorem liveDyad_supplementalBudget {j : ℕ} [Fintype (LiveKey B j)]
    (hR : 8 ≤ r j) (hζ : 0 < B.clock.s.ζ j) (hstep : 1 / 2 ≤ B.clock.s.ζ j * r j)
    (κ : LiveKey B j → Type*) [∀ l, Fintype (κ l)]
    (width accuracy : LiveKey B j → ℕ) (haccuracy : ∀ l, 3 ≤ accuracy l)
    (budget : ∀ l, κ l → ℝ≥0∞)
    (hcard : ∀ l, (Fintype.card (κ l) : ℝ≥0∞) ≤ ENNReal.ofReal (r j) ^ width l)
    (hbudget : ∀ l a, budget l a ≤ QG.Scalar.Evaporation.selectionAllowance (ENNReal.ofReal (r j)) (width l) (accuracy l)) :
    (∑ l, ∑ a, budget l a) ≤ 1 / 2 := by
  let R := ENNReal.ofReal (r j)
  have hreal : 0 < r j := by linarith
  have hR₂ : (2 : ℝ≥0∞) ≤ R :=
    ENNReal.ofReal_ofNat 2 ▸ ENNReal.ofReal_le_ofReal ((by norm_num : (2 : ℝ) ≤ 8).trans hR)
  have hR₁ : 1 < R := (by norm_num : (1 : ℝ≥0∞) < 2).trans_le hR₂
  have hlocal (l : LiveKey B j) :
      (∑ a, budget l a) ≤ (R ^ (accuracy l + 2))⁻¹ :=
    (Finset.sum_le_sum fun a _ => hbudget l a).trans
      (QG.Scalar.Evaporation.sum_selectionAllowance R hR₁ ENNReal.ofReal_ne_top (width l) (accuracy l) (hcard l))
  have hfive : (R ^ (5 : ℕ))⁻¹ = ENNReal.ofReal (r j ^ (-(5 : ℝ))) := by
    rw [Real.rpow_neg hreal.le, ← Nat.cast_ofNat (R := ℝ) (n := 5), Real.rpow_natCast,
      ENNReal.ofReal_inv_of_pos (pow_pos hreal _), ENNReal.ofReal_pow hreal.le]
  have htotal : (∑ l : LiveKey B j, ((R ^ (accuracy l + 2))⁻¹ + 0 +
        ∑ _ : Bool, ENNReal.ofReal (r j ^ (-(5 : ℝ))))) + 0 < 1 := by
    exact dyad_haar_budget hR le_rfl (PhysicalShapeDemand.liveKey_card_le hζ hstep)
      accuracy haccuracy (fun _ => 0) (by simp) 0 (by positivity)
  have hdouble : (∑ l, ∑ a, budget l a) + (∑ l, ∑ a, budget l a) < 1 := by
    refine lt_of_le_of_lt ?_ htotal
    rw [← Finset.sum_add_distrib]
    simp only [add_zero]
    refine Finset.sum_le_sum fun l _ => add_le_add (hlocal l) ?_
    calc
      _ ≤ (R ^ (accuracy l + 2))⁻¹ := hlocal l
      _ ≤ (R ^ (5 : ℕ))⁻¹ :=
        ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ hR₁.le (by have := haccuracy l; omega))
      _ ≤ _ := by
        rw [hfive]
        exact Finset.single_le_sum (f := fun _ : Bool => ENNReal.ofReal (r j ^ (-(5 : ℝ))))
          (fun _ _ => by positivity) (Finset.mem_univ true)
  by_contra! h
  have hhalf : (1 : ℝ≥0∞) = 1 / 2 + 1 / 2 := by
    have he : (1 : NNReal) = 1 / 2 + 1 / 2 := by norm_num
    simpa only [ENNReal.coe_add, ENNReal.coe_div', ENNReal.coe_one, ENNReal.coe_ofNat] using
      congrArg (fun r : NNReal => (r : ℝ≥0∞)) he
  exact (not_lt_of_ge (hhalf ▸ add_le_add h.le h.le)) hdouble

set_option maxHeartbeats 1200000 in
/-- The original local menus and both early tests hold on the same
tuple as the joint event. The contacts in that tuple become the
rounded openings with their literal selected first-hit terminals. -/
theorem eventually_selectOriginalLiveDyad_uniform (k : ℕ) (D : StageDesign) :
    ∀ᶠ j : ℕ in atTop, ∀ {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
      (B : QG.Canonical.BH.System w f J F), ∀ (hζ : 0 < B.clock.s.ζ j)
      (hstep : 1 / 2 ≤ B.clock.s.ζ j * r j),
      letI := liveDyadFintype hζ hstep
      ∀ (L : ∀ l : LiveKey B j, LivePartnerLayout B.clock.s l.val.val),
        let s (l : LiveKey B j) := l.val.val
        let d (l : LiveKey B j) := D.mesh (L l) k
        ∀ (hp : ∀ l, (L l).price = (d l).partner)
          (R : ∀ l, ReadyContact B (d l) (L l) (hp l))
          (U : ∀ l, Entrance B (d l)) (V : LiveKey B j → Hilbert)
          (enter : ∀ l, Iso (V l) (Dits (U l).orient))
          (levels : LiveKey B j → Finset ℕ) (q : ℝ), 5 ≤ q →
        ∀ (A : ∀ l, EarlyEntrance (R l) (U l) (enter l) (levels l) q)
          (fibre : LiveKey B j → QG.Scalar.Evaporation.ClockTest → Hilbert)
          (κ : LiveKey B j → Type*) [∀ l, Fintype (κ l)]
          (menu : ∀ l, OriginalMenu (fun m : levels l => dimension (d l) m.val)
            (r (s l).1) (U l).frames.μ (fibre l) (κ l)),
        (∀ l, 3 ≤ (menu l).accuracy) →
        (∑ l, ∑ a, (menu l).budget a) ≤ 1 / 2 →
        ∀ (joint : Set (∀ l, MixerTuple (fun m : levels l => dimension (d l) m.val))),
        IsOpen joint →
        Measure.pi (fun l => mixerTupleHaar (fun m : levels l => dimension (d l) m.val))
          jointᶜ ≤ 1 / 4 →
        ∃ E : ∀ l, RoundedContact B l.val (L l) k D,
          (fun l => (E l).menuMixer (levels l)) ∈ joint ∧
          ∀ l, (E l).entrance = U l ∧ HEq (E l).ready (R l) ∧
            (E l).terminal.cutoff = (A l).cutoff + 1 ∧
            (E l).terminal.cutoff ≤ entry (d l) B ∧
            (E l).menuMixer (levels l) ∈
              (menu l).accepts (A l).cost (EarlyEntrance.outer (s l)) := by
  have ha := half_pos (meshReciprocal_bounds k).1
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [eventually_selectedInputs_of_dyadMenu_uniform (x := x) D.C
    (meshReciprocal k / 2) (1 + D.A * D.C^2 / 2) ha, hr.eventually_ge_atTop 8]
    with j hterminal hR w f J F B hζ hstep
  let _ := liveDyadFintype hζ hstep
  intro L s d hp R U V enter levels q hq A fibre κ _ menu haccuracy hextra joint hjoint hmass
  have htwo (l : LiveKey B j) : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (r (s l).1) := by
    rw [show (s l).1 = j from l.property]
    exact_mod_cast ENNReal.ofReal_le_ofReal ((by norm_num : (2 : ℝ) ≤ 8).trans hR)
  have hbudget := liveDyad_haar_budget hR hζ hstep hq
    (fun l => (menu l).accuracy) haccuracy (fun l => ∑ a, (menu l).budget a) hextra _ hmass
  obtain ⟨G, hG, hGjoint, hdecay⟩ :=
    exists_entranceDyadContacts s d L hp R U V enter levels q A fibre κ menu joint hjoint htwo hbudget
  have hT (l : LiveKey B j) : ∃ T : Terminal B (G l) (R l).allocation (R l).exterior,
      T.cutoff = (A l).cutoff + 1 := by
    obtain ⟨T, hcut, _⟩ := hterminal B l.val l.property (d l) le_rfl le_rfl le_rfl
      (L l) (hp l) (R l) (U l) (V l) (enter l) (levels l) q (A l) (fibre l) (κ l)
      (menu l) (G l) (hdecay l) D.C_frame (hG l)
    exact ⟨T, hcut⟩
  choose T hT using hT
  let E (l : LiveKey B j) : RoundedContact B l.val (L l) k D :=
    RoundedContact.ofSelected (R l) (U l) (G l) (hdecay l) (T l) (A l).early (hT l)
  exact ⟨E, hGjoint, fun l => ⟨rfl, HEq.rfl, hT l, (hT l).le.trans (A l).early, hG l⟩⟩


/-- Dyadic menu selection on the specified physical system. -/
theorem eventually_selectOriginalLiveDyad (k : ℕ) (D : StageDesign) :
    ∀ᶠ j : ℕ in atTop, ∀ (hζ : 0 < B.clock.s.ζ j)
      (hstep : 1 / 2 ≤ B.clock.s.ζ j * r j),
      letI := liveDyadFintype hζ hstep
      ∀ (L : ∀ l : LiveKey B j, LivePartnerLayout B.clock.s l.val.val),
        let s (l : LiveKey B j) := l.val.val
        let d (l : LiveKey B j) := D.mesh (L l) k
        ∀ (hp : ∀ l, (L l).price = (d l).partner)
          (R : ∀ l, ReadyContact B (d l) (L l) (hp l))
          (U : ∀ l, Entrance B (d l)) (V : LiveKey B j → Hilbert)
          (enter : ∀ l, Iso (V l) (Dits (U l).orient))
          (levels : LiveKey B j → Finset ℕ) (q : ℝ), 5 ≤ q →
        ∀ (A : ∀ l, EarlyEntrance (R l) (U l) (enter l) (levels l) q)
          (fibre : LiveKey B j → QG.Scalar.Evaporation.ClockTest → Hilbert)
          (κ : LiveKey B j → Type*) [∀ l, Fintype (κ l)]
          (menu : ∀ l, OriginalMenu (fun m : levels l => dimension (d l) m.val)
            (r (s l).1) (U l).frames.μ (fibre l) (κ l)),
        (∀ l, 3 ≤ (menu l).accuracy) →
        (∑ l, ∑ a, (menu l).budget a) ≤ 1 / 2 →
        ∀ (joint : Set (∀ l, MixerTuple (fun m : levels l => dimension (d l) m.val))),
        IsOpen joint →
        Measure.pi (fun l => mixerTupleHaar (fun m : levels l => dimension (d l) m.val))
          jointᶜ ≤ 1 / 4 →
        ∃ E : ∀ l, RoundedContact B l.val (L l) k D,
          (fun l => (E l).menuMixer (levels l)) ∈ joint ∧
          ∀ l, (E l).entrance = U l ∧ HEq (E l).ready (R l) ∧
            (E l).terminal.cutoff = (A l).cutoff + 1 ∧
            (E l).terminal.cutoff ≤ entry (d l) B ∧
            (E l).menuMixer (levels l) ∈
              (menu l).accepts (A l).cost (EarlyEntrance.outer (s l)) :=
  (eventually_selectOriginalLiveDyad_uniform (x := x) k D).mono fun _ h => h B

/-- The occupied entrance, its quantitative rank margin and the original menu are supplied
on the same physical mesh before the draw. -/
structure OrderedStageMenu (B : QG.Canonical.BH.System w f J F)
    {s : IdleLaw.Setting} (d : Mesh s) (gap : ℝ) where
  entrance : Entrance B d
  space : Hilbert
  [finiteSpace : FiniteDimensional ℂ space.E]
  [nontrivialSpace : Nontrivial space.E]
  enter : Iso space (Dits entrance.orient)
  entropy : ℝ
  rank : (Module.finrank ℂ space.E : ℝ) ≤ Real.exp entropy
  rankGap : entropy + gap * r s.1 ^ 2 ≤ d.rate * mass s (entry d B) ^ 2
  levels : Finset ℕ
  upper : ∀ m : UpperLevel (d := d) (entry d B), m.val ∈ levels
  fibre : QG.Scalar.Evaporation.ClockTest → Hilbert
  Supplement : Type*
  [finiteSupplement : Fintype Supplement]
  menu : OriginalMenu (fun m : levels => dimension d m.val)
    (r s.1) entrance.frames.μ fibre Supplement
  accuracy : 3 ≤ menu.accuracy

attribute [instance] OrderedStageMenu.finiteSpace OrderedStageMenu.nontrivialSpace
  OrderedStageMenu.finiteSupplement

set_option maxHeartbeats 1400000 in
/-- At a fixed rounded stage, prepare both early Haar tests on every
ordered entrance before drawing the mixers. The physical date bound
from stage preparation holds for the actual selected terminal, and
both local and joint tests read the very same selected mixers. -/
theorem eventually_prepareAndSelectOriginalLiveDyad_uniform (k : ℕ) (A δ gap q : ℝ)
    (hA : 8 * Real.pi + 2 < A) (hδ : 0 < δ) (hgap : 0 < gap) (hq : 5 ≤ q)
    (schedule : Schedule) (hmesh : mesh schedule) :
    ∃ D : StageDesign, D.A = A ∧ ∃ debit : ℝ, 0 < debit ∧
      ∀ᶠ j : ℕ in atTop, ∀ {w : Field x} {f : Factors x} {J : ℝ}
        (B : QG.Canonical.BH.System w f J F) (hζ : B.clock.s.ζ = schedule.ζ),
        ∃ hstep : 1 / 2 ≤ B.clock.s.ζ j * r j,
        letI := liveDyadFintype (hζ.symm ▸ (hmesh.2.2 j).1) hstep
        ∀ (L : ∀ l : LiveKey B j, LivePartnerLayout B.clock.s l.val.val),
          let d (l : LiveKey B j) := D.mesh (L l) k
          ∃ (hp : ∀ l, (L l).price = (d l).partner)
            (R : ∀ l, ReadyContact B (d l) (L l) (hp l)),
          ∀ (M : ∀ l, OrderedStageMenu B (d l) gap),
          (∑ l, ∑ a, (M l).menu.budget a) ≤ 1 / 2 →
          ∀ (joint : Set (∀ l, MixerTuple (fun m : (M l).levels => dimension (d l) m.val))),
          IsOpen joint →
          Measure.pi (fun l => mixerTupleHaar (fun m : (M l).levels => dimension (d l) m.val))
            jointᶜ ≤ 1 / 4 →
          ∃ E : ∀ l, RoundedContact B l.val (L l) k D,
            (fun l => (E l).menuMixer (M l).levels) ∈ joint ∧
            ∀ l, (E l).entrance = (M l).entrance ∧ HEq (E l).ready (R l) ∧
              ∃ T : EarlyEntrance (R l) (M l).entrance (M l).enter (M l).levels q,
              (E l).terminal.cutoff = T.cutoff + 1 ∧
              (E l).terminal.cutoff ≤ entry (d l) B ∧
              ((E l).terminal.cutoff : ℝ) * period (d l) ≤
                (1 + (d l).ε) * l.val.val.2.1^3 *
                  (travelTime (mainMassRate (d l) F) (mass l.val.val (entry (d l) B) /
                    l.val.val.2.1) (d l).x₀ + (d l).x₀^2 / debit + δ) ∧
              (E l).menuMixer (M l).levels ∈
                (M l).menu.accepts T.cost (EarlyEntrance.outer l.val.val) ∧
              Nonempty (ExitBands.Data
                (stationaryGatesWithExterior (F := F) (E l).contact (R l).allocation (R l).exterior)
                (openingPorts B (L l) (hp l))) := by
  obtain ⟨C, hC₁, hC, hframe, debit, hdebit, hstage⟩ :=
    eventually_prepareStageEntrances_uniform (x := x) (F := F) k A δ gap q hA hδ hgap
  let D : StageDesign := ⟨C, A, hC₁, hC, hframe, hA⟩
  refine ⟨D, rfl, debit, hdebit, ?_⟩
  filter_upwards [hstage, eventually_selectOriginalLiveDyad_uniform (x := x) k D,
    eventually_setting_step schedule hmesh] with j hstage hselect hstep w f J B hζ
  have hstep' : 1 / 2 ≤ B.clock.s.ζ j * r j := by simpa only [hζ] using hstep
  have hpos : 0 < B.clock.s.ζ j := hζ.symm ▸ (hmesh.2.2 j).1
  refine ⟨hstep', ?_⟩
  let _ := liveDyadFintype (B := B) hpos hstep'
  intro L d
  have hready (l : LiveKey B j) := hstage B l.val l.property (L l)
  choose hp R hbands hprepare using hready
  refine ⟨hp, R, ?_⟩
  intro M hextra joint hopen hmass
  have htest (l : LiveKey B j) := hprepare l (M l).entrance (M l).space
    (M l).enter (M l).entropy (M l).rank (by
      change (M l).entropy + gap * r j ^ 2 ≤ (d l).rate * mass l.val.val (entry (d l) B) ^ 2
      calc
        _ = (M l).entropy + gap * r l.val.val.1 ^ 2 :=
          congrArg (fun n => (M l).entropy + gap * r n ^ 2) l.property.symm
        _ ≤ _ := (M l).rankGap)
    (M l).levels (M l).upper
  choose T hdate using htest
  obtain ⟨E, hEjoint, hE⟩ := hselect B hpos hstep' L hp R
    (fun l => (M l).entrance) (fun l => (M l).space) (fun l => (M l).enter)
    (fun l => (M l).levels) q hq T (fun l => (M l).fibre) (fun l => (M l).Supplement)
    (fun l => (M l).menu) (fun l => (M l).accuracy) hextra joint hopen hmass
  refine ⟨E, hEjoint, fun l => ?_⟩
  obtain ⟨hU, hR, hcut, hentry, hmenu⟩ := hE l
  exact ⟨hU, hR, T l, hcut, hentry, hcut ▸ hdate l, hmenu, hbands l (E l).contact⟩

/-- Fixed-stage selection on the specified physical system. -/
theorem eventually_prepareAndSelectOriginalLiveDyad (k : ℕ) (A δ gap q : ℝ)
    (hA : 8 * Real.pi + 2 < A) (hδ : 0 < δ) (hgap : 0 < gap) (hq : 5 ≤ q)
    (hmesh : mesh B.clock.s) :
    ∃ D : StageDesign, D.A = A ∧ ∃ debit : ℝ, 0 < debit ∧
      ∀ᶠ j : ℕ in atTop, ∃ hstep : 1 / 2 ≤ B.clock.s.ζ j * r j,
        letI := liveDyadFintype (hmesh.2.2 j).1 hstep
        ∀ (L : ∀ l : LiveKey B j, LivePartnerLayout B.clock.s l.val.val),
          let d (l : LiveKey B j) := D.mesh (L l) k
          ∃ (hp : ∀ l, (L l).price = (d l).partner)
            (R : ∀ l, ReadyContact B (d l) (L l) (hp l)),
          ∀ (M : ∀ l, OrderedStageMenu B (d l) gap),
          (∑ l, ∑ a, (M l).menu.budget a) ≤ 1 / 2 →
          ∀ (joint : Set (∀ l, MixerTuple (fun m : (M l).levels => dimension (d l) m.val))),
          IsOpen joint →
          Measure.pi (fun l => mixerTupleHaar (fun m : (M l).levels => dimension (d l) m.val))
            jointᶜ ≤ 1 / 4 →
          ∃ E : ∀ l, RoundedContact B l.val (L l) k D,
            (fun l => (E l).menuMixer (M l).levels) ∈ joint ∧
            ∀ l, (E l).entrance = (M l).entrance ∧ HEq (E l).ready (R l) ∧
              ∃ T : EarlyEntrance (R l) (M l).entrance (M l).enter (M l).levels q,
              (E l).terminal.cutoff = T.cutoff + 1 ∧
              (E l).terminal.cutoff ≤ entry (d l) B ∧
              ((E l).terminal.cutoff : ℝ) * period (d l) ≤
                (1 + (d l).ε) * l.val.val.2.1^3 *
                  (travelTime (mainMassRate (d l) F) (mass l.val.val (entry (d l) B) /
                    l.val.val.2.1) (d l).x₀ + (d l).x₀^2 / debit + δ) ∧
              (E l).menuMixer (M l).levels ∈
                (M l).menu.accepts T.cost (EarlyEntrance.outer l.val.val) ∧
              Nonempty (ExitBands.Data
                (stationaryGatesWithExterior (F := F) (E l).contact (R l).allocation (R l).exterior)
                (openingPorts B (L l) (hp l))) := by
  obtain ⟨D, hD, debit, hd, h⟩ :=
    eventually_prepareAndSelectOriginalLiveDyad_uniform (x := x) (F := F)
      k A δ gap q hA hδ hgap hq B.clock.s hmesh
  exact ⟨D, hD, debit, hd, h.mono fun _ hj => hj B rfl⟩

end QG.Scalar.Microscopic.PhysicalStationaryOpening
