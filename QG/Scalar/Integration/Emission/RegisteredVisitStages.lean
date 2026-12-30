import QG.Scalar.Integration.Emission.RegisteredVisitGaussian
import QG.Scalar.Integration.Emission.RegisteredVisitBand
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalPeakFixedWindow

/-! The Page tests at the fixed physical pair, with all dyad costs
chosen before the registered field. -/

noncomputable section

open Filter Set
open scoped Classical Topology

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.IdleLaw
open Canonical.BH (origin sourceEnd)
open Canonical.BH.IdleLaw (Live)
open Canonical.BH.Page (pageDate)
open QG.Scalar.Microscopic QG.Scalar.Microscopic.PhysicalStationaryOpening QG.Scalar.Microscopic.PhysicalCutCenter QG.Scalar.Microscopic.PhysicalShiftedWindow
open QG.Scalar.Microscopic.PhysicalCompactRate QG.Scalar.Microscopic.MainMassReference QG.Scalar.Microscopic.MainMassFlight
open QG.Scalar.Evaporation.TerminalPeakFixedWindow (PageVisitAgeBound)
open Barriers (alpha_pos sigmaRate_pos)
open Records (peak_localized)
open private meshReciprocal meshReciprocal_tendsto from QG.Scalar.BlackHoles.Records.Histories.Mesh

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

/-- Pay for the Gaussian comparison at the shrinking stage duration.
Cofinality alone puts this below the actual positive elapsed window,
whose opening calendar can consequently be supplied after the field. -/
theorem exists_visit_stages {J : ℝ} (a : Canonical.BH.Pair J) (F : Barrier)
    (i : Bool) {maxTime : ℝ} (hmax₀ : 0 < maxTime)
    (hmax : pageDate a F i - sourceEnd a i < maxTime) :
    ∃ paid : ℕ → ℕ → Prop, (∀ k, ∀ᶠ j in atTop, paid k j) ∧
    ∀ {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
      {B : Canonical.BH.System w f J F}, B.pair = a →
    ∀ {D : ℕ → StageDesign}
      {accept : ∀ (k : ℕ) (l : Live B) (L : LivePartnerLayout B.clock.s l.val),
        RoundedContact B l L k (D k) → Prop}
      (A : RoundedTail D accept), (∀ j ≥ A.floor, paid (A.stage j) j) →
      ∃ C : CofinalVisitParameters B i, PageVisitAgeBound C ∧
        Nonempty (CofinalVisitReady C A maxTime hmax₀) := by
  obtain ⟨he, hp, hbefore⟩ := pageElapsed_interior a F i
  have hα := alpha_pos F
  obtain ⟨b, m, cap, hb, hbm, hm, hc, hflight⟩ := exists_cubic_flight_margin he hα hbefore
  have hε (k : ℕ) : 0 < visitStageGaussianError k := by unfold visitStageGaussianError; positivity
  choose Mband hband using fun k : ℕ => exists_visit_rateBand (fixedStageCompactDesign k maxTime hmax₀) F
  choose Mscore hscore using fun k : ℕ =>
    exists_fittedVisit_gaussian (fixedStageCompactDesign k maxTime hmax₀) F (hε k) (hε k)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (eventually_fixedStage_mainMassRate_cap F hb (hb.trans hbm) hc)
  choose MRate hrate using hK
  let threshold (k : ℕ) (hk : K ≤ k) := max (MRate k hk) (max (Mband k) (Mscore k))
  let paid (k j : ℕ) : Prop := ∀ hk : K ≤ k, threshold k hk ≤ 0.45 * r j
  have ht : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  refine ⟨paid, ?_, ?_⟩
  · intro k
    by_cases hk : K ≤ k
    · filter_upwards [ht.eventually_ge_atTop (threshold k hk / 0.45)] with j hj _
      exact ((div_le_iff₀ (by norm_num : (0 : ℝ) < 0.45)).mp hj).trans_eq (mul_comm _ _)
    · exact Eventually.of_forall fun _ hk' => (hk hk').elim
  intro c x w f B pair D accept A hA
  subst a
  obtain ⟨floor, hf, radius, hr, hwindow⟩ := exists_visitElapsed_window
    (F := F) (v := w) (f := f) (J := J) (sub_pos.mp hp) (lt_min hmax hflight)
  obtain ⟨Mstep, hstep⟩ := eventually_small_visit_blocks hf
  obtain ⟨η, hη, ε, hε', τ, hτ, hη₁, hclock, hupper, hlower, hcalendar⟩ :=
    exists_fixedStage_arrival_margins (B := B) i (hb.trans hbm) hm hr
  obtain ⟨gap, hg, hlocalize⟩ := peak_localized B.pair F i hα (sigmaRate_pos F) hr
  let C : CofinalVisitParameters B i :=
    ⟨floor, radius, gap, b, m, cap, η, ε, τ, hf, hr, hg, hb, hbm, hm, hc,
      hη, hε', hτ, hη₁, hclock, hupper, hlower, hcalendar, hlocalize⟩
  refine ⟨C, ?_, ?_⟩
  · intro T R y hR hy key S hret
    exact (hwindow (T.atKey key) hR hy hret.1 hret.2.1).2.trans (min_le_right _ _)
  have hStage : ∀ᶠ k : ℕ in atTop, K ≤ k ∧ meshReciprocal k ≤ b ∧
      meshReciprocal k / 4 ≤ τ ∧ visitStageGaussianError k ≤ floor :=
    (eventually_ge_atTop K).and ((meshReciprocal_tendsto.eventually_le_const hb).and
      (((meshReciprocal_tendsto.div_const (4 : ℝ)).eventually_le_const
        (by simpa only [zero_div] using hτ)).and (visitStageGaussianError_tendsto.eventually_le_const hf)))
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp ((eventually_ge_atTop A.floor).and
    ((A.cofinal.eventually hStage).and (ht.eventually_ge_atTop (Mstep / 0.45))))
  have hf₀ := (hj₀ j₀ le_rfl).1
  have hmass (l : Live B) (hl : j₀ ≤ l.val.1) :
      threshold (A.stage l.val.1) (hj₀ _ hl).2.1.1 ≤ l.val.2.1 :=
    (hA l.val.1 (hf₀.trans hl) (hj₀ _ hl).2.1.1).trans l.property.2.1.1
  refine ⟨⟨j₀, hf₀, ?_, ?_⟩⟩
  · intro l hl T R hR htotal hentry hmesh
    let k := A.stage l.val.1
    let L := A.layout l (hf₀.trans hl)
    obtain ⟨hk, hb', hτ', _⟩ := (hj₀ _ hl).2.1
    have hmesh' : (T.atKey l).d = (D k).mesh L k := hmesh.trans (A.inputs_mesh l (hf₀.trans hl))
    have hnorm := measured_visit_entry_lower T l i hR (hb.trans hbm).le htotal hentry hlower
    obtain ⟨hδ, hx⟩ := fixedStage_mesh_visit_margins hmax₀ L (D k)
    have hfit := fixedStage_visitDesignFit hmax₀ (T.atKey l) L (D k) hmesh'
      (hb'.trans (hbm.le.trans hnorm))
    refine ⟨?_, hfit, ?_, ?_⟩
    · rw [hmesh', hδ]
      exact hτ'
    · rw [hmesh', hx]
      exact hb'
    · rw [hmesh']
      exact hrate k hk L (D k) ((le_max_left _ _).trans (hmass l hl))
  · intro l hl T R y hR hy S hret domain
    let k := A.stage l.val.1
    let P := T.atKey l
    have hbudget := (le_max_right (MRate k (hj₀ _ hl).2.1.1) _).trans (hmass l hl)
    obtain ⟨hopen, hscale, hdesign, hentry, hcut, hstart, hcap⟩ := hret
    have hm₀ : Mstep ≤ l.val.2.1 :=
      (((div_le_iff₀ (by norm_num : (0 : ℝ) < 0.45)).mp (hj₀ _ hl).2.2).trans_eq
        (mul_comm _ _)).trans l.property.2.1.1
    obtain ⟨hM, hL, hstep', hblock⟩ := hstep l.val hm₀
    obtain ⟨flight⟩ := hband k P ((le_max_left _ _).trans hbudget) hdesign hentry
    have htravel := flight.travelTime_cubic_lower (by linarith only [S.margin_pos])
      hcut hbm.le hstart (hα.trans hc) hcap
    obtain ⟨hlo, hup⟩ := hwindow P hR hy hopen hscale
    obtain ⟨hfit, htime⟩ := cutFit_of_visitElapsed P R (origin B.Y i R) y hf hM hL hstep' hblock
      hdesign hlo (hup.trans (min_le_min le_rfl htravel))
    exact ⟨hfit, htime, hscore k P R (origin B.Y i R) y ((le_max_right _ _).trans hbudget)
      hentry hfit ((hj₀ _ hl).2.1.2.2.2.trans htime) domain⟩

end QG.Scalar.Integration.RegisteredEmission
