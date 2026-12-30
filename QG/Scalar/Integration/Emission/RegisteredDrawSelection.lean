import QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalOriginalDyadMenu
import QG.Scalar.Integration.Emission.RegisteredContactCapacity

/-! One original menu draw at a dyad chosen before the system. -/

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PartnerPorts
open QG.Canonical.BH.IdleLaw (Live entry)
open scoped Classical ENNReal Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Integration.RegisteredEmission

open QG.Scalar.Microscopic QG.Scalar.Microscopic.PhysicalStationaryOpening
open QG.Scalar.Microscopic.PhysicalShapeDemand (LiveKey)
open QG.Scalar.Microscopic.StationaryFirstZeroTrace QG.Scalar.Microscopic.StationaryFirstZeroSelection
open private bare_firstHit_price from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryOpeningTerminal
open private meshReciprocal meshReciprocal_bounds from QG.Scalar.BlackHoles.Records.Histories.Mesh

set_option autoImplicit false

private theorem eventually_rawTerminalMargins (K : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ s : ScalarModel.BH.IdleLaw.Setting, s.1 = j → 0.45 * r s.1 ≤ s.2.1 →
      2 ≤ r s.1 ∧ 1 ≤ Real.log (r s.1) ∧ 1 ≤ Real.log s.2.1 ∧
      Real.log (r s.1) / 2 ≤ Real.log s.2.1 ∧
      ((25 : ℝ) * K ^ 3) ^ 2 ≤ Real.log (r s.1) ∧
      2 + 1 ≤ Real.log (Real.log (r s.1)) := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hlog := Real.tendsto_log_atTop.comp hr
  have hloglog := Real.tendsto_log_atTop.comp hlog
  filter_upwards [hr.eventually_ge_atTop 9, hlog.eventually_ge_atTop 2,
      hlog.eventually_ge_atTop (((25 : ℝ) * K ^ 3) ^ 2),
      hloglog.eventually_ge_atTop 3] with j hrj hlj hK hp s hl hmass
  rw [hl] at hmass ⊢
  have hR : 0 < r j := by linarith
  have hs : Real.sqrt (r j) ≤ r j / 3 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity, by nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hrj)]⟩
  have hM : Real.sqrt (r j) ≤ s.2.1 := hs.trans (by linarith)
  have hc := Real.log_le_log (Real.sqrt_pos.2 hR) hM
  rw [Real.log_sqrt hR.le] at hc
  change 2 ≤ Real.log (r j) at hlj
  exact ⟨by linarith, by linarith, by linarith, hc, hK, by norm_num at hp ⊢; exact hp⟩

set_option maxHeartbeats 1200000 in
/-- The original menu tests, joint event and first-hit terminals hold on one draw. -/
theorem eventually_selectOriginalLiveDyad (k : ℕ) (D : StageDesign) :
    ∀ᶠ j : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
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
  let K := 1 + D.A * D.C^2 / 2
  filter_upwards [eventually_rawTerminalMargins K,
    eventually_entry_cutoff_growth D.C (meshReciprocal k / 2) ha (ε := 1) (by norm_num),
    hr.eventually_ge_atTop 8] with j hmargin hentry hR c x w f J F B hζ hstep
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
    obtain ⟨hradius, hlog, hmass, hcompare, hret, hp⟩ :=
      hmargin (s l) l.property l.val.property.2.1.1
    have hslots : Real.sqrt ((((A l).cutoff + 1 : ℕ) : ℝ) + 1) ≤ r (s l).1 ^ (2 : ℝ) := by
      apply (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
      have hN : (((A l).cutoff + 1 + 1 : ℕ) : ℝ) ≤ ((entry (d l) B + 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.succ_le_succ (A l).early)
      calc
        _ ≤ ((entry (d l) B + 1 : ℕ) : ℝ) := by simpa only [Nat.cast_add, Nat.cast_one] using hN
        _ ≤ r (s l).1 ^ (2 + 1 : ℝ) := by
          rw [show (s l).1 = j from l.property]
          exact hentry B l.val l.property (d l) le_rfl le_rfl
        _ ≤ (r (s l).1 ^ (2 : ℝ)) ^ 2 := by
          rw [← Real.rpow_mul_natCast (by positivity)]
          exact Real.rpow_le_rpow_of_exponent_le ((by norm_num : (1 : ℝ) ≤ 2).trans hradius) (by norm_num)
    let _ : Nonempty (A l).net := (A l).nonempty.to_subtype
    let rows := entranceTestRows (fun i : (A l).net => (U l).frames.enter (enter l i))
    have h := bare_terminalCutoff_of_firstHitMenu x B.H (R l).allocation
      (EarlyEntrance.root (R := R l)) (R l).base (G l) (R l).exterior (R l).separation
      (A l).cutoff ((A l).early.trans (Nat.le_succ _)) hslots (levels l) (A l).upper
      _ (fun _ => rfl) rows (fun i => ⟨Sum.inr i, rfl⟩)
      (mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))
      ((hG l).2 false).le ((hG l).2 true).le (bare_firstHit_price hradius)
    exact ⟨⟨(A l).cutoff + 1, K, 2, le_rfl, hradius, hlog, hmass, hcompare, hret, hp, h⟩, rfl⟩
  choose T hT using hT
  let E (l : LiveKey B j) : RoundedContact B l.val (L l) k D :=
    RoundedContact.ofSelected (R l) (U l) (G l) (hdecay l) (T l) (A l).early (hT l)
  exact ⟨E, hGjoint, fun l => ⟨rfl, HEq.rfl, hT l, (hT l).le.trans (A l).early, hG l⟩⟩

end QG.Scalar.Integration.RegisteredEmission
