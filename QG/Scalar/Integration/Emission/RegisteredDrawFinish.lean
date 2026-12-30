import QG.Scalar.Integration.Emission.RegisteredDrawSelection
import QG.Scalar.Integration.Emission.RegisteredDrawTransmission

/-! The full finish on the selected terminal, uniformly before the system. -/

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PartnerPorts
open QG.Canonical.BH.IdleLaw (Live entry)
open scoped Classical Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Integration.RegisteredEmission

open QG.Scalar.Microscopic QG.Scalar.Microscopic.PhysicalStationaryOpening QG.Scalar.Microscopic.StationaryExterior
open QG.Scalar.Microscopic.StationaryFirstZeroTrace QG.Scalar.Microscopic.StationaryFirstZeroSelection
open QG.Scalar.Evaporation (ClockTest)
open QG.Scalar.Evaporation.TerminalSelectedEntrance (fullFinish)
open private eventually_rawTerminalMargins from QG.Scalar.Integration.Emission.RegisteredDrawSelection
open private canonical_terminal_retention terminal_arrival_budget from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryTerminalSlots
open private meshReciprocal meshReciprocal_bounds from QG.Scalar.BlackHoles.Records.Histories.Mesh

set_option autoImplicit false

private theorem eventually_occupiedFinishBudget (Cmax x₀ K q : ℝ) (hx : 0 < x₀) :
    ∀ᶠ j : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
      {J : ℝ} {F : Barrier} (B : QG.Canonical.BH.System w f J F), ∀ l : Live B, l.val.1 = j →
      ∀ (d : Mesh l.val), d.C ≤ Cmax → x₀ ≤ d.x₀ → 1 + d.A * d.C^2 / 2 ≤ K →
      ∀ (N : ℕ), N + 1 ≤ QG.Canonical.BH.IdleLaw.entry d B + 1 →
      let R := r j
      let k := terminalExtraSlots R
      let t := stationaryResidenceThreshold R
      let ρ := (Real.log R) ^ (-1/4 : ℝ)
      ((N + 1 + k : ℕ) : ℝ) ≤ R ^ (4 : ℝ) ∧
      ((N + 1 : ℕ) : ℝ) * (R ^ (-4 : ℝ) * t) ≤ (Real.sqrt t)^2 ∧
      0 ≤ ρ ∧
      (∀ (G : StationaryContactData d) m (hm : boundary d m) i, terminalRetention G F hm i ≤ ρ) ∧
      2 * (R ^ (-(q+2)) + (Real.sqrt t + Real.sqrt t + ρ^k)) ≤ R ^ (-q) := by
  have hR : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hll : Tendsto (fun j => Real.log (Real.log (r j))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hR)
  filter_upwards [hR.eventually_ge_atTop 9, hll.eventually_ge_atTop (max 1 (q + 2)),
    eventually_rawTerminalMargins K, eventually_entry_cutoff_growth Cmax x₀ hx
      (ε := 1) (by norm_num)] with j hj hllj hmargin hentry c x w f J F B l hl d hCd hxd hK N hN
  obtain ⟨_, hL, hlogM, hlogLo, hretain, _⟩ := hmargin l.val hl l.property.2.1.1
  rw [hl] at hL hlogLo hretain
  let R := r j
  let k := terminalExtraSlots R
  let t := stationaryResidenceThreshold R
  let ρ := (Real.log R) ^ (-1/4 : ℝ)
  have hR₁ : 1 ≤ R := by linarith
  have hR₀ : 0 < R := by linarith
  have hL₀ : 0 ≤ Real.log R := zero_le_one.trans hL
  have hklog : (k : ℝ) ≤ 8 * Real.log R + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (by norm_num) hL₀)).le
  have hkquad : (k : ℝ) ≤ R^2 := hklog.trans
    (by nlinarith only [Real.log_le_sub_one_of_pos hR₀,
      mul_nonneg hR₀.le (show 0 ≤ R - 8 by linarith)])
  have hN₃ : ((N+1 : ℕ) : ℝ) ≤ R ^ (3 : ℕ) := by
    have h := (Nat.cast_le.mpr hN : ((N+1 : ℕ) : ℝ) ≤ _) |>.trans (hentry B l hl d hCd hxd)
    rw [show (2 + 1 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast] at h
    exact h
  have hcount : ((N+1+k : ℕ) : ℝ) ≤ R ^ (4 : ℝ) := by
    rw [Nat.cast_add, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    calc
      _ ≤ R^3 + R^2 := add_le_add hN₃ hkquad
      _ ≤ R^4 := by
        have h := mul_nonneg (sq_nonneg R) (show 0 ≤ R^2 - R - 1 by
          nlinarith only [mul_nonneg hR₀.le (show 0 ≤ R - 2 by linarith), hj])
        nlinarith only [h]
  have ht : 0 ≤ t := sq_nonneg _
  have hρ : 0 ≤ ρ := Real.rpow_nonneg hL₀ _
  have hK₀ : 0 ≤ K := (by
    have hA := d.allowed.2.2.2.2.2.2.2.1
    have : 0 ≤ d.A := by linarith only [hA, Real.pi_pos]
    positivity : 0 ≤ 1 + d.A * d.C^2 / 2).trans hK
  have hret (G : StationaryContactData d) m (hm : boundary d m) i :
      terminalRetention G F hm i ≤ ρ :=
    canonical_terminal_retention G F hK hK₀ hlogM hlogLo hL hretain hm i
  have hsqrt : Real.sqrt t = R ^ (-Real.log (Real.log R)) / 2 := by
    exact Real.sqrt_sq (div_nonneg (Real.rpow_nonneg hR₀.le _) (by norm_num))
  have hR₂ : 2 ≤ R := by linarith
  have htail : ρ^k ≤ Real.sqrt t := by
    rw [hsqrt]
    simpa only [Real.rpow_zero, mul_one] using
      (terminal_arrival_budget hR₂ hL (show (0 : ℝ) + 1 ≤ Real.log (Real.log R) by
        simpa only [zero_add] using (le_max_left _ _).trans hllj) hρ le_rfl (k := k) le_rfl)
  have hrapid : Real.sqrt t ≤ R ^ (-(q+2)) := by
    rw [hsqrt]
    exact (div_le_self (Real.rpow_nonneg hR₀.le _) (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le hR₁ (neg_le_neg ((le_max_right _ _).trans hllj)))
  refine ⟨hcount, ?_, hρ, hret, ?_⟩
  · rw [Real.sq_sqrt ht]
    calc
      _ ≤ R ^ (4 : ℝ) * (R ^ (-4 : ℝ) * t) :=
        mul_le_mul_of_nonneg_right
          ((Nat.cast_le.mpr (Nat.le_add_right _ _) : ((N+1 : ℕ) : ℝ) ≤ _).trans hcount)
          (mul_nonneg (Real.rpow_nonneg hR₀.le _) ht)
      _ = t := by rw [← mul_assoc, ← Real.rpow_add hR₀]; norm_num
  · have hprice : 2 * (R ^ (-(q+2)) + (Real.sqrt t + Real.sqrt t + ρ^k)) ≤
        8 * R ^ (-(q+2)) := by linarith only [hrapid, htail]
    refine hprice.trans ?_
    rw [neg_add, Real.rpow_add hR₀, Real.rpow_neg hR₀.le (2 : ℝ), Real.rpow_two]
    have hsmall : 8 * (R^2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one (sq_pos_of_pos hR₀)).mpr (by nlinarith only [hj, sq_nonneg (R-9)])
    calc
      _ = R ^ (-q) * (8 * (R^2)⁻¹) := by ring
      _ ≤ R ^ (-q) * 1 := mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hR₀.le _)
      _ = _ := mul_one _

set_option maxHeartbeats 1300000 in
/-- Both signed walks finish on the actual selected rounded terminal and the whole unit ball. -/
theorem eventually_fullFinish_of_selected (k : ℕ) (D : StageDesign) :
    ∀ᶠ j : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
      {J : ℝ} {F : Barrier} (B : QG.Canonical.BH.System w f J F), ∀ l : Live B, l.val.1 = j →
      ∀ (L : LivePartnerLayout B.clock.s l.val)
        (E : RoundedContact B l L k D)
        {hp : L.price = (D.mesh L k).partner}
        (R : ReadyContact B (D.mesh L k) L hp)
        (U : Entrance B (D.mesh L k)) {V : Hilbert}
        (enter : Iso V (Dits U.orient)), Function.Surjective enter →
      ∀ (levels : Finset ℕ) {q : ℝ} (A : EarlyEntrance R U enter levels q)
        {fibre : ClockTest → Hilbert} {κ : Type*} [Fintype κ]
        (menu : OriginalMenu (fun m : levels => dimension (D.mesh L k) m.val)
          (r l.val.1) U.frames.μ fibre κ),
      E.entrance = U → HEq E.ready R → E.terminal.cutoff = A.cutoff + 1 →
      E.menuMixer levels ∈ menu.accepts A.cost (EarlyEntrance.outer l.val) →
      fullFinish E.inputs (r j ^ (-(k : ℝ))) := by
  have hx := half_pos (meshReciprocal_bounds k).1
  filter_upwards [eventually_occupiedFinishBudget D.C (meshReciprocal k / 2)
    (1 + D.A * D.C^2 / 2) (k : ℝ) hx,
    eventually_crossingContactBudget (partnerPortWindowConstant_gt_one 6) 6
      (a := (k : ℝ) + 6) (by positivity)] with j hcost hcross c x w f J F B l hl
    L E hp R U V enter honto levels q A fibre κ _ menu he hr hcut hz
  subst j U
  have heq : E.ready = R := eq_of_heq hr
  subst R
  intro W S admission g hg a u hu
  let root := EarlyEntrance.root (R := E.ready)
  let rj := r l.val.1
  let extra := terminalExtraSlots rj
  let t := stationaryResidenceThreshold rj
  let ρ := (Real.log rj) ^ (-1/4 : ℝ)
  let Y := StationaryExterior.data E.contact E.ready.allocation E.ready.design E.ready.exterior
    E.ready.clearance E.decay
  obtain ⟨hcount, hbudget, hρ, hret, hrapid⟩ := hcost B l rfl (D.mesh L k)
    le_rfl le_rfl le_rfl A.cutoff (A.early.trans (Nat.le_succ _))
  have hroot : threshold l.val < mass l.val root.val := E.ready.entryHigh
  obtain ⟨v, hv⟩ := honto u
  have hunit : ‖v‖ ≤ 1 := by rw [← enter.norm_map v, hv]; exact hu
  let seed := PartnerEntry.seed admission Y g a (enter v)
  have hseed : seed = (1 / 2 : ℂ) • placedSeed root admission a hg hroot (enter v) :=
    seed_eq_placedInitial root admission E.contact E.ready.allocation E.ready.design
      E.ready.exterior E.ready.clearance E.decay g a (enter v)
  have hnorm : ‖seed‖ ≤ 1 := by
    have hplaced := (placedSeed root admission a hg hroot).norm_map (enter v)
    rw [hseed]
    change ‖(1 / 2 : ℂ) • placedSeed root admission a hg hroot (enter v)‖ ≤ 1
    rw [norm_smul]
    calc
      _ = ‖(1 / 2 : ℂ)‖ * ‖v‖ := congrArg (‖(1 / 2 : ℂ)‖ * ·) (hplaced.trans (enter.norm_map v))
      _ ≤ 1 := by
        norm_num only [norm_div, norm_one, Complex.norm_two]
        exact (mul_le_mul_of_nonneg_left hunit (by norm_num)).trans (by norm_num)
  have hR₀ : 0 < rj := by unfold rj r; positivity
  have hR₁ : 1 ≤ rj := one_le_pow₀ (by norm_num)
  have hcross₀ : 0 ≤ rj ^ (-((k : ℝ) + 6)) := Real.rpow_nonneg hR₀.le _
  have hprefix : ‖Y.Uphys^[A.cutoff + 1 + extra] seed - Y.U^[A.cutoff + 1 + extra] seed‖ ≤
      rj ^ (-((k : ℝ) + 2)) := by
    have hcmp := (compareVisit_iterate E.contact E.ready.allocation E.ready.design
      E.ready.exterior E.ready.clearance E.decay hcross₀
      (hcross l.val rfl E.inputs.ports le_rfl le_rfl) seed (A.cutoff + 1 + extra)).1
    have hsteps : ((A.cutoff + 1 + extra : ℕ) : ℝ) * rj ^ (-((k : ℝ) + 6)) ≤
        rj ^ (-((k : ℝ) + 2)) := calc
      _ ≤ rj ^ (4 : ℝ) * rj ^ (-((k : ℝ) + 6)) := mul_le_mul_of_nonneg_right hcount hcross₀
      _ = _ := by rw [← Real.rpow_add hR₀]; congr 1; ring
    exact hcmp.trans ((mul_le_mul_of_nonneg_right hsteps (norm_nonneg _)).trans
      (mul_le_of_le_one_right (Real.rpow_nonneg hR₀.le _) hnorm))
  let _ : Nonempty A.net := A.nonempty.to_subtype
  let rows (i : A.net) := E.entrance.frames.enter (enter i)
  let z := E.menuMixer levels
  have ht : 0 ≤ t := sq_nonneg _
  have ht' : 0 ≤ rj ^ (-4 : ℝ) * t := mul_nonneg (Real.rpow_nonneg hR₀.le _) ht
  obtain ⟨hres₀, hres₁⟩ := entranceTestRows_restrict x B.H E.ready.allocation root
    E.ready.base E.ready.exterior levels A.upper z A.cutoff rows
  have hfirst : logicalMenuError x B.H E.ready.allocation root (F := F)
      E.ready.base E.ready.exterior levels A.upper rows z ≤ rj ^ (-4 : ℝ) * t :=
    hres₀.trans ((hz.2 false).le.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hR₁ (by norm_num)) ht))
  have hsurvival : survivalMenuError E.ready.allocation root (F := F)
      E.ready.base E.ready.exterior A.cutoff levels A.upper rows z ≤ t :=
    hres₁.trans ((hz.2 true).le.trans (mul_le_of_le_one_left ht
      (Real.rpow_le_one_of_one_le_of_nonpos hR₁ (by norm_num))))
  have h := finished_of_occupiedFirstHitMenu root admission E.ready.base E.contact
    E.ready.allocation E.ready.design E.ready.exterior E.ready.clearance E.decay
    E.ready.separation hroot enter A.nonempty A.half A.cutoff extra (A.early.trans (Nat.le_succ _))
    levels A.upper z (fun _ => rfl) ht' ht hfirst hsurvival hρ (Real.sqrt_nonneg t)
    hbudget (hret E.contact) a hg (fun _ => honto _) v hunit hprefix
  change PartnerComparison.Finished Y (E.terminal.cutoff + extra) (rj ^ (-(k : ℝ)))
    (PartnerEntry.seed admission Y g a u)
  rw [hcut, ← hv]
  exact ⟨h.1.trans hrapid, fun n hn => ⟨(h.2 n hn).1.trans hrapid, (h.2 n hn).2.trans hrapid⟩⟩

end QG.Scalar.Integration.RegisteredEmission
