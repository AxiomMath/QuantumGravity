import QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalOriginalDyadMenu
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryInstalledTerminal
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalLaunch

/-! The two entrance tests at the actual selected earlier visit control
the coherent launch after the installed logarithmic drain. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PartnerPorts
open scoped Classical Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Evaporation.TerminalSelectedEntrance

open QG.Canonical.BH.IdleLaw (Live Sorted)
open QG.Scalar.Microscopic QG.Scalar.Microscopic.PhysicalStationaryOpening
open private meshReciprocal meshReciprocal_bounds from QG.Scalar.BlackHoles.Records.Histories.Mesh
open ClockJoinCoherentWindow (seedMap)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {s : QG.ScalarModel.BH.IdleLaw.Setting}

/-- Both strong exits and both residual tests for every admission of the
chosen old orientation space. This property concerns the chosen gates
and the same terminal date for all incoming columns. -/
def fullFinish (E : Inputs B s) (δ : ℝ) : Prop :=
  let Y := StationaryExterior.data E.contact E.allocation E.partnerDesign E.exterior
    E.partnerClearance E.decay
  ∀ {W : PartnerSplit.Data E.ports} {S : QG.Canonical.BH.OldSource.Sections x E.entrance.frames}
    (admission : PartnerEntry.Admission W S) (g : Mat3), spinFrame g → ∀ a : PartnerFrame.Signs,
    ∀ u : (Dits E.entrance.orient).E, ‖u‖ ≤ 1 →
      PartnerComparison.Finished Y (E.terminal.cutoff + terminalExtraSlots (r s.1)) δ
        (PartnerEntry.seed admission Y g a u)

set_option maxHeartbeats 1300000 in
/-- Specialize the successful first-hit tests to the very mixer saved in the rounded
contact. The tested space may present the whole admission by any surjective isometry,
including the identity. -/
theorem eventually_fullFinish_of_selected (k : ℕ) (D : StageDesign) :
    ∀ᶠ j : ℕ in atTop, ∀ l : Live B, l.val.1 = j →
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
  filter_upwards [eventually_terminal_and_occupied_finished (B := B)
    (Cmax := D.C) (Kmax := 1 + D.A * D.C^2 / 2) hx (partnerPortWindowConstant_gt_one 6)
    6 (Nat.cast_nonneg k)] with j hfinish l hl L E hp R U V enter honto levels q A fibre κ _ menu
      he hr hcut hz
  subst j U
  have heq : E.ready = R := eq_of_heq hr
  subst R
  intro W S admission g hg a u hu
  let := A.nonempty.to_subtype
  obtain ⟨T, hT, _, hterminal⟩ := hfinish l rfl (D.mesh L k) le_rfl le_rfl le_rfl
    (EarlyEntrance.root (R := E.ready)) rfl (L := E.entrance.frames) (P := E.inputs.ports)
    le_rfl le_rfl admission E.ready.base E.contact E.ready.allocation E.ready.design
    E.ready.exterior E.ready.clearance E.decay E.ready.separation enter A.nonempty A.half
    A.cutoff A.early levels A.upper (E.menuMixer levels) (fun _ => rfl)
    (hz.2 false).le (hz.2 true).le
  obtain ⟨v, hv⟩ := honto u
  have hunit : ‖v‖ ≤ 1 := by rw [← enter.norm_map v, hv]; exact hu
  have h := hterminal a hg (fun w => honto _) v hunit
  rw [hv, hT.trans hcut.symm] at h
  exact h

private theorem active_rate (q R : ℝ) (hq : 0 ≤ q) (hR : 0 < R)
    (hsize : 2 * 4 ^ (q + 1) ≤ R)
    {j k : ℕ} (hactive : active R j) (hk : q + 1 ≤ (k : ℝ)) :
    r j ^ (-(k : ℝ)) ≤ R ^ (-q) / 2 := by
  have h : 1 ≤ r j := one_le_pow₀ (by norm_num)
  have hfrac : 4 ^ (q + 1) / R ≤ 1 / 2 := by
    rw [div_le_iff₀ hR]
    linarith only [hsize]
  calc
    _ ≤ r j ^ (-(q + 1)) :=
      Real.rpow_le_rpow_of_exponent_le h (neg_le_neg hk)
    _ ≤ (R / 4) ^ (-(q + 1)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hactive.1 (by linarith)
    _ = R ^ (-q) * (4 ^ (q + 1) / R) := by
      rw [Real.div_rpow hR.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
        show -(q + 1) = -q + -1 by ring, Real.rpow_add hR, Real.rpow_neg_one, div_inv_eq_mul]
      ring
    _ ≤ R ^ (-q) * (1 / 2) := mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = _ := by ring

variable {D : ℕ → StageDesign}
  {accept : ∀ (k : ℕ) (l : Live B) (L : LivePartnerLayout B.clock.s l.val),
    RoundedContact B l L k (D k) → Prop}

/-- The selected dyad certificate is used on the assembled family,
uniformly for every active key. The earlier inputs below the floor of the
rounded selection need no estimate. -/
theorem eventually_active_finish (A : RoundedTail D accept)
    (hfinished : ∀ j (hj : A.floor ≤ j), ∀ l,
      fullFinish ((A.dyad D accept j hj).select l).val.inputs (r j ^ (-(A.stage j : ℝ))))
    (q : ℝ) (hq : 0 ≤ q) :
    ∀ᶠ R : ℝ in atTop, ∀ (defaults : EarlyRoundedDefaults A)
      {copies : ℕ} (charts : PhysicalShapeDyads.Family B copies) (copy : Fin copies)
      (hf : charts.floor ≤ B.clock.s.floor) (l : Live B), active R l.val.1 →
      fullFinish ((A.family defaults charts copy hf).atKey l) (R ^ (-q) / 2) := by
  have hk : Tendsto (fun j => (A.stage j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp A.cofinal
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop A.floor).and (hk.eventually_ge_atTop (q + 1)))
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2 * 4 ^ (q + 1)),
    eventually_ge_atTop (4 * r j₀)] with R hR hsize hlarge defaults copies charts copy hf l hl
  have hj : j₀ ≤ l.val.1 := by
    by_contra! h
    have hlt : r l.val.1 < r j₀ := pow_lt_pow_right₀ (by norm_num) h
    linarith only [hlarge, hl.1, hlt]
  obtain ⟨hfloor, hstage⟩ := hj₀ l.val.1 hj
  rw [A.family_atKey defaults charts copy hf l hfloor]
  have h : fullFinish (A.inputs l hfloor) (r l.val.1 ^ (-(A.stage l.val.1 : ℝ))) :=
    hfinished l.val.1 hfloor ⟨l, rfl⟩
  have herr := active_rate q R hq hR hsize hl hstage
  intro W S admission g hg a u hu
  have hv := h admission g hg a u hu
  exact ⟨hv.1.trans herr, fun n hn =>
    ⟨(hv.2 n hn).1.trans herr, (hv.2 n hn).2.trans herr⟩⟩

/-- The same dyad tuple supplies the full launch on both pulses, at
every retained setting simultaneously, for any canonical read using
its opening table. -/
theorem eventually_terminalLaunch (A : RoundedTail D accept)
    (hfinished : ∀ j (hj : A.floor ≤ j), ∀ l,
      fullFinish ((A.dyad D accept j hj).select l).val.inputs (r j ^ (-(A.stage j : ℝ))))
    (q : ℝ) (hq : 0 ≤ q) :
    ∀ᶠ R : ℝ in atTop, ∀ (defaults : EarlyRoundedDefaults A)
      {copies : ℕ} (charts : PhysicalShapeDyads.Family B copies) (copy : Fin copies)
      (hf : charts.floor ≤ B.clock.s.floor),
      let T := (A.family defaults charts copy hf).table
      ∀ {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
        {P : QG.Canonical.BH.IdleLaw.Placement Y T}
        {L : QG.Canonical.BH.IdleLaw.Chart P} {N : QG.Canonical.BH.IdleLaw.Link P L}
        {Occ : QG.Canonical.BH.Occupation B} {h : R ≥ Occ.first}
        (i : Bool) (Z : Sorted N Occ i h), QG.Canonical.BH.IdleLaw.terminalLaunch Z (R ^ (-q)) := by
  filter_upwards [eventually_active_finish A hfinished q hq]
    with R hdone defaults copies charts copy hf T b p Y P L N Occ h i Z
  refine TerminalLaunch.terminalLaunch_of_finished Z _ ?_
  intro s hs g hg a _ u hu
  exact hdone defaults charts copy hf s (Z.active s hs).2.1 (N.source s).admission g hg a u hu

end QG.Scalar.Evaporation.TerminalSelectedEntrance
