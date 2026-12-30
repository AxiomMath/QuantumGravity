import QG.Scalar.BlackHoles.Microscopic.Residence.PhysicalSignedStationaryFamily
import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryExitCoverage

/-! Construct the dated exit on the rounded table retained by signed
selection. Both quantitative conditions can be paid before the draw. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null QG.Canonical
open scoped Classical Topology

namespace QG.Scalar.Microscopic.PhysicalStationaryOpening

open QG.Canonical.BH.IdleLaw (Exit Live entry)
open private late from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening
open private meshReciprocal meshReciprocal_bounds from QG.Scalar.BlackHoles.Records.Histories.Mesh

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}

/-- The numerical gap between the ordinary port band closures and the
lowest terminal line cell. -/
abbrev DatedExitBandGap {s : IdleLaw.Setting} (d : Mesh s) : Prop :=
  max (d.high / s.2.1 + spacing s / 2)
      ((1 / 5) / (d.C * Real.sqrt (length₂ s)) + spacing s) <
    (2 / 5 : ℝ) * ((0.9 * d.C * Real.sqrt (length₂ s)) / (terminalSize d / 2 : ℕ) -
      spacing s) - spacing s / 2

/-- Both tests use only the original rounded mesh and key. The count
covers even the largest cutoff allowed for a rounded contact. -/
def StageDesign.datedExitReady (B : QG.Canonical.BH.System w f J F)
    (k : ℕ) (D : StageDesign) (j : ℕ) : Prop :=
  ∀ l : Live B, l.val.1 = j → ∀ L : LivePartnerLayout B.clock.s l.val,
    let d := D.mesh L k
    DatedExitBandGap d ∧
      (entry d B + 1) + terminalExtraSlots (r l.val.1) ≤ ⌊r l.val.1 ^ 3⌋₊ + 1

/-- At each fixed design stage, every live layout passes the original
band gap and cubic slot tests at all sufficiently large dyads. -/
theorem StageDesign.eventually_datedExitReady (k : ℕ) (D : StageDesign) :
    ∀ᶠ j in atTop, D.datedExitReady B k j := by
  have hA : 0 ≤ D.A := by linarith only [D.A_large, Real.pi_pos]
  have hx : 0 < meshReciprocal k / 2 := half_pos (meshReciprocal_bounds k).1
  let Key := {l : Live B // LivePartnerLayout B.clock.s l.val}
  let index (a : Key) := a.1.val.1
  let cutoff (a : Key) := entry (D.mesh a.2 k) B + 1
  have hgrowth (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ j in atTop, ∀ a : Key, index a = j → (cutoff a : ℝ) ≤ r j ^ (2 + ε) := by
    filter_upwards [StationaryUpperResidence.eventually_entry_cutoff_growth x
      (B := B) D.C (meshReciprocal k / 2) hx hε] with j hj a ha
    exact hj a.1 ha (D.mesh a.2 k) le_rfl le_rfl
  filter_upwards [StationaryExterior.eventually_exitBandGap (B := B)
    D.C D.A ((k : ℝ) + 2) D.C_gt_one.le hA,
    terminalSlots_eventually_le index cutoff hgrowth 1 zero_lt_one] with j hgap hslots
  intro l hl L
  refine ⟨hgap l hl (D.mesh L k) le_rfl le_rfl le_rfl, ?_⟩
  have hs := hslots ⟨l, L⟩ hl
  rw [← hl, show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast] at hs
  exact (Nat.le_floor hs).trans (Nat.le_succ _)

variable {D : ℕ → StageDesign}
  {accept : ∀ (k : ℕ) (l : Live B) (L : LivePartnerLayout B.clock.s l.val),
    RoundedContact B l L k (D k) → Prop}
  {A : RoundedTail D accept}

/-- At each original early key, the default needs terminal frequency
separation and coverage of its own finite extraction slot count. -/
def EarlyRoundedDefaults.DatedExitReady (P : EarlyRoundedDefaults A) : Prop :=
  ∀ (l : Live B) (hl : l.val.1 < A.floor),
    let E := P.atKey l hl
    DatedExitBandGap E.d ∧
      E.terminal.cutoff + terminalExtraSlots (r l.val.1) ≤ ⌊r l.val.1 ^ 3⌋₊ + 1

theorem EarlyRoundedDefaults.datedExitReady_empty (hfloor : A.floor ≤ B.clock.s.floor) :
    (EarlyRoundedDefaults.empty A hfloor).DatedExitReady :=
  fun l hl => False.elim (hl.not_ge (hfloor.trans l.property.1.1))

/-- The decoder at every live key of the literal rounded opening
table, with the terminal basis formed from that opening's own lines. -/
def RoundedTail.datedExit (A : RoundedTail D accept) (P : EarlyRoundedDefaults A)
    (hLate : ∀ (l : Live B), A.floor ≤ l.val.1 →
      (D (A.stage l.val.1)).datedExitReady B (A.stage l.val.1) l.val.1)
    (hEarly : P.DatedExitReady)
    {copies : ℕ} (charts : PhysicalShapeDyads.Family B copies) (copy : Fin copies)
    (hfloor : charts.floor ≤ B.clock.s.floor) (l : Live B) :
    Exit ((A.family P charts copy hfloor).table.atKey l) := by
  change Exit (opening charts copy (late charts hfloor l) ((A.family P charts copy hfloor).atKey l))
  by_cases hl : A.floor ≤ l.val.1
  · rw [A.family_atKey P charts copy hfloor l hl]
    let E := (A.select l hl).val
    obtain ⟨hgap, hslots⟩ := hLate l hl l rfl (A.layout l hl)
    exact openingDatedExit charts copy (late charts hfloor l) E.inputs
      (openingExitBands charts copy (late charts hfloor l) E.inputs hgap)
      ((Nat.add_le_add_right E.cutoff_le _).trans hslots)
  · have he := Nat.lt_of_not_le hl
    rw [A.family_atKey_early P charts copy hfloor l he]
    let E := P.atKey l he
    obtain ⟨hgap, hslots⟩ := hEarly l he
    exact openingDatedExit charts copy (late charts hfloor l) E
      (openingExitBands charts copy (late charts hfloor l) E hgap) hslots

end QG.Scalar.Microscopic.PhysicalStationaryOpening
