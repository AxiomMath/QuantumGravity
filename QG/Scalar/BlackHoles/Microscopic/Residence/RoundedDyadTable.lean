import QG.Scalar.BlackHoles.Microscopic.Residence.RoundedStageTable
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalShapeDemand

/-! Cofinal choice of whole dyadic tuples of stationary openings. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Topology Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic.PhysicalStationaryOpening

open QG.Canonical.BH.IdleLaw (Live entry)
open PhysicalShapeDemand (LiveKey)
open private roundedCutoffExponent_pos from QG.Scalar.BlackHoles.Microscopic.Residence.RoundedStageTable
open private meshReciprocal meshReciprocal_bounds from QG.Scalar.BlackHoles.Records.Histories.Mesh

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  (D : ℕ → StageDesign)
  (accept : ∀ (k : ℕ) (l : Live B) (L : LivePartnerLayout B.clock.s l.val),
    RoundedContact B l L k (D k) → Prop)

/-- All live keys of a dyad use one selected tuple. The layout and
contact certificate are retained separately at each original key. -/
structure RoundedDyad (k j : ℕ) where
  layout : ∀ l : LiveKey B j, LivePartnerLayout B.clock.s l.val.val
  select : ∀ l : LiveKey B j,
    {E : RoundedContact B l.val (layout l) k (D k) // accept k l.val (layout l) E}

private theorem RoundedDyad.ext_selected {k j : ℕ} {A C : RoundedDyad D accept k j}
    (hLayout : A.layout = C.layout) (hSelect : ∀ l, HEq (A.select l) (C.select l)) :
    A = C := by
  cases A with
  | mk layoutA selectA =>
    cases C with
    | mk layoutC selectC =>
      change layoutA = layoutC at hLayout
      subst layoutC
      congr
      exact funext fun l => eq_of_heq (hSelect l)

/-- Read the entire tuple of the cofinal choice at one dyad. -/
def RoundedTail.dyad (A : RoundedTail D accept) (j : ℕ) (hj : A.floor ≤ j) :
    RoundedDyad D accept (A.stage j) j where
  layout l := A.layout l.val (l.property.symm ▸ hj)
  select := by
    rintro ⟨l, rfl⟩
    exact A.select l hj

set_option maxHeartbeats 1000000 in
/-- The cofinal stage selection preserves every joint certificate
on the selected dyad, as well as each contact's local certificate. -/
theorem exists_roundedTail_joint (hmesh : mesh B.clock.s)
    (joint : ∀ k j : ℕ, RoundedDyad D accept k j → Prop)
    (supply : ∀ k, ∀ᶠ j : ℕ in atTop, ∃ E : RoundedDyad D accept k j, joint k j E) :
    ∃ A : RoundedTail D accept,
      ∀ j (hj : A.floor ≤ j), joint (A.stage j) j (A.dyad D accept j hj) := by
  let Ready (j k : ℕ) :=
    (∃ E : RoundedDyad D accept k j, joint k j E) ∧
    Set.InjOn (partnerSettingCode B.clock.s) {s : IdleLaw.Setting |
      QG.Canonical.BH.IdleLaw.activeKey B s ∧ s.1 = j} ∧
    (∀ l : Live B, l.val.1 = j → ∀ L : LivePartnerLayout B.clock.s l.val,
      (((entry ((D k).mesh L k) B) + 1 : ℕ) : ℝ) ≤ r j ^ (2 + roundedCutoffExponent k))
  have hReady (k : ℕ) : ∀ᶠ j in atTop, Ready j k := by
    have ha : 0 < meshReciprocal k / 2 := half_pos (meshReciprocal_bounds k).1
    filter_upwards [supply k, eventually_livePartnerLayouts hmesh,
      StationaryUpperResidence.eventually_entry_cutoff_growth x (B := B) (D k).C
        (meshReciprocal k / 2) ha (roundedCutoffExponent_pos k)] with j hs hl hc
    exact ⟨hs, hl.2, fun l h L => hc l h ((D k).mesh L k) le_rfl le_rfl⟩
  obtain ⟨stage, hmono, hcofinal, _, hsub, hready⟩ := exists_stationaryStages Ready hReady
  obtain ⟨floor, hfloor⟩ := eventually_atTop.mp hready
  let picked (j : ℕ) (hj : floor ≤ j) : RoundedDyad D accept (stage j) j :=
    Classical.choose (hfloor j hj).1
  let A : RoundedTail D accept :=
    ⟨floor, stage, hmono, hcofinal, hsub,
      fun l hl => (picked l.val.1 hl).layout ⟨l, rfl⟩,
      fun l hl => (picked l.val.1 hl).select ⟨l, rfl⟩,
      fun j hj => (hfloor j hj).2.1,
      fun l hl => (hfloor l.val.1 hl).2.2 l rfl _⟩
  refine ⟨A, fun j hj => ?_⟩
  have hEq : A.dyad D accept j hj = picked j hj := by
    apply RoundedDyad.ext_selected
    · funext l
      obtain ⟨l, rfl⟩ := l
      rfl
    · rintro ⟨l, rfl⟩
      rfl
  rw [hEq]
  exact Classical.choose_spec (hfloor j hj).1

end QG.Scalar.Microscopic.PhysicalStationaryOpening
