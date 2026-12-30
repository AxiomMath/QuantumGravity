import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalCompactRateThermal
import QG.Scalar.BlackHoles.Microscopic.Residence.RoundedDyadTable

/-! Literal main-rate cap on the compact mass segment of the Page flight. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical Topology

namespace QG.Scalar.Microscopic.PhysicalCompactRate

open QG.Canonical.PartnerPorts
open QG.Canonical.BH.IdleLaw (Live)
open QG.Scalar.Barriers MainMassReference PhysicalStationaryOpening
open QG.Scalar.Records (degreeLines refiningMesh refiningMesh_refines)
open private meshReciprocal meshReciprocal_bounds from QG.Scalar.BlackHoles.Records.Histories.Mesh

/-- Finite quadrature adds at most the supplied budget to the full
continuum rate at the same stationary temperature. -/
theorem eventually_mainMassRate_le_fullPower (F : Barrier) {κ : ℝ} (hκ : 2 ≤ κ)
    (modes : Finset ModeIndex) {a H b m ε : ℝ}
    (ha : 0 < a) (hH : 0 < H) (hb : 0 < b) (hm : 0 < m) (hε : 0 < ε) :
    ∃ Mmin : ℝ, ∀ {s : IdleLaw.Setting} (d : Mesh s), Mmin ≤ s.2.1 →
      d.list ⊆ modes → a ≤ d.low → d.high ≤ H → d.rate = κ →
      ∀ z ∈ Icc b m, z ^ 2 * mainMassRate d F z ≤ fullPower F κ + ε := by
  obtain ⟨Mmin, hq⟩ := mainMassRate_le_cellPower F κ (by linarith) modes ha hH hb hm hε
  refine ⟨Mmin, fun d hM hlist hlo hhi hr z hz => ?_⟩
  obtain ⟨U, _, hU, herr⟩ := hq d hM hlist hlo hhi hr z hz
  have hq₁ := (abs_le.mp herr).2
  have hcut := retainedPower_le_fullPower F hκ d.list hU
  linarith only [hq₁, hcut]

/-- Cofinal fixed stages obey the cap on the original mass segment.
A stage pays its own quadrature threshold before diagonal selection.
The statement is uniform over the rounded layout and its port constants. -/
theorem eventually_fixedStage_mainMassRate_cap (F : Barrier) {b m A : ℝ}
    (hb : 0 < b) (hm : 0 < m) (hA : alpha F < A) :
    ∀ᶠ k : ℕ in atTop, ∃ Mmin : ℝ,
      ∀ {S : Schedule} {s : IdleLaw.Setting}, ∀ (L : LivePartnerLayout S s)
        (D : StageDesign), Mmin ≤ s.2.1 →
        ∀ z ∈ Icc b m, z ^ 2 * mainMassRate (D.mesh L k) F z ≤ A := by
  let ε := (A - alpha F) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hA)
  have ht := refiningMesh_refines.2.2.2.2.2.2
  have htwo : (2 : ℝ) < 4 * Real.pi := by linarith [Real.pi_gt_three]
  have h₂ : ∀ᶠ k : ℕ in atTop, 2 ≤ (refiningMesh k).rate :=
    (ht.eventually (Ioi_mem_nhds htwo)).mono fun _ hk => (Set.mem_Ioi.mp hk).le
  have hT : ∀ᶠ k : ℕ in atTop, fullPower F (refiningMesh k).rate ≤ alpha F + ε :=
    (tendsto_fullPower_hawking F ht).eventually_le_const (lt_add_of_pos_right _ hε)
  filter_upwards [h₂, hT] with k hk htemp
  obtain ⟨Mmin, hbound⟩ := eventually_mainMassRate_le_fullPower F hk (degreeLines k)
    (meshReciprocal_bounds k).1 (show 0 < (k : ℝ) + 2 by positivity) hb hm hε
  refine ⟨Mmin, fun L D hM z hz => ?_⟩
  have h := hbound (D.mesh L k) hM Finset.Subset.rfl le_rfl le_rfl rfl z hz
  dsimp [ε] at htemp h
  linarith only [htemp, h]

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}

/-- One fixed-stage dyad floor supplies the cap on every live key of
that dyad, with the literal unmodified stationary mesh. -/
theorem eventually_liveFixedStage_mainMassRate_cap {b m A : ℝ}
    (hb : 0 < b) (hm : 0 < m) (hA : alpha F < A) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ l : Live B, l.val.1 = j →
      ∀ (L : LivePartnerLayout B.clock.s l.val) (D : StageDesign),
        ∀ z ∈ Icc b m, z ^ 2 * mainMassRate (D.mesh L k) F z ≤ A := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [eventually_fixedStage_mainMassRate_cap F hb hm hA] with k hk
  obtain ⟨Mmin, hM⟩ := hk
  filter_upwards [hr.eventually_ge_atTop (Mmin / 0.45)] with j hj l hl L D
  have hmass := l.property.2.1.1
  change 0.45 * r l.val.1 ≤ l.val.2.1 at hmass
  rw [hl] at hmass
  have hprice : Mmin ≤ l.val.2.1 := by
    have h := (div_le_iff₀ (show 0 < (0.45 : ℝ) by norm_num)).mp hj
    linarith only [h, hmass]
  exact hM L D hprice

variable (D : ℕ → StageDesign)
  (accept : ∀ (k : ℕ) (l : Live B) (L : LivePartnerLayout B.clock.s l.val),
    RoundedContact B l L k (D k) → Prop)

/-- Include the Page cap in the common stage readiness. Each contact
keeps its original certificate and each dyadic tuple keeps its joint
certificate. The cap holds on the actual selected opening inputs. -/
theorem exists_roundedTail_joint_mainMassRate_cap (hmesh : mesh B.clock.s) {b m A : ℝ}
    (hb : 0 < b) (hm : 0 < m) (hA : alpha F < A)
    (joint : ∀ k j : ℕ, RoundedDyad D accept k j → Prop)
    (supply : ∀ k, ∀ᶠ j : ℕ in atTop, ∃ E : RoundedDyad D accept k j, joint k j E) :
    ∃ P : RoundedTail D accept,
      (∀ j (hj : P.floor ≤ j), joint (P.stage j) j (P.dyad D accept j hj)) ∧
      ∀ᶠ j : ℕ in atTop, ∀ (l : Live B) (_ : l.val.1 = j) (hl : P.floor ≤ l.val.1),
        ∀ z ∈ Icc b m, z ^ 2 * mainMassRate (P.inputs l hl).d F z ≤ A := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (eventually_liveFixedStage_mainMassRate_cap (B := B) hb hm hA)
  let cap (k j : ℕ) : Prop := ∀ l : Live B, l.val.1 = j →
    ∀ (L : LivePartnerLayout B.clock.s l.val), ∀ z ∈ Icc b m,
      z ^ 2 * mainMassRate ((D k).mesh L k) F z ≤ A
  have hready (k : ℕ) : ∀ᶠ j : ℕ in atTop, K ≤ k → cap k j := by
    by_cases hk : K ≤ k
    · exact (hK k hk).mono fun j hj _ l hl L => hj l hl L (D k)
    · exact Eventually.of_forall fun _ h => (hk h).elim
  let jointCap (k j : ℕ) (E : RoundedDyad D accept k j) : Prop :=
    joint k j E ∧ (K ≤ k → cap k j)
  have hs (k : ℕ) : ∀ᶠ j : ℕ in atTop, ∃ E : RoundedDyad D accept k j, jointCap k j E := by
    filter_upwards [supply k, hready k] with j hj hc
    obtain ⟨E, hE⟩ := hj
    exact ⟨E, hE, hc⟩
  obtain ⟨P, hP⟩ := exists_roundedTail_joint D accept hmesh jointCap hs
  refine ⟨P, fun j hj => (hP j hj).1, ?_⟩
  filter_upwards [tendsto_atTop.mp P.cofinal K] with j hk l hl hfloor z hz
  subst j
  rw [P.inputs_mesh l hfloor]
  exact (hP l.val.1 hfloor).2 hk l rfl (P.layout l hfloor) z hz

/-- The registered table uses the mesh of the selected rounded input.
This cap can be passed directly to the Page coverage of its openings. -/
theorem roundedFamily_mainMassRate_cap {b m A : ℝ}
    (P : RoundedTail D accept) (defaults : EarlyRoundedDefaults P)
    {copies : ℕ} (charts : PhysicalShapeDyads.Family B copies) (copy : Fin copies)
    (hfloor : charts.floor ≤ B.clock.s.floor)
    (hcap : ∀ᶠ j : ℕ in atTop, ∀ (l : Live B) (_ : l.val.1 = j) (hl : P.floor ≤ l.val.1),
      ∀ z ∈ Icc b m, z ^ 2 * mainMassRate (P.inputs l hl).d F z ≤ A) :
    ∀ᶠ j : ℕ in atTop, ∀ (l : Live B) (_ : l.val.1 = j),
      ∀ z ∈ Icc b m,
        z ^ 2 * mainMassRate (((P.family defaults charts copy hfloor).table).atKey l).d F z ≤ A := by
  filter_upwards [eventually_ge_atTop P.floor, hcap] with j hj hc l hl z hz
  have hlate : P.floor ≤ l.val.1 := hl.symm ▸ hj
  change z ^ 2 * mainMassRate ((P.family defaults charts copy hfloor).atKey l).d F z ≤ A
  rw [P.family_atKey defaults charts copy hfloor l hlate]
  exact hc l hl hlate z hz

end QG.Scalar.Microscopic.PhysicalCompactRate
