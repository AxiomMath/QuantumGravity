import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalCofinalVisitSelection
import QG.Scalar.BlackHoles.Binding.Receipts.EntranceLoad

/-! The arrival inputs of the original selected rounded stationary table. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open QG.ScalarModel.BH (Barrier Tag Letters Sides active r total sigmaRate mesh)
open QG.ScalarModel.BH.IdleLaw (key)
open QG.Canonical.BH (oldEntropy sourceEnd extinction muLaw startTime)
open QG.Canonical.BH.IdleLaw (Live Table activeKey actualAt arrive)
open QG.Scalar.Microscopic (LivePartnerLayout)
open QG.Scalar.Microscopic.PhysicalStationaryOpening
open QG.Scalar.Microscopic.PhysicalCutCenter
open scoped Classical Topology

namespace QG.Scalar.Microscopic.PhysicalArrival

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {D : ℕ → StageDesign}
  {accept : ∀ (k : ℕ) (a : Live B) (L : LivePartnerLayout B.clock.s a.val),
    RoundedContact B a L k (D k) → Prop}

variable (A : RoundedTail D accept) (defaults : EarlyRoundedDefaults A)
  {copies : ℕ} (charts : PhysicalShapeDyads.Family B copies) (copy : Fin copies)
  (hfloor : charts.floor ≤ B.clock.s.floor)

local notation "T₀" => Family.table (A.family defaults charts copy hfloor)

theorem roundedTable_stage_mesh (a : Live B) (h : A.floor ≤ a.val.1) :
    ((T₀).atKey a).d.C = (D (A.stage a.val.1)).C := by
  change ((A.family defaults charts copy hfloor).atKey a).d.C = _
  rw [A.family_atKey defaults charts copy hfloor a h, A.inputs_mesh a h]
  rfl

theorem roundedTable_entrance_count (a : Live B) (h : A.floor ≤ a.val.1) :
    ((T₀).atKey a).orient = (A.select a h).val.entrance.orient := by
  change ((A.family defaults charts copy hfloor).atKey a).entrance.orient = _
  rw [A.family_atKey defaults charts copy hfloor a h]
  rfl

/-- Use the mesh constant of the exact selected contact at each live key. -/
theorem eventually_roundedTable_grid
    (hstage : ∀ᶠ j : ℕ in atTop, (D (A.stage j)).C ≤ r j ^ (1/5 : ℝ)) :
    ∀ᶠ j : ℕ in atTop, ∀ a : Live B, a.val.1 = j →
      ((T₀).atKey a).d.C ≤ r j ^ (1/5 : ℝ) := by
  filter_upwards [eventually_ge_atTop A.floor, hstage] with j hj hs a ha
  subst j
  rw [roundedTable_stage_mesh A defaults charts copy hfloor a hj]
  exact hs

/-- The same cofinal selection pays the mesh threshold at each fixed stage,
as well as the original joint certificate and the Page visit thresholds. -/
theorem exists_cofinalVisitReady_arrival_mesh (i : Bool) {maxTime : ℝ} (hmax₀ : 0 < maxTime)
    (hmax : QG.Canonical.BH.Page.pageDate B.pair F i - sourceEnd B.pair i < maxTime)
    (hmesh : mesh B.clock.s)
    (joint : ∀ k j : ℕ, RoundedDyad D accept k j → Prop)
    (supply : ∀ k, ∀ᶠ j : ℕ in atTop, ∃ E : RoundedDyad D accept k j, joint k j E) :
    ∃ (C : CofinalVisitParameters B i) (A : RoundedTail D accept),
      (∀ j (hj : A.floor ≤ j), joint (A.stage j) j (A.dyad D accept j hj)) ∧
      Nonempty (CofinalVisitReady C A maxTime hmax₀) ∧
      (∀ᶠ j : ℕ in atTop, (D (A.stage j)).C ≤ r j ^ (1/5 : ℝ)) := by
  let jointGrid (k j : ℕ) (E : RoundedDyad D accept k j) : Prop :=
    joint k j E ∧ (D k).C ≤ r j ^ (1/5 : ℝ)
  have hdyad : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hmeshScale : Tendsto (fun j : ℕ => r j ^ (1/5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/5)).comp hdyad
  have hsupply (k : ℕ) : ∀ᶠ j : ℕ in atTop, ∃ E : RoundedDyad D accept k j, jointGrid k j E := by
    filter_upwards [supply k, hmeshScale.eventually_ge_atTop (D k).C] with j hj hC
    obtain ⟨E, hE⟩ := hj
    exact ⟨E, hE, hC⟩
  obtain ⟨C, A, hjoint, hready⟩ := exists_roundedTail_cofinalVisitReady i hmax₀ hmax hmesh jointGrid hsupply
  refine ⟨C, A, fun j hj => (hjoint j hj).1, hready, ?_⟩
  filter_upwards [eventually_ge_atTop A.floor] with j hj
  exact (hjoint j hj).2


theorem oldEntropy_at_load_le_exhaustion (i : Bool) :
    0 ≤ oldEntropy B.pair F i 120 ∧
      oldEntropy B.pair F i 120 ≤ oldEntropy B.pair F i (sourceEnd B.pair i) := by
  have htime : (120 : ℝ) ≤ sourceEnd B.pair i := by
    linarith only [(Barriers.sourceEnd_bounds B.pair i).1]
  have hstop : sourceEnd B.pair i < extinction B.pair F i :=
    Barriers.sourceEnd_before_extinction B.pair F i (by linarith only [Barriers.alpha_mesh_lt F])
  have hnonneg {u v : ℝ} (h : u ≤ v) (hv : v ≤ sourceEnd B.pair i) :
      0 ≤ ∫ y in u..v, sigmaRate F / muLaw B.pair F i y :=
    intervalIntegral.integral_nonneg h fun y hy =>
      div_nonneg (Barriers.sigmaRate_pos F).le
        (Barriers.mass_pos B.pair F i (hy.2.trans_lt (hv.trans_lt hstop))).le
  constructor
  · have he := Barriers.oldEntropy_integral B.pair F i (show 0 ≤ (120 : ℝ) by norm_num)
      htime (htime.trans_lt hstop)
    rw [Barriers.oldEntropy_initial, sub_zero] at he
    rw [← he]
    exact hnonneg (by norm_num) htime
  · have he := Barriers.oldEntropy_integral B.pair F i htime le_rfl hstop
    exact sub_nonneg.mp (he ▸ hnonneg htime le_rfl)

open private sourceLabels_mono from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalArrival

/-- A count on the original selected entrance at the key mass converts
to the orientation hypothesis on the measured source labels at radius R. -/
theorem eventually_roundedTable_orientation (i : Bool) {S : ℝ}
    (hS₀ : 0 ≤ S) (hS : S ≤ oldEntropy B.pair F i (sourceEnd B.pair i))
    (hcount : ∀ δ > (0 : ℝ), ∃ ζ > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∀ l ∈ sourceLabels B i R ζ, ∀ (hk : activeKey B (key l)) (hj : A.floor ≤ l.1),
        Real.log (A.select ⟨key l, hk⟩ hj).val.entrance.orient ≤
          (total l)^2 * (S + δ)) :
    ∀ ε > (0 : ℝ), ∃ ζ > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∀ l ∈ sourceLabels B i R ζ, ∀ hk : activeKey B (key l),
      Real.log ((T₀).atKey ⟨key l, hk⟩).orient ≤
        R^2 * (oldEntropy B.pair F i (sourceEnd B.pair i) + ε) := by
  intro ε hε
  obtain ⟨ζ₀, hζ₀, hcount'⟩ := hcount (ε/2) (half_pos hε)
  let a := S + ε/2
  have ha : 0 < a := add_pos_of_nonneg_of_pos hS₀ (half_pos hε)
  let ζ : ℝ := min ζ₀ (min 1 (ε / (6*a)))
  have hζ : 0 < ζ := lt_min hζ₀ (lt_min zero_lt_one (div_pos hε (by positivity)))
  have hζ₁ : ζ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hζa : ζ * (6*a) ≤ ε := (le_div_iff₀ (by positivity)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  have hscale : (1+ζ)^2 * a ≤ oldEntropy B.pair F i (sourceEnd B.pair i) + ε := by
    have hζ₂ : ζ^2 ≤ ζ := by nlinarith only [mul_nonneg hζ.le (sub_nonneg.mpr hζ₁)]
    have hb := mul_le_mul_of_nonneg_right (show (1+ζ)^2 ≤ 1 + 3*ζ by nlinarith only [hζ₂]) ha.le
    have hprod : 3*ζ*a ≤ ε/2 := by nlinarith only [hζa]
    calc
      _ ≤ (1 + 3*ζ)*a := hb
      _ = a + 3*ζ*a := by ring
      _ ≤ _ := by
        dsimp only [a] at hprod ⊢
        linarith only [hprod, hS]
  refine ⟨ζ, hζ, ?_⟩
  filter_upwards [hcount', eventually_gt_atTop (4 * r A.floor),
    eventually_gt_atTop (0 : ℝ)] with R hcountR hlate hR l hl hk
  have hj : A.floor ≤ l.1 := by
    by_contra! h
    have hr : r l.1 ≤ r A.floor := pow_le_pow_right₀ (by norm_num) h.le
    linarith only [hl.2.1.1, hlate, hr]
  rw [roundedTable_entrance_count A defaults charts copy hfloor ⟨key l, hk⟩ hj]
  have hbound := hcountR l (sourceLabels_mono i R (min_le_left _ _) hl) hk hj
  have htotal : total l ≤ R * (1+ζ) := by
    have hupper := (abs_le.mp hl.2.2.2.1).2
    have hdiv : total l / R ≤ 1+ζ := by linarith only [hupper]
    exact ((div_le_iff₀ hR).mp hdiv).trans_eq (mul_comm _ _)
  have hprice : 0 ≤ total l := (mul_nonneg (by norm_num) (by unfold r; positivity)).trans hk.2.1.1
  have hsq : (total l)^2 ≤ (R * (1+ζ))^2 := pow_le_pow_left₀ hprice htotal 2
  calc
    _ ≤ (total l)^2 * a := hbound
    _ ≤ (R * (1+ζ))^2 * a := mul_le_mul_of_nonneg_right hsq ha.le
    _ = R^2 * ((1+ζ)^2 * a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hscale (sq_nonneg R)


/-- The original load controls the selected orientation count when its
full entrance space embeds into the finite old register of that load. -/
theorem log_orientation_of_originalLoad {R ε δ : ℝ} {i : Bool}
    {Occ : QG.Canonical.BH.Occupation B} {h : R ≥ Occ.first}
    {frame : Sides x R} {cut : Submodule ℂ frame.Z.E} [cut.HasOrthogonalProjection]
    {n : ℕ} {sections : Fin n → frame.Z.E} {d : QG.ScalarModel.BH.Driven.Mesh} {s₀ : ℕ}
    (L : QG.Scalar.Binding.OrderedEntrance.LoadInputs frame cut Occ i h d s₀ ε δ sections)
    {s : QG.ScalarModel.BH.IdleLaw.Setting} {ds : QG.ScalarModel.BH.IdleLaw.Mesh s} (U : Entrance B ds)
    (intoOld : Iso (Dits U.orient) (Dits L.old)) :
    Real.log U.orient ≤ R^2 * (oldEntropy B.pair F i 120 + ε) := by
  have hcard : U.orient ≤ L.old := by
    simpa only [Dits, finrank_euclideanSpace_fin] using
      LinearMap.finrank_le_finrank_of_injective intoOld.injective
  have hlog : Real.log U.orient ≤ Real.log L.old := by
    by_cases hU : U.orient = 0
    · rw [hU, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hU)) (Nat.cast_le.mpr hcard)
  exact (hlog.trans ((le_max_left _ _).trans L.cost)).trans_eq (mul_comm _ _)

/-- Consume the mesh readiness and measured-key count on the exact
rounded table in the canonical arrival theorem. -/
theorem eventually_arrive_roundedTable (Occ : QG.Canonical.BH.Occupation B) (i : Bool) {S : ℝ}
    (hS₀ : 0 ≤ S) (hS : S ≤ oldEntropy B.pair F i (sourceEnd B.pair i))
    (hσ : sigmaRate F ≤ 0.0036)
    (hstage : ∀ᶠ j : ℕ in atTop, (D (A.stage j)).C ≤ r j ^ (1/5 : ℝ))
    (hcount : ∀ δ > (0 : ℝ), ∃ ζ > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∀ l ∈ sourceLabels B i R ζ, ∀ (hk : activeKey B (key l)) (hj : A.floor ≤ l.1),
        Real.log (A.select ⟨key l, hk⟩ hj).val.entrance.orient ≤
          (total l)^2 * (S + δ))
    (hsource : ∀ η > (0 : ℝ), ∀ q > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ h : R ≥ Occ.first,
      ∀ a : Letters.E, ‖a‖ = 1 →
        1 - R ^ (-q) ≤ (B.Y.μ (startTime B R) (actualAt Occ i h (startTime B R) a)).real
          (sourceLabels B i R η)) :
    ∀ ε > (0 : ℝ), ∀ q > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ h : R ≥ Occ.first,
      arrive (T := T₀) Occ i h (R ^ (-q)) ε :=
  arrive_eventually Occ T₀ i (C := 1) zero_le_one hσ
    (by simpa only [one_mul] using eventually_roundedTable_grid A defaults charts copy hfloor hstage)
    (eventually_roundedTable_orientation A defaults charts copy hfloor i hS₀ hS hcount) hsource

end QG.Scalar.Microscopic.PhysicalArrival
