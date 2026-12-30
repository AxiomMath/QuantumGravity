import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalCompactRateCap
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalRetainedPage

/-! The compact visit design of a fixed rounded stationary stage. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH.IdleLaw (Opening Table Live)
open scoped Classical Topology

namespace QG.Scalar.Microscopic.PhysicalCutCenter

open PhysicalShiftedWindow PhysicalStationaryOpening
open QG.Scalar.Records (refiningMesh mem_degreeLines)
open private meshReciprocal meshReciprocal_bounds from QG.Scalar.BlackHoles.Records.Histories.Mesh

/-- The original refining mesh supplies the exact angular list and
shell rate. The stationary band and the cutoff buffer use its stage. -/
def fixedStageCompactDesign (k : ℕ) (maxTime : ℝ) (hmax : 0 < maxTime) : CompactDesign where
  modes := (refiningMesh k).list
  xLower := meshReciprocal k / 2
  frequencyLower := meshReciprocal k
  frequencyUpper := (k : ℝ) + 2
  rateLower := (refiningMesh k).rate
  rateUpper := (refiningMesh k).rate
  modeCount := ((refiningMesh k).list.card : ℝ)
  bandwidth := (k : ℝ) + 2 - meshReciprocal k
  maxTime := maxTime
  margin := meshReciprocal k / 4
  xLower_pos := half_pos (meshReciprocal_bounds k).1
  xLower_le := by linarith only [(meshReciprocal_bounds k).2]
  frequencyLower_pos := (meshReciprocal_bounds k).1
  frequency_order := by linarith only [(meshReciprocal_bounds k).2, Nat.cast_nonneg (α := ℝ) k]
  rateLower_pos := (refiningMesh k).positive.2.2.2.2.2.1
  rate_order := le_rfl
  modeCount_nonneg := Nat.cast_nonneg _
  bandwidth_pos := by linarith only [(meshReciprocal_bounds k).2, Nat.cast_nonneg (α := ℝ) k]
  maxTime_pos := hmax
  margin_pos := div_pos (meshReciprocal_bounds k).1 (by norm_num)

variable {F : Barrier} {c : Constants} {x : Realized c} {f : Factors x} {v : Field x}
  {J : ℝ} {B : QG.Canonical.BH.System v f J F} {s : IdleLaw.Setting}

/-- A fixed stage has its literal period perturbation and buffered
main-range cutoff on the original rounded mesh. -/
theorem fixedStage_mesh_visit_margins {S : Schedule} {k : ℕ} {maxTime : ℝ}
    (hmax : 0 < maxTime) (L : LivePartnerLayout S s) (D : StageDesign) :
    (D.mesh L k).ε = 1 / ((k : ℝ) + 2) / 4 ∧
      (D.mesh L k).x₀ + 2 * (fixedStageCompactDesign k maxTime hmax).margin =
        1 / ((k : ℝ) + 2) := by
  refine ⟨rfl, ?_⟩
  change meshReciprocal k / 2 + 2 * (meshReciprocal k / 4) = meshReciprocal k
  ring

/-- The measured (normalized) entry is the only remaining inequality
for the compact design fit of an opening at this fixed stage. -/
theorem fixedStage_visitDesignFit {S : Schedule} {k : ℕ} {maxTime : ℝ}
    (hmax : 0 < maxTime) (P : Opening B s) (L : LivePartnerLayout S s) (D : StageDesign)
    (hmesh : P.d = D.mesh L k) (hentry : 1 / ((k : ℝ) + 2) ≤ IdleLaw.mass s P.initial / s.2.1) :
    VisitDesignFit (fixedStageCompactDesign k maxTime hmax) P := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [hmesh]
  all_goals try exact le_rfl
  · rwa [(fixedStage_mesh_visit_margins hmax L D).2]

/-- If a key of a rounded tail is at the comparison stage, its table
opening has exactly that stage's mesh and layout. -/
theorem roundedFamily_fixedStage_mesh {D : ℕ → StageDesign}
    {accept : ∀ (k : ℕ) (l : Live B) (L : LivePartnerLayout B.clock.s l.val),
      RoundedContact B l L k (D k) → Prop}
    (A : RoundedTail D accept) (defaults : EarlyRoundedDefaults A)
    {copies : ℕ} (charts : PhysicalShapeDyads.Family B copies) (copy : Fin copies)
    (hfloor : charts.floor ≤ B.clock.s.floor) (a : Live B) (ha : A.floor ≤ a.val.1)
    {k : ℕ} (hk : A.stage a.val.1 = k) :
    ((A.family defaults charts copy hfloor).table.atKey a).d = (D k).mesh (A.layout a ha) k := by
  change ((A.family defaults charts copy hfloor).atKey a).d = _
  rw [A.family_atKey defaults charts copy hfloor a ha, A.inputs_mesh, hk]

/-- The exact measured entry transfer used by the fixed-stage design.
The denominator is the setting mass of the same live key. -/
theorem measured_visit_entry_lower (T : Table B) (a : Live B) (i : Bool)
    {R η ε m : ℝ} (hR : 0 < R) (hm : 0 ≤ m)
    (htotal : |a.val.2.1 / R - 1| ≤ η)
    (hentry : |IdleLaw.mass a.val (T.atKey a).initial / R -
      QG.Canonical.BH.atExhaustion B.pair F i| ≤ ε)
    (hlower : m * (1 + η) ≤ QG.Canonical.BH.atExhaustion B.pair F i - ε) :
    m ≤ IdleLaw.mass a.val (T.atKey a).initial / a.val.2.1 := by
  have hM : 0 < a.val.2.1 :=
    (mul_pos (by norm_num : (0 : ℝ) < 0.45) (by unfold r; positivity)).trans_le a.property.2.1.1
  have htotal' := (abs_le.mp htotal).2
  have hentry' := (abs_le.mp hentry).1
  apply (le_div_iff₀ hM).mpr
  apply (div_le_div_iff_of_pos_right hR).mp
  rw [mul_div_assoc]
  have h := mul_le_mul_of_nonneg_left
    (show a.val.2.1 / R ≤ 1 + η by linarith only [htotal']) hm
  linarith only [h, hentry', hlower]

/-- A cofinal stationary stage eventually has an angular line outside
every single fixed compact visit list. -/
theorem eventually_cofinalStage_modes_not_subset {stage : ℕ → ℕ}
    (hstage : Tendsto stage atTop atTop) (S : CompactDesign) :
    ∀ᶠ j : ℕ in atTop, ¬ (refiningMesh (stage j)).list ⊆ S.modes := by
  let degrees := insert 0 (S.modes.image ModeIndex.degree)
  let n := degrees.max' (Finset.insert_nonempty _ _)
  let mode : ModeIndex := ⟨.scalar, n + 1, 0, fun h => (h rfl).elim⟩
  have hmode : mode ∉ S.modes := by
    intro hi
    have hn : n + 1 ≤ n :=
      Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ModeIndex.degree hi))
    omega
  filter_upwards [tendsto_atTop.mp hstage (n + 1)] with j hj hfit
  exact hmode (hfit ((mem_degreeLines (stage j) mode).mpr hj))

end QG.Scalar.Microscopic.PhysicalCutCenter
