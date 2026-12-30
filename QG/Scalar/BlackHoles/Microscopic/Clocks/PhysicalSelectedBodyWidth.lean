import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryBodyHeight
import QG.Scalar.BlackHoles.Microscopic.Residence.RoundedStageTable

/-! One physical body width for the actual stage design, shell and ports. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.Canonical.BH.IdleLaw (Feed Live)
namespace QG.Scalar.Microscopic.PhysicalSelectedBodyWidth

open PhysicalStationaryOpening (Family StageDesign RoundedContact roundedCutoffExponent)
open PhysicalStationaryBodyHeight (height height_ge_geometry height_ge_ports)
open private roundedCutoffExponent_pos eventually_roundedCutoffExponent_le from QG.Scalar.BlackHoles.Microscopic.Residence.RoundedStageTable

/-- Retain the old travelling height, half-budget for the normalized
filling, and the strict stored margins at the actual mesh width. -/
def width (k : ℕ) (D : StageDesign) (shellCount : ℝ) : ℝ :=
  max (max (height k) (2 * max 2 shellCount)) (max 393 (D.C + 1))

theorem height_le_width (k : ℕ) (D : StageDesign) (shellCount : ℝ) :
    height k ≤ width k D shellCount :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem width_ge_fill (k : ℕ) (D : StageDesign) (shellCount : ℝ) :
    2 * max 2 shellCount ≤ width k D shellCount :=
  (le_max_right _ _).trans (le_max_left _ _)

theorem filling_le_half_width (k : ℕ) (D : StageDesign) (shellCount : ℝ) :
    max 2 shellCount ≤ width k D shellCount / 2 := by
  linarith only [width_ge_fill k D shellCount]

theorem width_gt_ports (k : ℕ) (D : StageDesign) (shellCount : ℝ) :
    (392 : ℝ) < width k D shellCount :=
  (by norm_num : (392 : ℝ) < 393).trans_le ((le_max_left _ _).trans (le_max_right _ _))

theorem width_gt_mesh (k : ℕ) (D : StageDesign) (shellCount : ℝ) :
    D.C < width k D shellCount :=
  (lt_add_of_pos_right _ zero_lt_one).trans_le ((le_max_right _ _).trans (le_max_right _ _))

private theorem width_pos (k : ℕ) (D : StageDesign) (shellCount : ℝ) : 0 < width k D shellCount :=
  (by norm_num : (0 : ℝ) ≤ 392).trans_lt (width_gt_ports k D shellCount)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {b : Radius} {p : Body.Calibration b}

/-- The rounded contact uses the physical six-pair ports and the literal
mesh constant of its input design. -/
theorem contact_bounds {l : Live B} {L : LivePartnerLayout B.clock.s l.val}
    {k : ℕ} {D : StageDesign} (E : RoundedContact B l L k D) (shellCount : ℝ) :
    7 * E.inputs.ports.C < width k D shellCount ∧
      E.inputs.d.C < width k D shellCount ∧ 3 * E.inputs.d.high + 4 ≤ width k D shellCount := by
  have hPorts : E.inputs.ports.C = 56 := by
    change partnerPortWindowConstant 6 = (56 : ℝ)
    norm_num [partnerPortWindowConstant]
  have hMesh : E.inputs.d.C = D.C := rfl
  have hHigh : E.inputs.d.high = (k : ℝ) + 2 := rfl
  rw [hPorts, hMesh, hHigh]
  exact ⟨by simpa only [show (7 * 56 : ℝ) = 392 by norm_num] using width_gt_ports k D shellCount, width_gt_mesh k D shellCount,
    (height_ge_ports k).trans (height_le_width k D shellCount)⟩

/-- Transfer the same three inequalities to the actual table opening at
its selected contact. -/
theorem opening_bounds (A : Family B) {l : Live B}
    {L : LivePartnerLayout B.clock.s l.val} {k : ℕ} {D : StageDesign}
    (E : RoundedContact B l L k D) (hE : A.atKey l = E.inputs) (shellCount : ℝ) :
    let P := A.table.atKey l
    7 * P.ports.C < width k D shellCount ∧
      P.d.C < width k D shellCount ∧ 3 * P.d.high + 4 ≤ width k D shellCount := by
  change 7 * (A.atKey l).ports.C < _ ∧ (A.atKey l).d.C < _ ∧ 3 * (A.atKey l).d.high + 4 ≤ _
  rw [hE]
  exact contact_bounds E shellCount

/-- All fixed-width geometric requirements are paid before selecting the
dyad. Keeping the last inequality controls the width of the chosen stages. -/
structure Ready (B : QG.Canonical.BH.System w f J F) (τ : ℝ)
    (k : ℕ) (D : StageDesign) (shellCount : ℝ) (j : ℕ) : Prop where
  scalarFloor : 25 ≤ j
  widthBound : width k D shellCount ≤ r j ^ roundedCutoffExponent k
  keys : ∀ l : Live B, l.val.1 = j →
    PhysicalPolygonResidualSupport.Windows l.val (width k D shellCount) ∧
    PhysicalLargeBodyOpening.Geometry (s := l.val) τ (width k D shellCount) (width k D shellCount / 2)

/-- At each fixed design and shell count the chosen width is eventually
eligible for the rounded selection at every live key of the dyad. -/
theorem eventually_ready_uniform (calibration : Body.Calibration b)
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1) (k : ℕ) (D : StageDesign) (shellCount : ℝ) :
    ∀ᶠ j in atTop, ∀ {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
      (B : QG.Canonical.BH.System w f J F), Ready B τ k D shellCount j := by
  let C := width k D shellCount
  have hC : 22 ≤ C := (height_ge_geometry k).trans (height_le_width k D shellCount)
  obtain ⟨M, _, hM⟩ := PhysicalLargeBodyThreshold.geometry calibration hτ hτ' hC
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hCpos : 0 < C := width_pos k D shellCount
  have hSub : subpower atTop r (fun _ => C) 0 := by
    intro ε hε
    filter_upwards [((tendsto_rpow_atTop hε).comp hr).eventually_ge_atTop C] with j hj
    simpa only [Function.comp_apply, zero_add, abs_of_pos hCpos] using hj
  filter_upwards [eventually_ge_atTop (25 : ℕ),
    ((tendsto_rpow_atTop (roundedCutoffExponent_pos k)).comp hr).eventually_ge_atTop C,
    PhysicalPolygonResidualSupport.eventually_windows hSub,
    ((tendsto_rpow_atTop (show (0 : ℝ) < 9 / 10 by norm_num)).comp hr).eventually_ge_atTop M]
    with j hj hWidth hWin hGeo
  intro w f J F B
  refine ⟨hj, hWidth, fun l hl => ⟨hWin l.val hl, hM ?_⟩⟩
  change M ≤ r l.val.1 ^ (9 / 10 : ℝ)
  simpa only [Function.comp_apply, hl] using hGeo

theorem eventually_ready (calibration : Body.Calibration b)
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1) (k : ℕ) (D : StageDesign) (shellCount : ℝ) :
    ∀ᶠ j in atTop, Ready B τ k D shellCount j :=
  (eventually_ready_uniform (x := x) calibration hτ hτ' k D shellCount).mono
    fun _ h => h B

/-- The bound carried by the same selected stages supplies subpower
control even when the design constant and shell count vary with stage. -/
theorem eventually_width_le {stage : ℕ → ℕ} {D : ℕ → StageDesign} {shellCount : ℕ → ℝ}
    (hStage : Tendsto stage atTop atTop)
    (hWidth : ∀ᶠ j in atTop, width (stage j) (D (stage j)) (shellCount (stage j)) ≤
      r j ^ roundedCutoffExponent (stage j)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, width (stage j) (D (stage j)) (shellCount (stage j)) ≤ r j ^ ε := by
  filter_upwards [hWidth, eventually_roundedCutoffExponent_le hStage hε] with j hj hExp
  exact hj.trans (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hExp)

/-- Pass the geometry and residual windows to the very same width in the
feed. Only the late tail is required. -/
theorem eventually_feed_windows_separation {τ : ℝ} {stage : ℕ → ℕ}
    {D : ℕ → StageDesign} {shellCount : ℕ → ℝ}
    (A : Family B) (G : ∀ l : Live B, Feed p (A.table.atKey l))
    (hReady : ∀ᶠ j in atTop, Ready B τ (stage j) (D (stage j)) (shellCount (stage j)) j)
    (hC : ∀ᶠ j in atTop, ∀ l : Live B, l.val.1 = j →
      (G l).bodies.C = width (stage j) (D (stage j)) (shellCount (stage j))) :
    ∀ᶠ j in atTop, ∀ l : Live B, l.val.1 = j →
      PhysicalPolygonResidualSupport.Windows l.val (G l).bodies.C ∧
      ∀ m, threshold l.val < mass l.val m → LargeBodyReads.Separation l.val (mass l.val m) (G l).bodies.C := by
  filter_upwards [hReady, hC] with j hj hEq l hl
  rw [hEq l hl]
  obtain ⟨hw, hg⟩ := hj.keys l hl
  exact ⟨hw, fun m hm => hg.separation ⟨m, hm⟩⟩

/-- The original `Link.bodyBandScale` field follows on this feed from the
carried cutoff inequality. -/
theorem eventually_feed_bandScale {τ : ℝ} {stage : ℕ → ℕ} {D : ℕ → StageDesign} {shellCount : ℕ → ℝ}
    (A : Family B) (G : ∀ l : Live B, Feed p (A.table.atKey l)) (hStage : Tendsto stage atTop atTop)
    (hReady : ∀ᶠ j in atTop, Ready B τ (stage j) (D (stage j)) (shellCount (stage j)) j)
    (hC : ∀ᶠ j in atTop, ∀ l : Live B, l.val.1 = j →
      (G l).bodies.C = width (stage j) (D (stage j)) (shellCount (stage j))) :
    ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ l : Live B, l.val.1 = j → (G l).bodies.C ≤ r j ^ ε := by
  intro ε hε
  filter_upwards [eventually_width_le hStage (hReady.mono fun _ h => h.widthBound) hε, hC] with j hj hEq l hl
  simpa only [hEq l hl] using hj

/-- The old travelling height fits the chosen width, so the original
`Link.cover` proof applies to the selected table and its actual feed. -/
theorem eventually_feed_cover {stage : ℕ → ℕ} {D : ℕ → StageDesign} {shellCount : ℕ → ℝ}
    (A : Family B) (G : ∀ l : Live B, Feed p (A.table.atKey l))
    (h : ∀ᶠ j in atTop, ∀ l : Live B, l.val.1 = j →
      (A.table.atKey l).d.high = (stage j : ℝ) + 2 ∧
      (G l).bodies.C = width (stage j) (D (stage j)) (shellCount (stage j))) :
    ∀ᶠ j in atTop, ∀ l : Live B, l.val.1 = j →
      let P := A.table.atKey l
      TravelHeight.Covers P.d P.initial P.join.χ (G l).bodies.C := by
  apply PhysicalStationaryTravelCover.eventually_feed_cover A G
  filter_upwards [h] with j hj l hl
  rw [(hj l hl).1, (hj l hl).2]
  exact (height_ge_ports (stage j)).trans (height_le_width _ _ _)

end QG.Scalar.Microscopic.PhysicalSelectedBodyWidth
