import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryTravelCover
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLargeBodyThreshold
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonResidualSupport

/-! The height needed by the stationary travel cover can be fixed
at every stage before the cofinal mesh is selected. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.Canonical.BH.IdleLaw (Feed Live)

namespace QG.Scalar.Microscopic.PhysicalStationaryBodyHeight

/-- One height for the prescribed travel bands and the body geometry. -/
def height (k : ℕ) : ℝ := 32 + 3 * k

theorem height_ge_geometry (k : ℕ) : 22 ≤ height k := by
  unfold height
  linarith only [Nat.cast_nonneg (α := ℝ) k]

theorem height_ge_ports (k : ℕ) : 3 * ((k : ℝ) + 2) + 4 ≤ height k := by
  unfold height
  linarith

theorem height_pos (k : ℕ) : 0 < height k :=
  (by norm_num : (0 : ℝ) < 22).trans_le (height_ge_geometry k)

theorem eventually_height {stage : ℕ → ℕ}
    (subpower : ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, (stage j : ℝ) ≤ r j ^ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, height (stage j) ≤ r j ^ ε := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hg := (tendsto_rpow_atTop (half_pos hε)).comp hr
  filter_upwards [subpower (ε / 2) (half_pos hε), hg.eventually_ge_atTop 8] with j hj ht
  change (8 : ℝ) ≤ r j ^ (ε / 2) at ht
  unfold height
  have hR : 0 < r j := by unfold r; positivity
  have hp : (r j ^ (ε / 2)) ^ 2 = r j ^ ε := by
    rw [← Real.rpow_mul_natCast hR.le]
    norm_num
  rw [← hp]
  nlinarith only [hj, ht, mul_nonneg (sub_nonneg.mpr ht)
    (show 0 ≤ r j ^ (ε / 2) + 5 by linarith)]

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b}

theorem eventually_geometry (calibration : Body.Calibration b)
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1) (k : ℕ) :
    ∀ᶠ j in atTop, ∀ l : Live B, l.val.1 = j →
      PhysicalLargeBodyOpening.Geometry (s := l.val) τ (height k) (height k / 2) := by
  obtain ⟨M, _, hM⟩ := PhysicalLargeBodyThreshold.geometry calibration hτ hτ' (height_ge_geometry k)
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have ht := (tendsto_rpow_atTop (show (0 : ℝ) < 9 / 10 by norm_num)).comp hr
  filter_upwards [ht.eventually_ge_atTop M] with j hj l hl
  apply hM
  change M ≤ r l.val.1 ^ (9 / 10 : ℝ)
  simpa only [Function.comp_apply, hl] using hj

/-- The cutoff, body geometry and residual windows are ready before
the mixer is selected. All keys of the dyad use the same height. -/
def Ready (B : QG.Canonical.BH.System w f J F) (τ : ℝ)
    (k j : ℕ) : Prop :=
  25 ≤ j ∧ ∀ l : Live B, l.val.1 = j →
    PhysicalPolygonResidualSupport.Windows l.val (height k) ∧
    PhysicalLargeBodyOpening.Geometry (s := l.val) τ (height k) (height k / 2)

theorem eventually_ready (calibration : Body.Calibration b)
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1) (k : ℕ) :
    ∀ᶠ j in atTop, Ready B τ k j := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hsub : subpower atTop r (fun _ => height k) 0 := by
    intro ε hε
    filter_upwards [((tendsto_rpow_atTop hε).comp hr).eventually_ge_atTop (height k)] with j hj
    simpa only [Function.comp_apply, zero_add, abs_of_pos (height_pos k)] using hj
  filter_upwards [eventually_ge_atTop (25 : ℕ), eventually_geometry (B := B) calibration hτ hτ' k,
    PhysicalPolygonResidualSupport.eventually_windows hsub] with j hj hGeo hWin
  exact ⟨hj, fun l hl => ⟨hWin l.val hl, hGeo l hl⟩⟩

/-- The fixed chart floor of the selected opening supplies the dyad
bound at every live key, including the first installed key. -/
theorem live_dyad_floor (A : PhysicalStationaryOpening.Family B) (l : Live B) :
    25 ≤ l.val.1 :=
  (by decide : (25 : ℕ) ≤ 100).trans
    (A.charts.scalarFloor.trans (A.floor.trans l.property.1.1))

/-- Transfer readiness of the selected stage to its actual feed. -/
theorem feed_windows_separation {τ : ℝ} {stage : ℕ → ℕ}
    (A : PhysicalStationaryOpening.Family B) (G : ∀ l : Live B, Feed p (A.table.atKey l))
    (hready : ∀ l : Live B, Ready B τ (stage l.val.1) l.val.1)
    (hC : ∀ l : Live B, (G l).bodies.C = height (stage l.val.1)) (l : Live B) :
    PhysicalPolygonResidualSupport.Windows l.val (G l).bodies.C ∧
    ∀ m, threshold l.val < mass l.val m →
      LargeBodyReads.Separation l.val (mass l.val m) (G l).bodies.C := by
  rw [hC l]
  obtain ⟨hw, hg⟩ := (hready l).2 l rfl
  exact ⟨hw, fun m hm => hg.separation ⟨m, hm⟩⟩

theorem eventually_feed_bandScale {stage : ℕ → ℕ}
    (A : PhysicalStationaryOpening.Family B) (G : ∀ l : Live B, Feed p (A.table.atKey l))
    (subpower : ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, (stage j : ℝ) ≤ r j ^ ε)
    (hC : ∀ᶠ j in atTop, ∀ l : Live B, l.val.1 = j → (G l).bodies.C = height (stage j)) :
    ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ l : Live B, l.val.1 = j →
      (G l).bodies.C ≤ r j ^ ε := by
  intro ε hε
  filter_upwards [eventually_height subpower hε, hC] with j hj hEq l hl
  rw [hEq l hl]
  exact hj

theorem eventually_feed_cover_of_stage {stage : ℕ → ℕ}
    (A : PhysicalStationaryOpening.Family B) (G : ∀ l : Live B, Feed p (A.table.atKey l))
    (h : ∀ᶠ j in atTop, ∀ l : Live B, l.val.1 = j →
      (A.table.atKey l).d.high = (stage j : ℝ) + 2 ∧ (G l).bodies.C = height (stage j)) :
    ∀ᶠ j in atTop, ∀ l : Live B, l.val.1 = j →
      let P := A.table.atKey l
      TravelHeight.Covers P.d P.initial P.join.χ (G l).bodies.C := by
  apply PhysicalStationaryTravelCover.eventually_feed_cover A G
  filter_upwards [h] with j hj l hl
  rw [(hj l hl).1, (hj l hl).2]
  exact height_ge_ports (stage j)

end QG.Scalar.Microscopic.PhysicalStationaryBodyHeight
