import QG.Scalar.Laboratory.Communication.Probes.Placement
import QG.Recognition.Amplification

/-! Uniform approximation of the compact list of selected flight columns. -/

noncomputable section

open Filter Set
open scoped ENNReal Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Recognition

set_option autoImplicit false

/-- Strong approximation by contractions gives one eventual covering bound
for the whole compact request. -/
theorem Request.eventually_covers {H : Hilbert} {j : ℕ} (R : Request H j)
    (P : ℕ → Op H) (U : Op H) (hP : ∀ n, ‖P n‖ ≤ 1)
    (h : ∀ v, Tendsto (fun n => P n v) atTop (𝓝 (U v)))
    (hU : ∀ z ∈ R.lists, ∀ i, U (z i) = z i) :
    ∀ᶠ n in atTop, R.Covers (P n) := by
  let e := (physicalS j) ^ (-2 : ℤ)
  have hScale : 0 < physicalS j := by unfold physicalS; positivity
  have hRadius : 0 < e / 4 := by dsimp [e]; positivity
  obtain ⟨T, hSubset, hFinite, hCover⟩ := R.compact.finite_cover_balls hRadius
  have hFix (z : Idle H ℕ) (hz : z ∈ R.lists) : amplify ℕ U z = z :=
    lp.ext (funext (hU z hz))
  have hNet : ∀ᶠ n : ℕ in atTop, ∀ z ∈ T, dist (amplify ℕ (P n) z) z < e / 4 := by
    apply (eventually_all_finite hFinite).mpr
    intro z hz
    have hStrong := amplifyLimits (R := ℕ) hP h z
    rw [hFix z (hSubset hz)] at hStrong
    exact Metric.tendsto_nhds.mp hStrong _ hRadius
  filter_upwards [hNet] with n hn
  intro z hz
  obtain ⟨w, hw, hNear⟩ := mem_iUnion₂.mp (hCover hz)
  let A := amplify ℕ (P n)
  have hLip : dist (A z) (A w) ≤ dist z w := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (A.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) ((amplifyBound ℕ (P n)).trans (hP n)))
  have hDist : dist z w < e / 4 := Metric.mem_ball.mp hNear
  have hNorm : ‖A z - z‖ ≤ e := by
    rw [← dist_eq_norm]
    have hNetDist : dist (A w) w < e / 4 := hn w hw
    have hTriangle := dist_triangle4_right (A z) z (A w) w
    linarith only [hTriangle, hLip, hDist, hNetDist, hRadius]
  have hSq := idleSquare (A z - z)
  change (∑' i, ENNReal.ofReal (‖(A z - z) i‖ ^ 2)) ≤
    ENNReal.ofReal ((physicalS j) ^ (-4 : ℤ))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) hSq.summable, hSq.tsum_eq]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ e ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hNorm _
    _ = _ := by
      dsimp [e]
      rw [← zpow_natCast ((physicalS j) ^ (-2 : ℤ)), ← zpow_mul]
      norm_num

end QG.Scalar.Measurements.Laboratory
