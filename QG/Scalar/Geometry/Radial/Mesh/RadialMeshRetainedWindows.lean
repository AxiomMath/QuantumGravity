import QG.Scalar.Geometry.Radial.Mesh.RadialMeshFinite
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Smooth squared partition on the half-unit log lattice. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel
open QG.ScalarModel.BH (Schedule r)

set_option maxHeartbeats 800000
set_option synthInstance.maxSize 2048

private def logMeshBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 3 / 8, by norm_num, by norm_num⟩

private def logMeshBumpAt (m : ℤ) (x : ℝ) : ℝ :=
  logMeshBump (x - (m : ℝ) / 2)

private theorem logMeshBumpAt_zero {m : ℤ} {x : ℝ} (h : 3 / 8 ≤ |x - (m : ℝ) / 2|) :
    logMeshBumpAt m x = 0 := by
  apply logMeshBump.zero_of_le_dist
  simpa only [logMeshBump, Real.dist_eq, sub_zero] using h

private theorem logMeshBumpAt_smooth (m : ℤ) : ContDiff ℝ ∞ (logMeshBumpAt m) :=
  logMeshBump.contDiff.comp (contDiff_id.sub contDiff_const)

private def logMeshSquares (x : ℝ) : ℝ :=
  ∑' m : ℤ, logMeshBumpAt m x ^ 2

private theorem logMeshSquares_eq_sum {x : ℝ} (K : Finset ℤ)
    (h : ∀ m ∉ K, logMeshBumpAt m x = 0) :
    logMeshSquares x = ∑ m ∈ K, logMeshBumpAt m x ^ 2 := by
  unfold logMeshSquares
  exact tsum_eq_sum (fun m hm => by simp only [h m hm, zero_pow (by decide : (2 : ℕ) ≠ 0)])

private theorem logMeshBumpAt_local (x : ℝ) :
    ∃ K : Finset ℤ, x ∈ ball x 1 ∧
      ∀ y ∈ ball x 1, ∀ m ∉ K, logMeshBumpAt m y = 0 := by
  let l := ⌊2 * x⌋
  refine ⟨Finset.Icc (l - 4) (l + 4), mem_ball_self zero_lt_one, ?_⟩
  intro y hy m hm
  rw [Finset.mem_Icc, not_and_or] at hm
  have hl := Int.floor_le (2 * x)
  have hu := Int.lt_floor_add_one (2 * x)
  have hxy : |y - x| < 1 := by simpa only [mem_ball, Real.dist_eq] using hy
  obtain ⟨hy₁, hy₂⟩ := abs_lt.mp hxy
  apply logMeshBumpAt_zero
  obtain hm | hm := hm
  · have hm' : (m : ℝ) ≤ (l : ℝ) - 4 := by exact_mod_cast (le_of_lt (lt_of_not_ge hm))
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hm' : (l : ℝ) + 4 ≤ (m : ℝ) := by exact_mod_cast (le_of_lt (lt_of_not_ge hm))
    rw [abs_of_nonpos (by linarith)]
    linarith

private theorem logMeshSquares_pos (x : ℝ) : 0 < logMeshSquares x := by
  obtain ⟨K, hx, hK⟩ := logMeshBumpAt_local x
  let m := ⌊2 * x + 1 / 2⌋
  have hm₁ : (m : ℝ) ≤ 2 * x + 1 / 2 := Int.floor_le _
  have hm₂ : 2 * x + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hb : logMeshBumpAt m x = 1 := by
    apply logMeshBump.one_of_mem_closedBall
    change dist (x - (m : ℝ) / 2) 0 ≤ 1 / 4
    rw [Real.dist_eq, sub_zero, abs_le]
    constructor <;> linarith
  have hm : m ∈ K := by
    by_contra h
    linarith [hK x hx m h]
  rw [logMeshSquares_eq_sum K (hK x hx)]
  have h := Finset.single_le_sum (f := fun l => logMeshBumpAt l x ^ 2) (fun l _ => sq_nonneg _) hm
  rw [hb, one_pow] at h
  linarith

private theorem logMeshSquares_smooth : ContDiff ℝ ∞ logMeshSquares := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨K, hx, hK⟩ := logMeshBumpAt_local x
  have hS : ContDiff ℝ ∞ (fun y => ∑ m ∈ K, logMeshBumpAt m y ^ 2) :=
    ContDiff.sum fun m _ => (logMeshBumpAt_smooth m).pow 2
  apply hS.contDiffAt.congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  exact logMeshSquares_eq_sum K (hK y hy)

/-- One normalized translate in the global squared partition. -/
def logMeshWindow (m : ℤ) (x : ℝ) : ℝ :=
  logMeshBumpAt m x / Real.sqrt (logMeshSquares x)

theorem logMeshWindow_smooth (m : ℤ) : ContDiff ℝ ∞ (logMeshWindow m) :=
  (logMeshBumpAt_smooth m).div (logMeshSquares_smooth.sqrt (fun x => (logMeshSquares_pos x).ne'))
    (fun x => (Real.sqrt_pos.mpr (logMeshSquares_pos x)).ne')

theorem logMeshWindow_zero {m : ℤ} {x : ℝ} (h : 3 / 8 ≤ |x - (m : ℝ) / 2|) :
    logMeshWindow m x = 0 := by
  simp only [logMeshWindow, logMeshBumpAt_zero h, zero_div]

theorem logMeshWindow_squares_eq_one {x : ℝ} (K : Finset ℤ)
    (h : ∀ m ∉ K, 3 / 8 ≤ |x - (m : ℝ) / 2|) :
    ∑ m ∈ K, logMeshWindow m x ^ 2 = 1 := by
  simp only [logMeshWindow, div_pow, Real.sq_sqrt (logMeshSquares_pos x).le]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv]
  rw [← logMeshSquares_eq_sum K (fun m hm => logMeshBumpAt_zero (h m hm)),
    div_self (logMeshSquares_pos x).ne']

theorem logMeshWindow_squares_le_one (x : ℝ) (K : Finset ℤ) :
    ∑ m ∈ K, logMeshWindow m x ^ 2 ≤ 1 := by
  classical
  obtain ⟨L, hx, hL⟩ := logMeshBumpAt_local x
  have hlog : logMeshSquares x = ∑ m ∈ K ∪ L, logMeshBumpAt m x ^ 2 :=
    logMeshSquares_eq_sum _ (fun m hm => hL x hx m (fun h => hm (Finset.mem_union_right K h)))
  simp only [logMeshWindow, div_pow, Real.sq_sqrt (logMeshSquares_pos x).le]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv]
  apply (div_le_one (logMeshSquares_pos x)).mpr
  rw [hlog]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun m _ _ => sq_nonneg _)

/-- Retain exactly the half-unit translates whose closed bump support
meets the closed log aperture, when the aperture is nonempty. -/
def logMeshRetained (L U : ℝ) : Finset ℤ :=
  Finset.Icc ⌈2 * (L - 3 / 8)⌉ ⌊2 * (U + 3 / 8)⌋

theorem logMeshRetained_squares {L U x : ℝ} (hL : L ≤ x) (hU : x ≤ U) :
    ∑ m ∈ logMeshRetained L U, logMeshWindow m x ^ 2 = 1 := by
  apply logMeshWindow_squares_eq_one
  intro m hm
  rw [logMeshRetained, Finset.mem_Icc, Int.ceil_le, Int.le_floor, not_and_or] at hm
  obtain h | h := hm
  · rw [abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_of_nonpos (by linarith)]
    linarith


private def momentumMeshWindow (m : ℤ) (k : Space3) : ℝ :=
  if k = 0 then 0 else logMeshWindow m (radialMeshLog ‖k‖)

private theorem momentumMeshWindow_measurable (m : ℤ) : Measurable (momentumMeshWindow m) := by
  classical
  exact measurable_const.piecewise (measurableSet_singleton 0)
    ((logMeshWindow_smooth m).continuous.measurable.comp
      ((Real.measurable_log.comp measurable_norm).div_const _))

private theorem momentumMeshWindow_supported (m : ℤ) (k : Space3)
    (hk : k ∉ radialMeshBand ((m : ℝ) / 2 - 1) 2) : momentumMeshWindow m k = 0 := by
  classical
  by_cases h0 : k = 0
  · simp [momentumMeshWindow, h0]
  have hnorm : 0 < ‖k‖ := norm_pos_iff.mpr h0
  rw [momentumMeshWindow, ite_eq_right h0]
  by_contra h
  have hx := lt_of_not_ge (fun hh => h (logMeshWindow_zero hh))
  obtain ⟨hL, hU⟩ := abs_lt.mp hx
  apply hk
  change ‖k‖ ∈ Ioc _ _
  rw [← radialMeshRadius_log hnorm]
  exact ⟨radialMeshRadius_mono (by linarith), radialMeshRadius_mono.monotone (by linarith)⟩

private theorem radialMeshLog_mono : MonotoneOn radialMeshLog (Ioi 0) :=
  fun _ hx _ hy h => div_le_div_of_nonneg_right (Real.strictMonoOn_log.monotoneOn hx hy h)
    (Real.log_nonneg (by norm_num))

private theorem radialMesh_band_pos (s : Schedule) (j : ℕ) : 0 < s.band j :=
  (s.slow s.band (by simp)).2.2 j

private def retainedAt (s : Schedule) (j : ℕ) : Finset ℤ :=
  logMeshRetained (radialMeshLog ((r j ^ s.m j)⁻¹)) (radialMeshLog (s.band j))

private def retainedIndex (s : Schedule) (j : ℕ) :
    Fin (retainedAt s j).card ≃ ↥(retainedAt s j) :=
  (finCongr (Fintype.card_coe (retainedAt s j)).symm).trans
    (Fintype.equivFin ↥(retainedAt s j)).symm

private theorem retainedIndex_sum (s : Schedule) (j : ℕ) (g : ℤ → ℝ) :
    (∑ i, g (retainedIndex s j i).val) = ∑ m ∈ retainedAt s j, g m := by
  rw [(retainedIndex s j).sum_comp (fun m => g m.val), Finset.univ_eq_attach]
  exact Finset.sum_attach _ g

/-- The retained smooth windows in the fixed period-two charts. -/
def nativeRadialMeshWindows (s : Schedule) (j : ℕ) : RadialMeshWindows s j where
  count := (retainedAt s j).card
  period := 2
  period_pos := by norm_num
  left i := ((retainedIndex s j i).val : ℝ) / 2 - 1
  window i := momentumMeshWindow (retainedIndex s j i).val
  measurable i := momentumMeshWindow_measurable _
  supported i k hk := momentumMeshWindow_supported _ k hk
  contraction k := by
    classical
    rw [retainedIndex_sum s j (fun m => momentumMeshWindow m k ^ 2)]
    by_cases h0 : k = 0
    · simp [momentumMeshWindow, h0]
    · simpa only [momentumMeshWindow, ite_eq_right h0, retainedAt] using
        logMeshWindow_squares_le_one (radialMeshLog ‖k‖) (retainedAt s j)
  plateau k hkL hkU := by
    classical
    have hlow : 0 < (r j ^ s.m j)⁻¹ := by unfold r; positivity
    have hnorm := hlow.trans_le hkL
    have h0 : k ≠ 0 := norm_pos_iff.mp hnorm
    rw [retainedIndex_sum s j (fun m => momentumMeshWindow m k ^ 2)]
    simpa only [momentumMeshWindow, ite_eq_right h0, retainedAt] using
      logMeshRetained_squares (radialMeshLog_mono hlow hnorm hkL)
        (radialMeshLog_mono hnorm (radialMesh_band_pos s j) hkU)


theorem nativeRadialMeshWindows_support (s : Schedule) (j : ℕ)
    (i : Fin (nativeRadialMeshWindows s j).count) :
    tsupport ((nativeRadialMeshWindows s j).window i) ⊆ {k : Space3 | ‖k‖ ≤ 2 * s.band j} := by
  apply closure_minimal _ (isClosed_le continuous_norm continuous_const)
  intro k hk
  let m := (retainedIndex s j i).val
  have hm := (retainedIndex s j i).property
  change m ∈ retainedAt s j at hm
  have hmU : (m : ℝ) ≤ 2 * (radialMeshLog (s.band j) + 3 / 8) :=
    Int.le_floor.mp (Finset.mem_Icc.mp hm).2
  have hk' : momentumMeshWindow m k ≠ 0 := hk
  have h0 : k ≠ 0 := by
    intro he
    simp [momentumMeshWindow, he] at hk'
  have hnorm : 0 < ‖k‖ := norm_pos_iff.mpr h0
  have hwindow : logMeshWindow m (radialMeshLog ‖k‖) ≠ 0 := by
    simpa only [momentumMeshWindow, ite_eq_right h0] using hk'
  have habs : |radialMeshLog ‖k‖ - (m : ℝ) / 2| < 3 / 8 :=
    lt_of_not_ge (fun h => hwindow (logMeshWindow_zero h))
  have hlog : radialMeshLog ‖k‖ ≤ radialMeshLog (s.band j) + 1 := by
    linarith [(abs_lt.mp habs).2]
  have hR := radialMeshRadius_mono.monotone hlog
  rw [radialMeshRadius_log hnorm] at hR
  have h2 : radialMeshRadius (radialMeshLog (s.band j) + 1) = 2 * s.band j := by
    rw [radialMeshRadius, mul_add, mul_one, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      ← radialMeshRadius, radialMeshRadius_log (radialMesh_band_pos s j), mul_comm]
  exact hR.trans_eq h2

theorem logMeshRetained_card_le {L U : ℝ} (h : L ≤ U) :
    ((logMeshRetained L U).card : ℝ) ≤ 2 * (U - L) + 3 := by
  rw [logMeshRetained, Int.card_Icc]
  have hL := Int.le_ceil (2 * (L - 3 / 8))
  have hU := Int.floor_le (2 * (U + 3 / 8))
  let d : ℤ := ⌊2 * (U + 3 / 8)⌋ + 1 - ⌈2 * (L - 3 / 8)⌉
  change (d.toNat : ℝ) ≤ _
  by_cases hd : 0 ≤ d
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg hd]
    push_cast [d]
    linarith
  · rw [Int.toNat_of_nonpos (le_of_lt (lt_of_not_ge hd))]
    push_cast
    linarith

theorem nativeRadialMeshWindows_count (s : Schedule) (j : ℕ) :
    ((nativeRadialMeshWindows s j).count : ℝ) ≤
      2 * (radialMeshLog (s.band j) - radialMeshLog ((r j ^ s.m j)⁻¹)) + 3 := by
  have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
  have hlo : 0 < (r j ^ s.m j)⁻¹ := by unfold r; positivity
  have hB : 1 ≤ s.band j := by linarith [s.aperture j, Real.log_nonneg hr]
  have h : (r j ^ s.m j)⁻¹ ≤ s.band j :=
    (inv_le_one_of_one_le₀ (one_le_pow₀ hr)).trans hB
  exact logMeshRetained_card_le (radialMeshLog_mono hlo (radialMesh_band_pos s j) h)

end QG.Scalar.Geometry
