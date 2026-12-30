import QG.Scalar.BlackHoles.Binding.Pressure.PressureHardShapeMass
import QG.Scalar.BlackHoles.Binding.Pressure.PressureHardShapeCutoff
import QG.Scalar.BlackHoles.Binding.Pressure.PressureHardLengthCoordinates
import QG.Scalar.BlackHoles.Binding.Pressure.PressureHardSmoothShape
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Smooth length-separated packing on the physical normalized hard charts. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.Canonical.BindingRanges
open scoped Classical ContDiff ENNReal Topology

namespace QG.Scalar.Binding.PressureHardShapePacking

open MovingHardQuotient PressureHardShapeCutoff PressureHardLengthCoordinates

private def intervalBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The fixed band cutoff times six smooth bumps in the labelled squared
lengths. Using squared lengths gives a smooth function on the entire
Cartesian tuple space. -/
def packedBump {n : ℕ} (χ : Shell n → ℝ) (e : Fin 7 ↪ Fin n)
    (y : Shell n) (w : ℝ) (z : Shell n) : ℝ :=
  χ z * ∏ j : Fin 6,
    intervalBump ((‖z (e j.castSucc)‖ ^ 2 - ‖y (e j.castSucc)‖ ^ 2) / w)

theorem packedBump_smooth {n : ℕ} {χ : Shell n → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (e : Fin 7 ↪ Fin n) (y : Shell n) (w : ℝ) :
    ContDiff ℝ ∞ (packedBump χ e y w) := by
  apply hχ.mul
  apply contDiff_prod
  intro j _
  apply intervalBump.contDiff.comp
  have h : ContDiff ℝ ∞ (fun z : Shell n => ‖z (e j.castSucc)‖ ^ 2) :=
    (contDiff_norm_sq (𝕜 := ℝ)).comp (contDiff_apply ℝ Space3 (e j.castSucc))
  exact (h.sub contDiff_const).div_const w

theorem packedBump_rotation {n : ℕ} {χ : Shell n → ℝ}
    (hχ : ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) z, χ (R ∘ z) = χ z)
    (e : Fin 7 ↪ Fin n) (y : Shell n) (w : ℝ)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (z : Shell n) :
    packedBump χ e y w (R ∘ z) = packedBump χ e y w z := by
  simp only [packedBump, hχ, Function.comp_apply, LinearIsometryEquiv.norm_map]

theorem packedBump_range {n : ℕ} {χ : Shell n → ℝ}
    (hχ : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1) (e : Fin 7 ↪ Fin n) (y : Shell n) (w : ℝ)
    (z : Shell n) : 0 ≤ packedBump χ e y w z ∧ packedBump χ e y w z ≤ 1 := by
  constructor
  · apply mul_nonneg (hχ z).1
    exact Finset.prod_nonneg fun _ _ => intervalBump.nonneg
  · calc
      _ ≤ χ z * 1 := by
        exact mul_le_mul_of_nonneg_left
          (Finset.prod_le_one₀ (fun _ _ => intervalBump.nonneg) (fun _ _ => intervalBump.le_one)) (hχ z).1
      _ ≤ 1 := by simpa only [mul_one] using (hχ z).2

private theorem normalized_leg_le_one {n : ℕ} {y : Shell n}
    (hy : y ∈ normalizedShapeSpace n) (i : Fin n) : ‖y i‖ ≤ 1 :=
  (Finset.single_le_sum (fun j _ => norm_nonneg (y j)) (Finset.mem_univ i)).trans_eq hy.2

private theorem squaredLength_change {n : ℕ} {y z : Shell n}
    (hy : y ∈ normalizedShapeSpace n) (hz : z ∈ normalizedShapeSpace n) (i : Fin n) :
    |‖z i‖ ^ 2 - ‖y i‖ ^ 2| ≤ 2 * dist z y := by
  have hLip := (abs_norm_sub_norm_le (z i) (y i)).trans (norm_le_pi_norm (z - y) i)
  rw [dist_eq_norm, show ‖z i‖ ^ 2 - ‖y i‖ ^ 2 =
    (‖z i‖ - ‖y i‖) * (‖z i‖ + ‖y i‖) by ring, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc
    _ ≤ ‖z - y‖ * 2 := by
      exact mul_le_mul hLip (by linarith [normalized_leg_le_one hz i, normalized_leg_le_one hy i])
        (by positivity) (norm_nonneg _)
    _ = _ := mul_comm _ _

private theorem packedBump_one {n : ℕ} {χ : Shell n → ℝ} (e : Fin 7 ↪ Fin n)
    {y z : Shell n} (hy : y ∈ normalizedShapeSpace n) (hz : z ∈ normalizedShapeSpace n)
    (hχ : χ z = 1) {w : ℝ} (hw : 0 < w) (hDist : dist z y ≤ w / 4) :
    packedBump χ e y w z = 1 := by
  rw [packedBump, hχ, one_mul]
  apply Finset.prod_eq_one
  intro j _
  apply intervalBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hw]
  apply (div_le_iff₀ hw).mpr
  change |‖z (e j.castSucc)‖ ^ 2 - ‖y (e j.castSucc)‖ ^ 2| ≤ 1 / 2 * w
  exact (squaredLength_change hy hz _).trans (by linarith)

private theorem packedBump_dist_lt {n : ℕ} {χ : Shell n → ℝ} (e : Fin 7 ↪ Fin n)
    {y z : Shell n} {w : ℝ} (hw : 0 < w) (hb : packedBump χ e y w z ≠ 0)
    (j : Fin 6) :
    |‖z (e j.castSucc)‖ ^ 2 - ‖y (e j.castSucc)‖ ^ 2| < w := by
  by_contra! h
  apply hb
  rw [packedBump]
  have hZero : intervalBump ((‖z (e j.castSucc)‖ ^ 2 - ‖y (e j.castSucc)‖ ^ 2) / w) = 0 := by
    apply intervalBump.zero_of_le_dist
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hw]
    exact (le_div_iff₀ hw).mpr (by simpa [intervalBump] using h)
  rw [Finset.prod_eq_zero (Finset.mem_univ j) hZero, mul_zero]

private theorem squaredLength_separates {n : ℕ} {s δ : ℝ} (hδ : 0 ≤ δ) {y z : Shell n}
    (i : Fin n) (hy : s ≤ ‖y i‖) (hz : s ≤ ‖z i‖) (hSep : δ ≤ dist ‖y i‖ ‖z i‖) :
    2 * s * δ ≤ |‖y i‖ ^ 2 - ‖z i‖ ^ 2| := by
  rw [Real.dist_eq] at hSep
  rw [show ‖y i‖ ^ 2 - ‖z i‖ ^ 2 = (‖y i‖ - ‖z i‖) * (‖y i‖ + ‖z i‖) by ring,
    abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc
    _ ≤ (‖y i‖ + ‖z i‖) * |‖y i‖ - ‖z i‖| :=
      mul_le_mul (by linarith) hSep hδ (by positivity)
    _ = _ := mul_comm _ _

/-- The literal chart has (N^6) pairwise disjoint smooth rotation-invariant
bumps. Each is one on a ball of radius `r / N` in the normalized
shape space, with every centre in a fixed compact subpatch. -/
theorem exists_packed_bumps {n : ℕ} (hn : n + 1 = 8 ∨ n + 1 = 9)
    (F : Bands (n + 1)) (q : ℕ) :
    ∃ (K : Set (Shell (n + 1))) (χ : Shell (n + 1) → ℝ)
      (e : Fin 7 ↪ Fin (n + 1)) (a r : ℝ),
      IsCompact K ∧ K ⊆ F.sets q ∧ ContDiff ℝ ∞ χ ∧ 0 < a ∧ 0 < r ∧
      ∀ N > 0, ∃ centres : (Fin 6 → Fin N) → Shell (n + 1),
        (∀ j, centres j ∈ K) ∧
        let φ (j : Fin 6 → Fin N) := packedBump χ e (centres j) (a / N)
        (∀ j z, 0 ≤ φ j z ∧ φ j z ≤ 1) ∧
        (∀ j (R : Space3 ≃ₗᵢ[ℝ] Space3) z, φ j (R ∘ z) = φ j z) ∧
        (∀ j z, z ∈ normalizedShapeSpace (n + 1) → z ∉ F.sets q → φ j z = 0) ∧
        (∀ j z, z ∈ normalizedShapeSpace (n + 1) → z ∈ Metric.ball (centres j) (r / N) →
          φ j z = 1) ∧ Pairwise (fun i j => ∀ z, φ i z * φ j z = 0) := by
  obtain ⟨K, e, δ, hK, hKF, hδ, hgrid⟩ := hard_length_grid hn F q
  have hn₄ : 4 ≤ n + 1 := by rcases hn with h | h <;> omega
  obtain ⟨χ, hχ, hχI, hχR, hχZ, hχNear⟩ := exists_compact_band_cutoff hn₄ F q hK hKF
  have hKU : K ⊆ interior {z : Shell (n + 1) | χ z = 1} :=
    fun y hy => mem_interior_iff_mem_nhds.mpr (hχNear y hy)
  obtain ⟨b, hb, hthick⟩ := hK.exists_thickening_subset_open isOpen_interior hKU
  let s : ℝ := (99 / 100) / (n + 1 : ℕ)
  have hs : 0 < s := by dsimp [s]; positivity
  let a := s * δ / 2
  have ha : 0 < a := by dsimp [a]; positivity
  let r := min b (a / 4)
  have hr : 0 < r := lt_min hb (by positivity)
  refine ⟨K, χ, e, a, r, hK, hKF, hχ, ha, hr, ?_⟩
  intro N hN
  obtain ⟨centres, hcen, hSep⟩ := hgrid N hN
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast hN
  have hN₁ : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hw := div_pos ha hN₀
  refine ⟨centres, hcen, fun i => packedBump_range hχI e _ _, fun i =>
    packedBump_rotation hχR e _ _, ?_, ?_, ?_⟩
  · intro i z hz hF
    change packedBump χ e (centres i) (a / N) z = 0
    rw [packedBump, hχZ z hz hF, zero_mul]
  · intro i z hz hball
    have hDist : dist z (centres i) < r / N := hball
    have hDist' := hDist.trans_le ((div_le_self hr.le hN₁).trans (min_le_left _ _))
    have hzχ : z ∈ {z : Shell (n + 1) | χ z = 1} :=
      interior_subset (hthick (Metric.mem_thickening_iff.mpr ⟨centres i, hcen i, hDist'⟩))
    apply packedBump_one e (F.subset q (hKF (hcen i))).1 hz hzχ hw
    exact hDist.le.trans (by
      have h := div_le_div_of_nonneg_right (min_le_right b (a / 4)) hN₀.le
      calc
        r / N ≤ (a / 4) / N := h
        _ = (a / N) / 4 := by ring)
  · intro i j hij z
    by_contra! h
    obtain ⟨k, hk⟩ := hSep hij
    have hGap := squaredLength_separates (div_nonneg hδ.le hN₀.le) (e k.castSucc)
      ((F.subset q (hKF (hcen i))).2.1 _).1.le ((F.subset q (hKF (hcen j))).2.1 _).1.le hk
    have hi := packedBump_dist_lt e hw (left_ne_zero_of_mul h) k
    have hj := packedBump_dist_lt e hw (right_ne_zero_of_mul h) k
    have hDiff : |‖centres i (e k.castSucc)‖ ^ 2 - ‖centres j (e k.castSucc)‖ ^ 2| ≤
        |‖z (e k.castSucc)‖ ^ 2 - ‖centres i (e k.castSucc)‖ ^ 2| +
        |‖z (e k.castSucc)‖ ^ 2 - ‖centres j (e k.castSucc)‖ ^ 2| := by
      rw [abs_sub_comm (‖z (e k.castSucc)‖ ^ 2) (‖centres i (e k.castSucc)‖ ^ 2)]
      exact abs_sub_le _ _ _
    have hWidth : 2 * (a / N) ≤ 2 * s * (δ / N) := by
      calc
        _ = s * (δ / N) := by dsimp [a]; ring
        _ ≤ _ := by nlinarith only [mul_nonneg hs.le (div_nonneg hδ.le hN₀.le)]
    linarith

/-- Quantitative square-mass lower bound for the entire smooth packing,
under the actual hard reference probability. This bound is uniform in
the grid size and its indices. -/
theorem exists_packed_squareMass (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) (q : ℕ) :
    ∃ (χ : Shell (m + 2) → ℝ) (e : Fin 7 ↪ Fin (m + 2)) (a C : ℝ),
      ContDiff ℝ ∞ χ ∧ 0 < a ∧ 0 < C ∧ ∀ N > 0,
      ∃ centres : (Fin 6 → Fin N) → Shell (m + 2),
        let φ (j : Fin 6 → Fin N) := packedBump χ e (centres j) (a / N)
        (∀ j z, 0 ≤ φ j z ∧ φ j z ≤ 1) ∧
        (∀ j (R : Space3 ≃ₗᵢ[ℝ] Space3) z, φ j (R ∘ z) = φ j z) ∧
        (∀ j z, z ∈ normalizedShapeSpace (m + 2) → z ∉ F.sets q → φ j z = 0) ∧
        Pairwise (fun i j => ∀ z, φ i z * φ j z = 0) ∧
        ∀ j, C / (N : ℝ) ^ (Module.finrank ℝ (Shell (m + 1))) ≤
          PressureHardSmoothShape.squareMass c hn (φ j) := by
  let μ := reference c hn
  let _ := reference_probability c hn
  let d := Module.finrank ℝ (Shell (m + 1))
  obtain ⟨K, χ, e, a, r, hK, hKF, hχ, ha, hr, hPack⟩ :=
    exists_packed_bumps (n := m + 1) hn F q
  obtain ⟨B, hB, hBtop, t, ht, hBall⟩ := PressureHardShapeMass.reference_ball_lower c hn hK hKF
  let s := min r t
  have hs : 0 < s := lt_min hr ht
  let C := B.toReal * s ^ d
  have hC : 0 < C := mul_pos (ENNReal.toReal_pos hB.ne' hBtop.ne) (pow_pos hs _)
  refine ⟨χ, e, a, C, hχ, ha, hC, ?_⟩
  intro N hN
  obtain ⟨centres, hcen, hRange, hRot, hBand, hOne, hDis⟩ := hPack N hN
  refine ⟨centres, hRange, hRot, hBand, hDis, ?_⟩
  intro j
  let φ := packedBump χ e (centres j) (a / N)
  let u := s / (N : ℝ)
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast hN
  have hN₁ : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hu : 0 < u := div_pos hs hN₀
  have hut : u ≤ t := (div_le_self hs.le hN₁).trans (min_le_right _ _)
  let E := Metric.ball (centres j) u
  have hE : MeasurableSet E := Metric.isOpen_ball.measurableSet
  have hFi : Integrable (fun z : Shell (m + 2) => φ z ^ 2) μ := by
    apply Integrable.of_bound ((packedBump_smooth hχ e _ _).continuous.pow 2).aestronglyMeasurable 1
    exact ae_of_all _ fun z => by
      change ‖φ z ^ 2‖ ≤ 1
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith only [(hRange j z).1, (hRange j z).2,
        mul_nonneg (hRange j z).1 (sub_nonneg.mpr (hRange j z).2)]
  have hInd : Integrable (E.indicator fun _ => (1 : ℝ)) μ := (integrable_const (1 : ℝ)).indicator hE
  have hComp : (E.indicator fun _ => (1 : ℝ)) ≤ᵐ[μ] fun z => φ z ^ 2 := by
    filter_upwards [reference_support c hn] with z hz
    by_cases hzE : z ∈ E
    · have hext : z ∈ Metric.ball (centres j) (r / N) :=
        (Metric.ball_subset_ball (div_le_div_of_nonneg_right (min_le_left _ _) hN₀.le)) hzE
      have heq : φ z = 1 := hOne j z hz.1 hext
      simp [Set.indicator_of_mem hzE, heq]
    · rw [Set.indicator_of_notMem hzE]
      exact sq_nonneg _
  have hIntegral := integral_mono_ae hInd hFi hComp
  change (∫ z, E.indicator (1 : Shell (m + 2) → ℝ) z ∂μ) ≤ _ at hIntegral
  rw [integral_indicator_one hE] at hIntegral
  have hLeb := ENNReal.toReal_mono (measure_lt_top μ E).ne (hBall _ (hcen j) u hu hut)
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hu.le] at hLeb
  calc
    C / (N : ℝ) ^ d = B.toReal * u ^ d := by
      dsimp [C, u]
      rw [div_pow, mul_div_assoc]
    _ ≤ μ.real E := hLeb
    _ ≤ _ := hIntegral

end QG.Scalar.Binding.PressureHardShapePacking
