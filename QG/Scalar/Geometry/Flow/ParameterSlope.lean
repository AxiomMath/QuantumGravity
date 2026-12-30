import QG.Scalar.Geometry.Dirichlet.VariationForcing
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Uniform initial difference-quotient estimates on a compact parameter ball. -/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem norm_parameter_remainder {f : P → Phase} {S : Set P} (hS : Convex ℝ S)
    (hf : ∀ u ∈ S, DifferentiableAt ℝ f u)
    (hD : ∀ u ∈ S, DifferentiableAt ℝ (fderiv ℝ f) u) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ u ∈ S, ‖fderiv ℝ (fderiv ℝ f) u‖ ≤ K) {x y : P} (hx : x ∈ S) (hy : y ∈ S) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ K * ‖y - x‖ ^ 2 := by
  let D := fderiv ℝ f
  let F (u : P) := f u - D x u
  have hmem : segment ℝ x y ⊆ S := hS.segment_subset hx hy
  have hd (u : P) (hu : u ∈ segment ℝ x y) : HasFDerivAt F (D u - D x) u :=
    (hf u (hmem hu)).hasFDerivAt.sub (D x).hasFDerivAt
  have hn (u : P) (hu : u ∈ segment ℝ x y) : ‖D u - D x‖ ≤ K * ‖y - x‖ := by
    have hb := hS.norm_image_sub_le_of_norm_fderiv_le hD hbound hx (hmem hu)
    exact hb.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hu) hK)
  have hrem := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
    (fun u hu => (hd u hu).differentiableAt)
    (fun u hu => by rw [(hd u hu).fderiv]; exact hn u hu)
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have he : f y - f x - D x (y - x) = F y - F x := by
    dsimp only [F]
    rw [map_sub]
    abel
  rw [he, pow_two, ← mul_assoc]
  exact hrem

variable [FiniteDimensional ℝ P]

theorem parameter_slope {z : P → Amp} {O : Set P} {p : P} {ρ : ℝ} (hO : IsOpen O)
    (hz : TangentBuffer.SmoothFamily z O) (hρ : 0 < ρ) (hsub : Metric.closedBall p ρ ⊆ O)
    (w : P) :
    ∃ ε > 0, ∃ L ≥ 0,
      (∀ i ∈ Metric.ball p (ρ / 2), ∀ h : ℝ, |h| ≤ ε → i + h • w ∈ Metric.closedBall p ρ) ∧
      (∀ i ∈ Metric.ball p (ρ / 2), ∀ h : ℝ, |h| ≤ ε →
        normAmp (z (i + h • w) - z (i + (0 : ℝ) • w)) ≤ L * |h|) ∧
      (∀ i ∈ Metric.ball p (ρ / 2), ∀ a b : ℝ, a ≠ 0 → |a| ≤ ε → b ≠ 0 → |b| ≤ ε →
        normAmp (variationQuotient a (z (i + a • w)) (z (i + (0 : ℝ) • w)) -
          variationQuotient b (z (i + b • w)) (z (i + (0 : ℝ) • w))) ≤
            L * (Real.sqrt |a| + Real.sqrt |b|)) := by
  let S := Metric.closedBall p ρ
  let ε := min 1 (ρ / 2 / (1 + ‖w‖))
  have hwpos : 0 < 1 + ‖w‖ := by positivity
  have hε : 0 < ε := lt_min zero_lt_one (div_pos (half_pos hρ) hwpos)
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hstep (h : ℝ) (hh : |h| ≤ ε) : ‖h • w‖ ≤ ρ / 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    have hb := (le_div_iff₀ hwpos).mp (hh.trans (min_le_right ..))
    exact (mul_le_mul_of_nonneg_left (by linarith : ‖w‖ ≤ 1 + ‖w‖) (abs_nonneg h)).trans hb
  have hmem (i : P) (hi : i ∈ Metric.ball p (ρ / 2)) (h : ℝ) (hh : |h| ≤ ε) :
      i + h • w ∈ S := by
    rw [Metric.mem_ball, dist_eq_norm] at hi
    change dist (i + h • w) p ≤ ρ
    rw [dist_eq_norm, show i + h • w - p = (i - p) + h • w by abel]
    exact (norm_add_le _ _).trans (by linarith [hstep h hh])
  have hbase (i : P) (hi : i ∈ Metric.ball p (ρ / 2)) : i ∈ S := by
    simpa using hmem i hi 0 (by simpa only [abs_zero] using hε.le)
  let f : P → Phase := coordinates 2 ∘ z
  let D : P → P →L[ℝ] Phase := fderiv ℝ f
  have hf : ContDiffOn ℝ (2 : ℕ∞ω) f O := (hz.2 2).of_le (by simp)
  have hD : ContDiffOn ℝ (1 : ℕ∞ω) D O := hf.fderiv_of_isOpen hO (by norm_num)
  have hDD : ContinuousOn (fun u => ‖fderiv ℝ D u‖) O :=
    (hD.fderiv_of_isOpen (m := 0) hO (by norm_num)).continuousOn.norm
  have hf' (u : P) (hu : u ∈ S) : DifferentiableAt ℝ f u :=
    ((hf u (hsub hu)).contDiffAt (hO.mem_nhds (hsub hu))).differentiableAt (by norm_num)
  have hD' (u : P) (hu : u ∈ S) : DifferentiableAt ℝ D u :=
    ((hD u (hsub hu)).contDiffAt (hO.mem_nhds (hsub hu))).differentiableAt (by norm_num)
  obtain ⟨M, hM⟩ := (isCompact_closedBall p ρ).exists_bound_of_continuousOn (hD.continuousOn.mono hsub)
  obtain ⟨N, hN⟩ := (isCompact_closedBall p ρ).exists_bound_of_continuousOn (hDD.mono hsub)
  let B₁ := max M 0
  let B₂ := max N 0
  have hB₁ (u : P) (hu : u ∈ S) : ‖D u‖ ≤ B₁ := (hM u hu).trans (le_max_left ..)
  have hB₂ (u : P) (hu : u ∈ S) : ‖fderiv ℝ D u‖ ≤ B₂ := by
    have hn : |‖fderiv ℝ D u‖| ≤ N := by simpa only [Real.norm_eq_abs] using hN u hu
    exact (le_abs_self _).trans (hn.trans (le_max_left ..))
  have hB₂₀ : 0 ≤ B₂ := le_max_right ..
  have hconv : Convex ℝ S := convex_closedBall ..
  let C₁ := B₁ * ‖w‖
  let C₂ := B₂ * ‖w‖ ^ 2
  let A := Real.sqrt (Fintype.card Component)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  let L := A * max C₁ C₂
  have hL : 0 ≤ L := mul_nonneg hA ((mul_nonneg hB₂₀ (sq_nonneg _)).trans (le_max_right C₁ C₂))
  have hnorm {g : Amp} (hg : X 2 g) : normAmp g ≤ A * ‖coordinates 2 g‖ :=
    (amplitude_norm_of_X hg).2.trans (xNorm_le_coordinates hg)
  have hX (u : P) (hu : u ∈ S) : X 2 (z u) := hz.1 u (hsub hu) 2
  have hrem (i : P) (hi : i ∈ Metric.ball p (ρ / 2)) (h : ℝ) (h₀ : h ≠ 0) (hh : |h| ≤ ε) :
      ‖h⁻¹ • (f (i + h • w) - f i) - D i w‖ ≤ C₂ * |h| := by
    have hr := norm_parameter_remainder hconv hf' hD' hB₂₀ hB₂ (hbase i hi) (hmem i hi h hh)
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hr
    have he : h⁻¹ • (f (i + h • w) - f i) - D i w =
        h⁻¹ • (f (i + h • w) - f i - D i (h • w)) := by
      rw [map_smul]
      simp only [smul_sub, smul_smul, inv_mul_cancel₀ h₀, one_smul]
    rw [he, norm_smul, Real.norm_eq_abs, abs_inv]
    calc
      _ ≤ |h|⁻¹ * (B₂ * (|h| * ‖w‖) ^ 2) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = C₂ * |h| := by
        dsimp only [C₂]
        field_simp [abs_ne_zero.mpr h₀]
  refine ⟨ε, hε, L, hL, hmem, ?_, ?_⟩
  · intro i hi h hh
    simp only [zero_smul, add_zero]
    have hx := hX i (hbase i hi)
    have hy := hX (i + h • w) (hmem i hi h hh)
    have hdiff := hconv.norm_image_sub_le_of_norm_fderiv_le hf' hB₁ (hbase i hi) (hmem i hi h hh)
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hdiff
    calc
      _ ≤ A * ‖coordinates 2 (z (i + h • w) - z i)‖ := hnorm (x_sub hy hx)
      _ = A * ‖f (i + h • w) - f i‖ := by rw [coordinates_sub hy hx]; rfl
      _ ≤ A * (B₁ * (|h| * ‖w‖)) := mul_le_mul_of_nonneg_left hdiff hA
      _ = A * C₁ * |h| := by dsimp only [C₁]; ring
      _ ≤ L * |h| := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left C₁ C₂) hA) (abs_nonneg h)
  · intro i hi a b ha haε hb hbε
    simp only [zero_smul, add_zero]
    let Q (h : ℝ) := variationQuotient h (z (i + h • w)) (z i)
    let W (h : ℝ) := h⁻¹ • (f (i + h • w) - f i)
    have hQ (h : ℝ) (hh : |h| ≤ ε) : X 2 (Q h) :=
      variationQuotient_X h (hX _ (hmem i hi h hh)) (hX _ (hbase i hi))
    have hQW (h : ℝ) (hh : |h| ≤ ε) : coordinates 2 (Q h) = W h := by
      let hx := hX _ (hmem i hi h hh)
      let hy := hX _ (hbase i hi)
      change coordinates 2 (h⁻¹ • (z (i + h • w) - z i)) = _
      rw [coordinates_smul _ (x_sub hx hy), coordinates_sub hx hy]
      rfl
    have hsqrt (h : ℝ) (hh : |h| ≤ ε) : |h| ≤ Real.sqrt |h| :=
      Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg (abs_nonneg h) (sub_nonneg.mpr (hh.trans hε₁))])
    change normAmp (Q a - Q b) ≤ _
    calc
      _ ≤ A * ‖coordinates 2 (Q a - Q b)‖ := hnorm (x_sub (hQ a haε) (hQ b hbε))
      _ = A * ‖(W a - D i w) - (W b - D i w)‖ := by
        rw [coordinates_sub (hQ a haε) (hQ b hbε), hQW a haε, hQW b hbε]
        congr 2
        abel
      _ ≤ A * (‖W a - D i w‖ + ‖W b - D i w‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) hA
      _ ≤ A * (C₂ * |a| + C₂ * |b|) :=
        mul_le_mul_of_nonneg_left (add_le_add (hrem i hi a ha haε) (hrem i hi b hb hbε)) hA
      _ = (A * C₂) * (|a| + |b|) := by ring
      _ ≤ L * (Real.sqrt |a| + Real.sqrt |b|) := mul_le_mul
        (mul_le_mul_of_nonneg_left (le_max_right C₁ C₂) hA)
        (add_le_add (hsqrt a haε) (hsqrt b hbε)) (add_nonneg (abs_nonneg a) (abs_nonneg b)) hL

end QG.Scalar.Geometry.Dirichlet
