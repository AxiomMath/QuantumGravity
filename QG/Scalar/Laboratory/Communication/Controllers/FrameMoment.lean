import QG.Scalar.Laboratory.Communication.Controllers.FrameTranslation
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Plane
import QG.Scalar.Laboratory.Controls.LabFrameColumnComparison
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Centered momentum moments from right position differences on the original frame. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab
open private QG.Scalar.Laboratory.toLp_norm_sq from QG.Scalar.Laboratory.Controls.LabFrameColumnComparison
open private FrameL2 from QG.Scalar.Laboratory.Communication.Controllers.FrameTranslation

set_option autoImplicit false
set_option maxHeartbeats 950000

variable {c : Constants} {x : Realized c} {j : ℕ}

private theorem frame_axis_inner (p : Space3) (k : Axis) : ⟪p, axis k⟫_ℝ = p k := by
  rw [real_inner_comm, axis, EuclideanSpace.inner_single_left]
  simp

private theorem frame_axis_sum (p : Forty) (i : Fin 40) (k : Axis) (r : ℝ) :
    (∑ a, ⟪p a, Function.update (0 : Forty) i (r • axis k) a⟫_ℝ) = r * p i k := by
  rw [Finset.sum_eq_single i]
  · rw [Function.update_self, real_inner_smul_right, frame_axis_inner]
  · intro a _ ha
    simp [Function.update_of_ne ha]
  · simp

private theorem norm_cis_difference_slope (a b W : ℝ) :
    Tendsto (fun r : ℝ => ENNReal.ofReal (‖r⁻¹ • (cis (a * r) - cis (b * r))‖ ^ 2 * W))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal ((a - b) ^ 2 * W))) := by
  have h₀ : cis 0 = 1 := by simp [cis]
  have h := ((Barriers.hasDerivAt_cis a 0).sub (Barriers.hasDerivAt_cis b 0)).tendsto_slope_zero_right
  simp only [Pi.sub_apply, zero_add, mul_zero, h₀, sub_self, sub_zero, mul_one, ← mul_sub,
    ← Complex.ofReal_sub] at h
  have h' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((h.norm.pow 2).mul_const W)
  simpa only [Function.comp_def, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    sq_abs] using h'

/-- For each label and each Cartesian direction the right translation budget
gives the full second moment about the original carrier. Both the Fourier
integral and the countable sum are retained in the bound. -/
theorem frameFourier_coordinate_moment (u : ℕ → FrameL2 x) (i : Fin 40) (k : Axis)
    {B : ℝ≥0∞} (h : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (∑' l, ENNReal.ofReal (‖frameTranslate x (Function.update 0 i (r • axis k)) (u l) -
        cis (physicalS j * side i * bandSlot j i * (r • axis k) 2) • u l‖ ^ 2)) ≤
        ENNReal.ofReal (r ^ 2) * B) :
    (∑' l, ∫⁻ p, ENNReal.ofReal ((physicalS j *
      (c.length * p i k - side i * bandSlot j i * (axis k) 2)) ^ 2 *
      ‖frameFourier x j (u l) p‖ ^ 2)) ≤ B := by
  let Y (r : ℝ) : Forty := Function.update 0 i (r • axis k)
  let a (p : Forty) := physicalS j * c.length * p i k
  let b := physicalS j * side i * bandSlot j i * (axis k) 2
  let d (r : ℝ) (l : ℕ) := frameTranslate x (Y r) (u l) - cis (b * r) • u l
  let f (l : ℕ) := frameFourier x j (u l)
  let G (r : ℝ) (l : ℕ) (p : Forty) :=
    ENNReal.ofReal (‖r⁻¹ • (cis (a p * r) - cis (b * r))‖ ^ 2 * ‖f l p‖ ^ 2)
  have hb (r : ℝ) : b * r = physicalS j * side i * bandSlot j i * (r • axis k) 2 := by
    rw [PiLp.smul_apply, smul_eq_mul]
    dsimp only [b]
    ring
  have ha (p : Forty) :
      a p - b = physicalS j * (c.length * p i k - side i * bandSlot j i * (axis k) 2) := by
    dsimp only [a, b]
    ring
  have hm (r : ℝ) (l : ℕ) : AEMeasurable (G r l) volume := by
    have hA : Continuous (fun p => ‖r⁻¹ • (cis (a p * r) - cis (b * r))‖ ^ 2) := by
      unfold a cis
      fun_prop
    exact (hA.aemeasurable.mul ((Lp.aestronglyMeasurable (f l)).norm.aemeasurable.pow_const 2)).ennreal_ofReal
  have he (r : ℝ) (l : ℕ) :
      ⇑(frameFourier x j (d r l)) =ᵐ[volume]
        fun p => (cis (a p * r) - cis (b * r)) • f l p := by
    simp only [d, map_sub, map_smul]
    filter_upwards [Lp.coeFn_sub (frameFourier x j (frameTranslate x (Y r) (u l)))
        (cis (b * r) • f l), Lp.coeFn_smul (cis (b * r)) (f l),
      frameFourier_translate (j := j) (Y r) (u l)] with p h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply, h₃, sub_smul]
    change cis (physicalS j * c.length * ∑ m, ⟪p m, Y r m⟫_ℝ) • f l p - _ = _
    rw [show (∑ m, ⟪p m, Y r m⟫_ℝ) = r * p i k from frame_axis_sum p i k r]
    rw [show physicalS j * c.length * (r * p i k) = a p * r by dsimp only [a]; ring]
  have hI (r : ℝ) (l : ℕ) :
      (∫⁻ p, G r l p) = ENNReal.ofReal ((r ^ 2)⁻¹) * ENNReal.ofReal (‖d r l‖ ^ 2) := by
    let v := frameFourier x j (d r l)
    have hn := QG.Scalar.Laboratory.toLp_norm_sq (Lp.memLp v)
    rw [Lp.toLp_coeFn, LinearIsometryEquiv.norm_map] at hn
    rw [hn, ← lintegral_const_mul'' _ ((Lp.aestronglyMeasurable v).norm.aemeasurable.pow_const 2).ennreal_ofReal]
    apply lintegral_congr_ae
    filter_upwards [he r l] with p hp
    dsimp only [G]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg r)), hp, norm_smul, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, mul_pow, mul_assoc]
  have hBound : ∀ᶠ r : ℝ in 𝓝[>] 0, (∑' l, ∫⁻ p, G r l p) ≤ B := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), h] with r hr hR
    have hr' : 0 < r ^ 2 := pow_pos hr 2
    simp_rw [hI r]
    rw [ENNReal.tsum_mul_left]
    have hR' : (∑' l, ENNReal.ofReal (‖d r l‖ ^ 2)) ≤ ENNReal.ofReal (r ^ 2) * B := by
      simpa only [d, Y, hb] using hR
    calc
      _ ≤ ENNReal.ofReal ((r ^ 2)⁻¹) * (ENNReal.ofReal (r ^ 2) * B) := by gcongr
      _ = B := by rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hr'.le),
        inv_mul_cancel₀ hr'.ne', ENNReal.ofReal_one, one_mul]
  have hlim (l : ℕ) (p : Forty) :
      liminf (fun r => G r l p) (𝓝[>] 0) =
        ENNReal.ofReal ((a p - b) ^ 2 * ‖f l p‖ ^ 2) :=
    (norm_cis_difference_slope (a p) b (‖f l p‖ ^ 2)).liminf_eq
  calc
    _ = ∑' l, ∫⁻ p, liminf (fun r => G r l p) (𝓝[>] 0) := by simp only [hlim, ha, f]
    _ ≤ ∑' l, liminf (fun r => ∫⁻ p, G r l p) (𝓝[>] 0) :=
      ENNReal.tsum_le_tsum fun l => lintegral_liminf_le' (fun r => hm r l)
    _ ≤ liminf (fun r => ∑' l, ∫⁻ p, G r l p) (𝓝[>] 0) := by
      simp_rw [← lintegral_count]
      exact lintegral_liminf_le (fun _ => measurable_of_countable _)
    _ ≤ B := liminf_le_of_frequently_le' hBound.frequently

end QG.Scalar.Measurements.Laboratory
