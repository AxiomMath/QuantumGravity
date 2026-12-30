import QG.Scalar.Dynamics.Radiation.Counting.LargeClassicalReturn
import QG.Scalar.Dynamics.Radiation.Counting.LargeFittedMoments
import QG.Scalar.Geometry.Flow.WordNorm

/-! Integrate the fitted gradient comparison along the segment to the endpoint. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open QG.Scalar.Geometry (x_add x_smul xNorm_smul xNorm_add_le)
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp pair_sub_left)
open private xWeight_zero from QG.Scalar.Geometry.Dirichlet.FluxLaw
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {d : History}
    {L b : ℕ → ℝ} {y : ℕ → Amp} {r : Amp}

/-- The closing endpoint is of order two in every fixed smooth energy norm,
including when the strength is zero. -/
theorem FittedReturn.closing_size (h : FittedReturn e d b y) (hr : Canonical.ReturnWave e d r)
    (hb : Tendsto b atTop (𝓝 0)) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, xNorm m (y n) ≤ C * b n ^ 2 := by
  obtain ⟨ε,hε,hFit⟩ := h.2 m
  obtain ⟨B,hB,hCan⟩ := closing_canonical_remainder hr m
  let C := 1 + B + xNorm m (toEnergy c r)
  refine ⟨C,add_nonneg (add_nonneg zero_le_one hB) (Real.sqrt_nonneg _),?_⟩
  have hAbs : Tendsto (fun n => |b n|) atTop (𝓝 0) := by simpa only [abs_zero] using hb.abs
  filter_upwards [hFit,hb.eventually hCan,hε.eventually_le_const zero_lt_one,
    hAbs.eventually_le_const zero_lt_one] with n hFit hCan hε hAbs
  let u := y n - Canonical.follow e (scaled (b n) d)
  let v := Canonical.follow e (scaled (b n) d) - b n ^ 2 • toEnergy c r
  let z := b n ^ 2 • toEnergy c r
  have hu : X m u := hFit.2.1
  have hv : X m v := hCan.2.1
  have hz : X m z := x_smul _ (hr.2.1 m)
  have huN : xNorm m u ≤ b n ^ 2 :=
    (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans
      (hFit.2.2.trans (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hε (sq_nonneg (b n))))
  have hvN : xNorm m v ≤ B * b n ^ 2 := by
    apply (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans (hCan.2.2.trans ?_)
    rw [pow_succ, sq_abs]
    simpa only [mul_one,mul_assoc] using
      mul_le_mul_of_nonneg_left hAbs (mul_nonneg hB (sq_nonneg (b n)))
  have hzN : xNorm m z = b n ^ 2 * xNorm m (toEnergy c r) := by
    dsimp only [z]
    rw [xNorm_smul _ (hr.2.1 m), abs_of_nonneg (sq_nonneg _)]
  have hAdd : u + v + z = y n := by dsimp only [u,v,z]; abel
  rw [← hAdd]
  calc
    _ ≤ (xNorm m u + xNorm m v) + xNorm m z :=
      (xNorm_add_le (x_add hu hv) hz).trans (add_le_add (xNorm_add_le hu hv) le_rfl)
    _ ≤ (b n ^ 2 + B * b n ^ 2) + b n ^ 2 * xNorm m (toEnergy c r) :=
      add_le_add (add_le_add huN hvN) hzN.le
    _ = C * b n ^ 2 := by dsimp only [C]; ring

private theorem free_energy_ray_derivative {z : Amp} (hz : Amplitude z) (t : ℝ) :
    HasDerivAt (fun u : ℝ => normAmp (u • z) ^ 2) (2 * (pairAmp (t • z) z).re) t := by
  have hfun : (fun u : ℝ => normAmp (u • z) ^ 2) = fun u => u ^ 2 * normAmp z ^ 2 := by
    funext u
    rw [normAmp_real_smul _ hz, mul_pow, sq_abs]
  rw [hfun, show (pairAmp (t • z) z).re = t * normAmp z ^ 2 by
    change (pairAmp ((t : ℂ) • z) z).re = _
    rw [pair_smul_left, Complex.conj_ofReal, pair_norm_sq hz, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]]
  convert (((hasDerivAt_id' t).pow 2).mul_const (normAmp z ^ 2)) using 1
  simp [mul_assoc]

/-- The uniform gradient error on the physical segment gives the fitted
energy error of order six and the fitted gradient error of order four. -/
theorem fittedEndpoint_of_segment_gradient (h : FittedReturn e d b y)
    (hr : Canonical.ReturnWave e d r) (hb : Tendsto b atTop (𝓝 0))
    (F : ℝ → Amp → ℝ) (grad : ℕ → ℝ → Amp)
    (hRay : ∀ᶠ n in atTop, F (L n) 0 = 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => F (L n) (u • y n)) (2 * (pairAmp (grad n t) (y n)).re) t)
    (hGrad : ∀ m : ℕ, ∃ B ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      X m (grad n t - t • y n) ∧ xNorm m (grad n t - t • y n) ≤ B * |b n| ^ 4) :
    FittedEndpoint e d L b y (fun n => grad n 1) F := by
  refine ⟨h, ?_, fun m => ?_⟩
  · obtain ⟨C,hC,hSize⟩ := h.closing_size hr hb 0
    obtain ⟨B,hB,hGrad⟩ := hGrad 0
    refine ⟨2 * B * C, ?_⟩
    filter_upwards [hSize,hRay,hGrad] with n hSize ⟨hF₀,hRay⟩ hGrad
    have hy : Amplitude (y n) := by simpa only [X,xWeight_zero] using h.1 n 0
    rw [xNorm_zero_eq_normAmp] at hSize
    let E (t : ℝ) := F (L n) (t • y n) - normAmp (t • y n) ^ 2
    have hD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivAt E (2 * (pairAmp (grad n t - t • y n) (y n)).re) t := by
      obtain ⟨hX,_⟩ := hGrad t ht
      have hScaled : Amplitude (t • y n) := line_valid hy _
      have hDiff : Amplitude (grad n t - t • y n) := by
        simpa only [X,xWeight_zero] using hX
      have hG : Amplitude (grad n t) := by
        simpa only [sub_add_cancel] using amplitude_add hDiff hScaled
      convert (hRay t ht).sub (free_energy_ray_derivative hy t) using 1
      rw [pair_sub_left hG hScaled hy, Complex.sub_re, mul_sub]
    have hBound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        ‖deriv E t‖ ≤ 2 * B * C * |b n| ^ 6 := by
      obtain ⟨hX,hNorm⟩ := hGrad t ht
      have hDiff : Amplitude (grad n t - t • y n) := by
        simpa only [X,xWeight_zero] using hX
      rw [xNorm_zero_eq_normAmp] at hNorm
      rw [(hD t ht).deriv, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        _ ≤ 2 * (normAmp (grad n t - t • y n) * normAmp (y n)) :=
          mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (pair_bound hDiff hy)) (by norm_num)
        _ ≤ 2 * ((B * |b n| ^ 4) * (C * b n ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hNorm hSize (Real.sqrt_nonneg _) (mul_nonneg hB (by positivity))) (by norm_num)
        _ = _ := by rw [← sq_abs (b n)]; ring
    have hCost := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hD t ht).differentiableAt) hBound (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one)
    simpa only [E, zero_smul, hF₀,normAmp_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),
      sub_zero, one_smul, Real.norm_eq_abs, abs_one, mul_one] using hCost
  · obtain ⟨B,_,hGrad⟩ := hGrad m
    refine ⟨B, ?_⟩
    filter_upwards [hGrad] with n hGrad
    simpa only [one_smul] using hGrad 1 (right_mem_Icc.mpr zero_le_one)

end QG.Scalar.Dynamics.Radiation
