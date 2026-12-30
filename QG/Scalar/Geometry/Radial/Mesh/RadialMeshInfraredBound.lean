import QG.Scalar.Geometry.Radial.Mesh.RadialMeshMomentWidth
import QG.Boson.DyadicBound

/-! Convert the pointwise low-frequency amplitude envelope into the
native scalar Fourier Lebesgue L² edge estimate. -/

noncomputable section
open MeasureTheory Filter Metric Set
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (Schedule active r)
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

private theorem sqrt_mul_log_le {x ρ : ℝ} (hx : 0 < x) (hxr : x ≤ ρ) :
    Real.sqrt x * (1 + |Real.log x|) ≤ 3 * Real.sqrt ρ * (1 + |Real.log ρ|) := by
  have hr : 0 < ρ := hx.trans_le hxr
  let u := x / ρ
  have hu : 0 < u := div_pos hx hr
  have hu₁ : u ≤ 1 := (div_le_iff₀ hr).mpr (by simpa using hxr)
  have hs : Real.sqrt u ≤ 1 := by simpa using Real.sqrt_le_sqrt hu₁
  have hlog : Real.sqrt u * |Real.log u| ≤ 2 := by
    have h := Real.log_le_rpow_div (inv_nonneg.mpr hu.le) (show (0 : ℝ) < 1/2 by norm_num)
    rw [Real.log_inv, ← Real.sqrt_eq_rpow, Real.sqrt_inv] at h
    have hs₀ := Real.sqrt_pos.mpr hu
    rw [abs_of_nonpos (Real.log_nonpos hu.le hu₁)]
    apply (le_inv_mul_iff₀ hs₀).mp
    calc
      -Real.log u ≤ (Real.sqrt u)⁻¹ / (1/2) := h
      _ = (Real.sqrt u)⁻¹ * 2 := by ring
  have he : ρ * u = x := by dsimp [u]; field_simp
  rw [← he, Real.sqrt_mul hr.le, Real.log_mul hr.ne' hu.ne']
  have hℓ : |Real.log ρ + Real.log u| ≤ |Real.log ρ| + |Real.log u| := abs_add_le _ _
  calc
    _ ≤ Real.sqrt ρ * Real.sqrt u * (1 + (|Real.log ρ| + |Real.log u|)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hℓ _) (by positivity)
    _ = Real.sqrt ρ * (Real.sqrt u * (1 + |Real.log ρ|) + Real.sqrt u * |Real.log u|) := by ring
    _ ≤ Real.sqrt ρ * (1 * (1 + |Real.log ρ|) + 2) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hs (by positivity)) hlog) (by positivity)
    _ ≤ 3 * Real.sqrt ρ * (1 + |Real.log ρ|) := by
      nlinarith [mul_nonneg (Real.sqrt_nonneg ρ) (abs_nonneg (Real.log ρ))]

private theorem shellMajorant_lpNorm (n : ℕ) :
    lpNorm (shellMajorant n) 2 volume =
      Real.sqrt (∫ x, shellMajorant 0 x ^ 2) * Real.sqrt ((2 : ℝ) ^ n)⁻¹ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    (shellMajorant_mem n).aestronglyMeasurable]
  have hNorm (x : Space3) : ‖shellMajorant n x‖ = shellMajorant n x :=
    Real.norm_of_nonneg (shellMajorant_nonneg n x)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, hNorm]
  rw [show (2 : ℝ)⁻¹ = 1/2 by norm_num, ← Real.sqrt_eq_rpow, shellMajorant_sq,
    div_eq_mul_inv, Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]

/-- A pointwise envelope of order `(1 + |log |k||) / √|k|`
gives the exact first-power logarithmic scalar L² tail. -/
theorem scalar_dyadic_infrared_tail_of_pointwise (f : Space3 → ℂ) (n : ℕ)
    {C : ℝ} (hC : 0 ≤ C)
    (hf : AEStronglyMeasurable f volume)
    (hPoint : ∀ᵐ k ∂(volume : Measure Space3), 0 < ‖k‖ → ‖k‖ ≤ 1 →
      ‖f k‖ ≤ C * (1 + |Real.log ‖k‖|) / Real.sqrt ‖k‖) :
    let ρ : ℝ := ((2 : ℝ) ^ n)⁻¹
    lpNorm ({k : Space3 | ‖k‖ < ρ}.indicator f) 2 volume ≤
      (3 * C * Real.sqrt (∫ x, shellMajorant 0 x ^ 2)) * (ρ * (1 + |Real.log ρ|)) := by
  dsimp only
  let ρ : ℝ := ((2 : ℝ) ^ n)⁻¹
  let low : Set Space3 := {k | ‖k‖ < ρ}
  let D := 3 * C * Real.sqrt ρ * (1 + |Real.log ρ|)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ₁ : ρ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hlow : MeasurableSet low := measurableSet_lt measurable_norm measurable_const
  have hF := hf.indicator hlow
  have hMaj : MemLp (D • shellMajorant n) 2 volume := (shellMajorant_mem n).const_smul D
  have hle : eLpNorm (low.indicator f) 2 volume ≤ eLpNorm (D • shellMajorant n) 2 volume := by
    apply eLpNorm_mono_ae hF
    filter_upwards [hPoint, Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hPointk hk
    have hx : 0 < ‖k‖ := norm_pos_iff.mpr hk
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hD,
      Real.norm_of_nonneg (shellMajorant_nonneg n k)]
    by_cases hkl : k ∈ low
    · have hkr : ‖k‖ ≤ ρ := le_of_lt hkl
      have hi : ‖k‖ ≤ 2 / (2 : ℝ) ^ n := by
        rw [div_eq_mul_inv]
        change ‖k‖ ≤ 2 * ρ
        linarith
      rw [indicator_of_mem hkl, shellMajorant]
      simp only [hi, ite_true]
      have hs : 0 < Real.sqrt ‖k‖ := Real.sqrt_pos.mpr hx
      calc
        ‖f k‖ ≤ C * (1 + |Real.log ‖k‖|) / Real.sqrt ‖k‖ := hPointk hx (hkr.trans hρ₁)
        _ = (C * (Real.sqrt ‖k‖ * (1 + |Real.log ‖k‖|))) / ‖k‖ := by
          apply (div_eq_div_iff hs.ne' hx.ne').mpr
          calc
            _ = C * (1 + |Real.log ‖k‖|) * (Real.sqrt ‖k‖) ^ 2 := by rw [Real.sq_sqrt hx.le]
            _ = _ := by ring
        _ ≤ D / ‖k‖ := div_le_div_of_nonneg_right
          ((mul_le_mul_of_nonneg_left (sqrt_mul_log_le hx hkr) hC).trans_eq (by
            dsimp [D]; ring)) hx.le
        _ = D * (1 / ‖k‖) := by ring
    · rw [indicator_of_notMem hkl, norm_zero]
      exact mul_nonneg hD (shellMajorant_nonneg n k)
  have hNorm : lpNorm (low.indicator f) 2 volume ≤ lpNorm (D • shellMajorant n) 2 volume := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact ENNReal.toNNReal_mono hMaj.eLpNorm_ne_top hle
  refine hNorm.trans_eq ?_
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hD, shellMajorant_lpNorm]
  change D * (Real.sqrt (∫ x, shellMajorant 0 x ^ 2) * Real.sqrt ρ) = _
  dsimp only [D]
  rw [show 3 * C * Real.sqrt ρ * (1 + |Real.log ρ|) *
      (Real.sqrt (∫ x, shellMajorant 0 x ^ 2) * Real.sqrt ρ) =
      (3 * C * Real.sqrt (∫ x, shellMajorant 0 x ^ 2)) *
        ((Real.sqrt ρ) ^ 2 * (1 + |Real.log ρ|)) by ring, Real.sq_sqrt hρ.le]

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The phase of a translation leaves the pointwise Fourier envelope
unchanged. This supplies the moving-width theorem's infrared premise
from a bound on just the native, unshifted scalar reference. -/
theorem continuation_active_native_infrared_of_pointwise (A : Continuation g J)
    (t R : ℝ) (s : Schedule) (j : ℕ) (hR : active R j) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ᵐ k ∂(volume : Measure Space3), 0 < ‖k‖ → ‖k‖ ≤ 1 →
      ‖native R j (A.y t) k sc‖ ≤ C * (1 + |Real.log ‖k‖|) / Real.sqrt ‖k‖)
    (a : Space3) :
    lpNorm ({k : Space3 | ‖k‖ < (r j ^ s.m j)⁻¹}.indicator
      (fun k => DS.translate a (native R j (A.y t)) k sc)) 2 volume ≤
      (3 * C * Real.sqrt (∫ x, shellMajorant 0 x ^ 2)) *
        ((1 + (s.m j : ℝ) * Real.log (r j)) / r j ^ s.m j) := by
  have hValid := amplitude_translated (continuation_active_native_fourier A t R j hR).1 a
  have hNorm (k : Space3) : ‖DS.translate a (native R j (A.y t)) k sc‖ =
      ‖native R j (A.y t) k sc‖ := by
    simp only [DS.translate, smul_eq_mul, Pi.smul_apply, norm_mul,
      show ∀ x : ℝ, ‖cis x‖ = 1 from Complex.norm_exp_I_mul_ofReal, one_mul]
  have hPoint : ∀ᵐ k ∂(volume : Measure Space3), 0 < ‖k‖ → ‖k‖ ≤ 1 →
      ‖DS.translate a (native R j (A.y t)) k sc‖ ≤
        C * (1 + |Real.log ‖k‖|) / Real.sqrt ‖k‖ := by
    filter_upwards [hf] with k hk
    rwa [hNorm]
  have hTail := scalar_dyadic_infrared_tail_of_pointwise _ (j * s.m j) hC
    (hValid.1 sc).aestronglyMeasurable hPoint
  have hDyad : (2 : ℝ) ^ (j * s.m j) = r j ^ s.m j := pow_mul _ _ _
  have hr : (1 : ℝ) ≤ r j := one_le_pow₀ (by norm_num)
  simp only [hDyad] at hTail
  rw [Real.log_inv, abs_neg, Real.log_pow,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hr)),
    mul_comm ((r j ^ s.m j)⁻¹), ← div_eq_mul_inv] at hTail
  exact hTail

/-- Apply the moving-width estimate to the actual native scalar reference
using its unshifted pointwise infrared bound. -/
theorem continuation_active_native_pointwise_moment_moving_halfWidth
    (A : Continuation g J) (t : ℝ) {s : Schedule} (S : ∀ j, Stage s j)
    (radius width : ℕ → ℝ → ℝ) {c C₀ C₁ : ℝ}
    (hc : 0 < c) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    {p q order growth : ℕ} (hpq : q < p) (hPower : p + growth ≤ 32 * order)
    (hWidth : ∀ᶠ j in atTop, ∀ R, active R j → c / s.band j ^ q ≤ width j R)
    (hInfrared : ∀ᶠ j in atTop, ∀ R, active R j →
      ∀ᵐ k ∂(volume : Measure Space3), 0 < ‖k‖ → ‖k‖ ≤ 1 →
        ‖native R j (A.y t) k sc‖ ≤ C₀ * (1 + |Real.log ‖k‖|) / Real.sqrt ‖k‖)
    (hMoments : ∀ᶠ j in atTop, ∀ R, active R j →
      ∀ a ∈ closedBall (0 : Space3) (radius j R),
        ∃ M : ScalarLogAngularMesh (S j) (DS.translate a (native R j (A.y t))) order,
          M.momentNorm ≤ C₁ * s.band j ^ growth) :
    ∀ᶠ R in atTop, ∀ j, active R j → ∀ a ∈ closedBall (0 : Space3) (radius j R),
      lpNorm (fun k => (S j).project (DS.translate a (native R j (A.y t))) k sc -
        DS.translate a (native R j (A.y t)) k sc) 2 volume ≤ width j R / 2 := by
  refine continuation_active_native_moment_moving_halfWidth A t S radius width hc
    (show 0 ≤ 3 * C₀ * Real.sqrt (∫ x, shellMajorant 0 x ^ 2) by positivity)
    hC₁ hpq hPower hWidth ?_ hMoments
  filter_upwards [hInfrared] with j hI R hR a _
  exact continuation_active_native_infrared_of_pointwise A t R s j hR hC₀ (hI R hR) a

end QG.Scalar.Geometry
