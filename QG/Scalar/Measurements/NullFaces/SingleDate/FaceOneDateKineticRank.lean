import QG.Scalar.BlackHoles.Binding.Pressure.FillingCount
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateSharpCoefficient
import QG.ScalarModel.BlackHoles.Binding

/-! The kinetic ceiling at the calibrated flat-equator coefficient. -/

noncomputable section

open QG.ScalarModel.BH
open scoped BigOperators

namespace QG.Scalar.Laboratory

private def ballVolume (r : ℝ) : ℝ := 4 * Real.pi * r ^ 3 / 3

private theorem boseScale_fourth {r : ℝ} (hr : 0 ≤ r) :
    Body.boseScale r ^ 4 = 3 * ballVolume r * Real.pi ^ 2 / 30 := by
  have h : 0 ≤ 3 * ballVolume r * Real.pi ^ 2 / 30 := by
    unfold ballVolume
    positivity
  change ((3 * ballVolume r * Real.pi ^ 2 / 30) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = _
  rw [← Real.rpow_mul_natCast h]
  norm_num

private theorem boseScale_eq_scaled {r : ℝ} (hr : 0 ≤ r) :
    Body.boseScale r = Body.boseScale (1 / 2) * (2 * r) ^ (3 / 4 : ℝ) := by
  have he : 3 * (4 * Real.pi * r ^ 3 / 3) * Real.pi ^ 2 / 30 =
      (3 * (4 * Real.pi * (1 / 2) ^ 3 / 3) * Real.pi ^ 2 / 30) * (2 * r) ^ 3 := by ring
  unfold Body.boseScale
  rw [he, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity)]
  norm_num

/-- Choose inverse temperature `boseScale r * W^(-1/4)` in the original
finite occupation count. The remainder is in units of `W^(3/4)`. -/
theorem oneDateKinetic_rank_bound {I : Type*} [Fintype I] {r W e : ℝ} {q : I → ℝ}
    (hr : 0 < r) (hW : 0 < W) (hq : ∀ i, 0 < q i)
    (hBose : let β := Body.boseScale r * W ^ (-(1 / 4) : ℝ)
      (∑ i, -Real.log (1 - Real.exp (-(β * q i)))) ≤
        (ballVolume r * Real.pi ^ 2 / 30) * β⁻¹ ^ 3 + e * W ^ (3 / 4 : ℝ)) :
    Real.log (QG.Scalar.Binding.affordableOccupations q W).card ≤
      (4 * Body.boseScale r / 3 + e) * W ^ (3 / 4 : ℝ) := by
  let temp := Body.boseScale r
  let β := temp * W ^ (-(1 / 4) : ℝ)
  have htemp : 0 < temp := by
    unfold temp Body.boseScale
    positivity
  have hβ : 0 < β := by
    unfold β
    positivity
  have hβW : β * W = temp * W ^ (3 / 4 : ℝ) := by
    dsimp [β]
    rw [mul_assoc, ← Real.rpow_add_one hW.ne']
    norm_num
  have htemp₄ := boseScale_fourth hr.le
  change temp ^ 4 = _ at htemp₄
  have hRenorm : (ballVolume r * Real.pi ^ 2 / 30) * β⁻¹ ^ 3 =
      temp / 3 * W ^ (3 / 4 : ℝ) := by
    have hVol : ballVolume r * Real.pi ^ 2 / 30 = temp ^ 4 / 3 := by linarith
    rw [hVol, show β = temp * W ^ (-(1 / 4) : ℝ) from rfl, mul_inv, mul_pow,
      ← Real.rpow_neg hW.le, neg_neg, ← Real.rpow_mul_natCast hW.le]
    norm_num
    field_simp
  calc
    _ ≤ β * W + ∑ i, -Real.log (1 - Real.exp (-(β * q i))) :=
      QG.Scalar.Binding.affordableOccupations_log_card_le hq hβ hW.le
    _ ≤ _ := by
      dsimp only at hBose
      change (∑ i, -Real.log (1 - Real.exp (-(β * q i)))) ≤
        (ballVolume r * Real.pi ^ 2 / 30) * β⁻¹ ^ 3 + e * W ^ (3 / 4 : ℝ) at hBose
      rw [hβW, hRenorm] at *
      linarith only [hBose]

/-- The stationary calibration fixes the exact numerical prefactor at
every flat-equator radius ratio. -/
theorem oneDateKinetic_coefficient {radius : Radius} (p : Body.Calibration radius)
    {r y : ℝ} (hr : 0 ≤ r) :
    4 * Body.boseScale r / (3 * p.κ ^ 2) * y ^ (5 / 4 : ℝ) =
      equatorCoefficientAt r y := by
  have hκ : 0 < p.κ := p.price.1
  have hκ₀ : Body.boseScale (1 / 2) = (3 * Real.pi) * p.κ ^ 2 := by
    rw [p.price.2, mul_div_cancel₀ _ (by positivity)]
  rw [boseScale_eq_scaled hr, hκ₀, equatorCoefficientAt]
  field_simp


/-- The kinetic ceiling selected from the true-price test at ratio `y`
has the calibrated `m²` contribution at the same radius ratio. -/
theorem oneDateKinetic_rank_scale {radius : Radius} (p : Body.Calibration radius)
    {r y m : ℝ} (hr : 0 ≤ r) (hy : 0 ≤ y) (hm : 0 ≤ m) :
    (4 * Body.boseScale r / 3) *
        (p.κ ^ (-(8 / 3) : ℝ) * y ^ (5 / 3 : ℝ) * m ^ (8 / 3 : ℝ)) ^ (3 / 4 : ℝ) =
      equatorCoefficientAt r y * m ^ 2 := by
  have hκ : 0 < p.κ := p.price.1
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hκ.le, ← Real.rpow_mul hy, ← Real.rpow_mul hm]
  norm_num [Real.rpow_neg hκ.le, Real.rpow_two]
  rw [← oneDateKinetic_coefficient p hr]
  ring

/-- The smaller comoving radius `r / y` used to form exact native
letters at price `y * m` gives the same sharp coefficient. -/
theorem oneDateKinetic_letter_scale {radius : Radius} (p : Body.Calibration radius)
    {r y m : ℝ} (hr : 0 ≤ r) (hy : 0 < y) :
    (4 * Body.boseScale (r / y) / (3 * p.κ ^ 2)) * (y * m) ^ 2 =
      equatorCoefficientAt r y * m ^ 2 := by
  have h := oneDateKinetic_coefficient p (div_nonneg hr hy.le) (y := 1)
  unfold equatorCoefficientAt at h ⊢
  simp only [Real.one_rpow, mul_one] at h
  rw [h, show 2 * (r / y) = 2 * r / y by ring, Real.div_rpow (by positivity) hy.le]
  have hyPow : y ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
  have hySum : y ^ (3 / 4 : ℝ) * y ^ (5 / 4 : ℝ) = y ^ 2 := by
    rw [← Real.rpow_add hy]
    norm_num [Real.rpow_two]
  rw [mul_pow, ← hySum]
  field_simp


end QG.Scalar.Laboratory
