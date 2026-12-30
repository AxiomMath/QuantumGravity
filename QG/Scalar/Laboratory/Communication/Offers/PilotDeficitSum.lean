import QG.ScalarModel.WordArray
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Summing the reflected deficit against a normalized outgoing family. -/

noncomputable section

open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel

set_option autoImplicit false

private theorem young_norm_add_sq {H : Hilbert} (p q : H.E) {η : ℝ} (hη : 0 < η) :
    ‖p + q‖ ^ 2 ≤ (1 + η) * ‖p‖ ^ 2 + (1 + 1 / η) * ‖q‖ ^ 2 := by
  have hProduct : 2 * ‖p‖ * ‖q‖ ≤ η * ‖p‖ ^ 2 + ‖q‖ ^ 2 / η := by
    calc
      _ ≤ (η ^ 2 * ‖p‖ ^ 2 + ‖q‖ ^ 2) / η :=
        (le_div_iff₀ hη).mpr (by nlinarith only [sq_nonneg (η * ‖p‖ - ‖q‖)])
      _ = _ := by field_simp
  have hAdd := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le p q) 2
  rw [div_eq_mul_inv] at hProduct
  simp only [one_div]
  nlinarith only [hAdd, hProduct]

/-- Aggregate squared error for a family of reflected column deficits.
Here `p` denotes the lifted columns, `z` the uncompressed targets, `v`
the incoming family, and `x` the normalized outgoing family. Every column
uses the same lower bound on the pulse weight. -/
theorem pilotDeficit_sum_le {H : Hilbert} {ι : Type*}
    (x v p z : ι → H.E) (R : ι → ℝ) {w η δ : ℝ}
    (hη : 0 < η) (hηMax : η ≤ 1 / 2) (hw : 1 - η ≤ w)
    (hDef : ∀ i, ‖z i - p i‖ ^ 2 + 4 * ‖p i‖ ^ 2 ≤
      (2 + 2 / w^2) * ‖v i‖ ^ 2 + 10 * (R i)^2 / w^2)
    (hX : (∑' i, ENNReal.ofReal (‖x i‖ ^ 2)) = 1)
    (hV : (∑' i, ENNReal.ofReal (‖v i‖ ^ 2)) = 1)
    (hR : (∑' i, ENNReal.ofReal ((R i)^2)) ≤ ENNReal.ofReal (δ^2))
    (hClose : (∑' i, ENNReal.ofReal (‖x i - p i‖ ^ 2)) ≤ ENNReal.ofReal (4 * η^2)) :
    (∑' i, ENNReal.ofReal (‖x i - z i‖ ^ 2)) ≤ ENNReal.ofReal (512 * (η + δ^2)) := by
  have hwHalf : (1 / 2 : ℝ) ≤ w := by linarith
  have hwPos : 0 < w := by linarith
  have hOne : 0 ≤ 1 - η := by linarith
  have hwSq : (1 / 4 : ℝ) ≤ w^2 := by
    simpa only [div_pow, one_pow, show (2 : ℝ)^2 = 4 by norm_num] using
      pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 / 2 by norm_num) hwHalf 2
  have hwSq' := pow_le_pow_left₀ hOne hw 2
  have hInv : 1 / w^2 ≤ 1 + 8 * η := by
    apply (div_le_iff₀ (by positivity : 0 < w^2)).mpr
    have h := mul_le_mul_of_nonneg_left hwSq hη.le
    nlinarith only [hwSq', sq_nonneg η, h]
  have hVcoeff : 2 + 2 / w^2 ≤ 4 + 16 * η := by
    linarith only [hInv, show 2 / w^2 = 2 * (1 / w^2) by ring]
  have hRcoeff : 10 / w^2 ≤ 40 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [hwSq])
  have hXpos : 0 ≤ 8 * (1 - η) := by positivity
  have hVpos : 0 ≤ 8 + 32 * η := by positivity
  have hEpos : 0 ≤ 10 + 8 / η := by positivity
  have hPoint (i : ι) : ‖x i - z i‖ ^ 2 + (8 * (1 - η)) * ‖x i‖ ^ 2 ≤
      (8 + 32 * η) * ‖v i‖ ^ 2 + 80 * (R i)^2 + (10 + 8 / η) * ‖x i - p i‖ ^ 2 := by
    have hYoung := young_norm_add_sq (p i) (x i - p i) hη
    rw [add_sub_cancel] at hYoung
    have hYoungScaled :
        (8 * (1 - η)) * ‖x i‖ ^ 2 ≤
          8 * ‖p i‖ ^ 2 + (8 * (1 + 1 / η)) * ‖x i - p i‖ ^ 2 := by
      refine (mul_le_mul_of_nonneg_left hYoung hXpos).trans ?_
      rw [mul_add, ← mul_assoc, ← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg η]) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (by gcongr; linarith) (sq_nonneg _))
    have hTriangle := young_norm_add_sq (x i - p i) (p i - z i) (η := 1) (by norm_num)
    rw [sub_add_sub_cancel, norm_sub_rev (p i) (z i)] at hTriangle
    norm_num at hTriangle
    have hD : ‖z i - p i‖ ^ 2 + 4 * ‖p i‖ ^ 2 ≤
        (4 + 16 * η) * ‖v i‖ ^ 2 + 40 * (R i)^2 := by
      refine (hDef i).trans (add_le_add (mul_le_mul_of_nonneg_right hVcoeff (sq_nonneg _)) ?_)
      rw [show 10 * (R i)^2 / w^2 = (10 / w^2) * (R i)^2 by ring]
      exact mul_le_mul_of_nonneg_right hRcoeff (sq_nonneg _)
    rw [show 10 + 8 / η = 2 + 8 * (1 + 1 / η) by ring]
    linarith only [hYoungScaled, hTriangle, hD]
  have hSum :
      (∑' i, ENNReal.ofReal (‖x i - z i‖ ^ 2)) +
          ENNReal.ofReal (8 * (1 - η)) * (∑' i, ENNReal.ofReal (‖x i‖ ^ 2)) ≤
        ENNReal.ofReal (8 + 32 * η) * (∑' i, ENNReal.ofReal (‖v i‖ ^ 2)) +
          ENNReal.ofReal 80 * (∑' i, ENNReal.ofReal ((R i)^2)) +
          ENNReal.ofReal (10 + 8 / η) * (∑' i, ENNReal.ofReal (‖x i - p i‖ ^ 2)) := by
    simp only [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro i
    have hRpos : (0 : ℝ) ≤ 80 := by norm_num
    simpa only [ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg hXpos (sq_nonneg _)),
      ENNReal.ofReal_add (mul_nonneg hVpos (sq_nonneg _)) (mul_nonneg hRpos (sq_nonneg _)),
      ENNReal.ofReal_add (add_nonneg (mul_nonneg hVpos (sq_nonneg _))
        (mul_nonneg hRpos (sq_nonneg _))) (mul_nonneg hEpos (sq_nonneg _)),
      ENNReal.ofReal_mul hXpos, ENNReal.ofReal_mul hVpos, ENNReal.ofReal_mul hRpos,
      ENNReal.ofReal_mul hEpos] using ENNReal.ofReal_le_ofReal (hPoint i)
  rw [hX, hV, mul_one, mul_one] at hSum
  apply ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top
  refine hSum.trans ((add_le_add (add_le_add_right (mul_le_mul' le_rfl hR) _)
    (mul_le_mul' le_rfl hClose)).trans ?_)
  have hRpos : (0 : ℝ) ≤ 80 := by norm_num
  rw [← ENNReal.ofReal_mul hRpos, ← ENNReal.ofReal_mul hEpos,
    ← ENNReal.ofReal_add hVpos (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) hXpos]
  apply ENNReal.ofReal_le_ofReal
  have hCloseScale : (10 + 8 / η) * (4 * η^2) = 40 * η^2 + 32 * η := by
    field_simp
    ring
  rw [hCloseScale]
  have hηSq := mul_le_mul_of_nonneg_right hηMax hη.le
  nlinarith only [hηSq, hη.le, sq_nonneg δ]

end QG.Scalar.Measurements.Laboratory
