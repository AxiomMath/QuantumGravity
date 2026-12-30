import QG.Scalar.Laboratory.Newton.Flow.NewtonDyadGradient
import QG.Scalar.Laboratory.Newton.Flow.NewtonMassPartition

/-! Normalization and support of the limiting dyadic gradients. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open ScalarModel Geometry.Dirichlet
open Canonical.CellRegion (scale)

set_option autoImplicit false
set_option synthInstance.maxSize 2048

/-- The normalized mass cut weights sum to one, and their derivatives
cancel on the same finite list. -/
theorem newton_dyad_gradient_sum (c : Constants) {a e L : ℝ}
    (ha : 0 < a) (he : 0 < e) (hL : 0 < L) (hE : 2 * (c.mass * a) < L * e)
    (I : Finset ℕ) (hI : ∀ i, i ∈ I ↔
      L * e / 4 ≤ c.mass * a * scale i ∧ c.mass * a * scale i ≤ 4 * (L * e))
    (R : ℝ) (x g : ↥freeSpace) :
    (∑ i ∈ I, newtonDyadGradient c a (L / scale i) e R x g) = g := by
  let u (i : ℕ) := L / scale i * e
  let p := newtonMassCut c a
  let A (i : ℕ) := (u i) ^ 2 * p (u i)
  let B (i : ℕ) := (L / scale i) * (2 * u i * p (u i) + (u i) ^ 2 * deriv p (u i))
  obtain ⟨hValue, hDeriv⟩ := newton_mass_partition c ha he hL hE I hI
  have hA : ∑ i ∈ I, A i = c.mass ^ 2 := hValue
  have hB : ∑ i ∈ I, B i = 0 := hDeriv
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hNorm : c.mass⁻¹ ^ 2 * c.mass ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hm.ne', one_pow]
  change (∑ i ∈ I, (c.mass⁻¹ ^ 2) • (A i • g + (B i * R) • x)) = g
  rw [← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul,
    ← Finset.sum_mul, hA, hB, zero_mul, zero_smul, add_zero, smul_smul, hNorm, one_smul]

/-- The dyadic gradient vanishes outside the closed collar of its scaled energy. -/
theorem newton_dyad_gradient_off (c : Constants) {a s e : ℝ} (ha : 0 < a)
    (hOff : s * e ∉ Icc (5 / 8 * (c.mass * a)) (7 / 4 * (c.mass * a)))
    (R : ℝ) (x g : ↥freeSpace) :
    newtonDyadGradient c a s e R x g = 0 := by
  have hSupport : s * e ∉ tsupport (newtonMassCut c a) :=
    fun h => hOff (newton_mass_cut_support c ha h)
  have hp := image_eq_zero_of_notMem_tsupport hSupport
  have hd := deriv_of_notMem_tsupport hSupport
  simp only [newtonDyadGradient, hp, hd, mul_zero, zero_mul, add_zero, zero_smul, smul_zero]

end QG.Scalar.Laboratory
