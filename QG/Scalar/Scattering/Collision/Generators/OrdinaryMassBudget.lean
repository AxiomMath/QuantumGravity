import QG.Scalar.Scattering.Collision.Generators.OrdinaryWeightedFibre
import QG.Scalar.Scattering.Collision.Generators.OrdinaryCeilingChoice
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The compensated ordinary envelope in units of the dimensionless mass. -/

noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel

theorem normalizedOrdinaryEnvelope_mass_budget {K m : ℝ} (hK : 0 ≤ K) (hm : 0 < m)
    (c : Constants) (d : ℕ) (hd : 4 ≤ d) (hz : c.vertex * m ≤ 1) :
    let z := c.vertex * m
    let ℓ := 1 + Real.log (1/z)
    normalizedOrdinaryEnvelope K c d m * m^(d-4) ≤
      (K * 2^d) * c.vertex ^ ((d : ℝ)/2) * z ^ ((d : ℝ)/2-2) * ℓ^((d-2)*d+d) := by
  intro z ℓ
  have hc := vertex_pos c
  have hz₀ : 0 < z := mul_pos hc hm
  have hℓ : 1 ≤ ℓ := le_add_of_nonneg_right (Real.log_nonneg ((le_div_iff₀ hz₀).mpr (by simpa using hz)))
  have hℓp : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hroot : 0 < 2 * Real.sqrt ℓ := by positivity
  have hden : Real.sqrt ((m / (2 * Real.sqrt ℓ))^d) =
      m ^ ((d : ℝ)/2) / (2 * Real.sqrt ℓ)^((d : ℝ)/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hm.le hroot.le),
      Real.div_rpow hm.le hroot.le]
    rw [div_eq_mul_inv, one_div]
    ring_nf
  have hcost : (2 * Real.sqrt ℓ)^((d : ℝ)/2) ≤ 2^d * ℓ^d := by
    have hr₁ : 1 ≤ Real.sqrt ℓ := Real.sqrt_one ▸ Real.sqrt_le_sqrt hℓ
    have hr₂ : Real.sqrt ℓ ≤ ℓ := by
      have he : Real.sqrt ℓ ≤ Real.sqrt (ℓ^2) := Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_sq hℓp.le] at he
    have hd₀ : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
    have hd₁ : (d : ℝ)/2 ≤ d := by linarith
    calc
      _ ≤ (2 * Real.sqrt ℓ)^((d : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hd₁
      _ = (2 * Real.sqrt ℓ)^d := Real.rpow_natCast _ _
      _ ≤ (2 * ℓ)^d := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := mul_pow _ _ _
  have hm' : m^2 * m^(d-4) / m^((d : ℝ)/2) = m^((d : ℝ)/2-2) := by
    rw [← pow_add, div_eq_mul_inv, ← Real.rpow_neg hm.le, ← Real.rpow_natCast, ← Real.rpow_add hm]
    congr 1
    have he : 2 + (d-4) = d-2 := by omega
    rw [he, Nat.cast_sub (by omega : 2 ≤ d)]
    push_cast
    ring
  have hcouple : c.vertex^(d-2) * m^((d : ℝ)/2-2) =
      c.vertex^((d : ℝ)/2) * z^((d : ℝ)/2-2) := by
    rw [show z = c.vertex * m from rfl, Real.mul_rpow hc.le hm.le, ← mul_assoc, ← Real.rpow_add hc,
      show (d : ℝ)/2 + ((d : ℝ)/2-2) = (d : ℝ)-2 by ring,
      show (d : ℝ)-2 = ((d-2 : ℕ) : ℝ) by exact_mod_cast (Nat.cast_sub (by omega : 2 ≤ d) : ((d-2 : ℕ) : ℝ) = (d : ℝ) - 2).symm,
      Real.rpow_natCast]
  change (K * c.vertex^(d-2) * m^2 * (max 1 ℓ)^((d-2)*d) /
      Real.sqrt ((m / (2 * Real.sqrt ℓ))^d)) * m^(d-4) ≤ _
  rw [max_eq_right hℓ, hden]
  calc
    _ = (K * (c.vertex^(d-2) * (m^2 * m^(d-4) / m^((d : ℝ)/2))) *
        ℓ^((d-2)*d)) * (2 * Real.sqrt ℓ)^((d : ℝ)/2) := by
      rw [div_div_eq_mul_div]
      ring
    _ ≤ (K * (c.vertex^(d-2) * (m^2 * m^(d-4) / m^((d : ℝ)/2))) *
        ℓ^((d-2)*d)) * (2^d * ℓ^d) := by
      have hp := Real.rpow_pos_of_pos hm ((d : ℝ)/2)
      exact mul_le_mul_of_nonneg_left hcost (by positivity)
    _ = _ := by rw [hm', hcouple, pow_add]; ring

/-- Compensation by the energy-bounded removal waves changes the prefactor
from a pure coupling power to a power of the dimensionless lab energy. -/
theorem normalizedOrdinaryEnvelope_removal_budget {K m D : ℝ} (hK : 0 ≤ K) (hm : 0 < m)
    (hD : 0 ≤ D) (c : Constants) (d : ℕ) (hd : 4 ≤ d) (hz : c.vertex * m ≤ 1) :
    let z := c.vertex * m
    let ℓ := 1 + Real.log (1/z)
    normalizedOrdinaryEnvelope K c d m * m^(d-4) * Real.sqrt (D^d) ≤
      (K * 2^d) * (c.vertex * D)^((d : ℝ)/2) * z^((d : ℝ)/2-2) * ℓ^((d-2)*d+d) := by
  intro z ℓ
  have h := normalizedOrdinaryEnvelope_mass_budget hK hm c d hd hz
  refine (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)).trans_eq ?_
  have hs : Real.sqrt (D^d) = D^((d : ℝ)/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hD]
    congr 1
    ring
  rw [hs, Real.mul_rpow (vertex_pos c).le hD]
  ring

end QG.Scalar.Scattering
