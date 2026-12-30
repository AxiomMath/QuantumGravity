import QG.Scalar.Measurements.Area.Exterior.AreaExteriorAngularEndpoint
import QG.Scalar.Measurements.Area.Exterior.AreaExteriorMomentProfile

/-! Exact cancellation of the nonoscillating lower endpoint terms. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Laboratory

open private moment_parts invRadial from QG.Scalar.Measurements.Area.Exterior.AreaExteriorMomentCorrection

private theorem vertexMoment_integrable {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0)
    (k : Fin (n+1)) :
    Integrable (fun r => (r⁻¹)^k.val * deriv f r) := by
  rcases k with ⟨k, hk⟩
  cases k with
  | zero =>
    simpa only [pow_zero, one_mul] using
      (hf.continuous_deriv (by simp)).integrable_of_hasCompactSupport hc.deriv
  | succ k =>
    let i : Fin n := ⟨k, by omega⟩
    simpa only [invRadial, i] using (moment_parts i hf hc hs).1

private theorem vertexMoment_zero {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0)
    (hMom : ∀ i : Fin n, (∫ r in Ioi 0, invRadial i r * deriv f r) = 0)
    (k : Fin (n+1)) :
    (∫ r in Ioi 0, (r⁻¹)^k.val * deriv f r) = 0 := by
  rcases k with ⟨k, hk⟩
  cases k with
  | zero =>
    have h := hc.integral_Ioi_deriv_eq (hf.of_le (by simp) : ContDiff ℝ 1 f) 0
    have hf0 : f 0 = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hz => (lt_irrefl (0 : ℝ)) (hs hz))
    rw [hf0, neg_zero] at h
    simpa only [pow_zero, one_mul] using h
  | succ k =>
    let i : Fin n := ⟨k, by omega⟩
    simpa only [invRadial, i] using hMom i

/-- All lower endpoint terms through order n+1 integrate to zero on
the literal area ray. The term at order one uses compact support.
The remaining terms use the inverse-power moments of the same corrected
profile. The nonzero multiplier is i p in the cone read. -/
theorem exteriorAngularVertex_integral_eq_zero {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0)
    (hMom : ∀ i : Fin n, (∫ r in Ioi 0, (r⁻¹)^(i.val+1) * deriv f r) = 0)
    {z : ℂ} (hz : z ≠ 0) (P : ℝ → ℂ) :
    (∫ r in Ioi 0, ((r * deriv f r : ℝ) : ℂ) *
      ∑ k ∈ Finset.range (n+1), ((-1 : ℂ)^k / (z * (r : ℂ))^(k+1)) * iteratedDeriv k P (-1)) = 0 := by
  let T (k : ℕ) (r : ℝ) : ℂ := ((r * deriv f r : ℝ) : ℂ) *
    (((-1 : ℂ)^k / (z * (r : ℂ))^(k+1)) * iteratedDeriv k P (-1))
  let C (k : ℕ) : ℂ := ((-1 : ℂ)^k / z^(k+1)) * iteratedDeriv k P (-1)
  have hEq (k : ℕ) : T k =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun r => C k * ((((r⁻¹)^k * deriv f r) : ℝ) : ℂ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < r from hr).ne'
    simp only [T, C, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, pow_succ, mul_pow,
      inv_pow]
    field_simp
  have hInt (k : ℕ) (hk : k ∈ Finset.range (n+1)) :
      IntegrableOn (T k) (Ioi 0) := by
    have h := (vertexMoment_integrable hf hc hs ⟨k, Finset.mem_range.mp hk⟩).integrableOn
      (s := Ioi 0)
    exact ((Complex.ofRealCLM.integrable_comp h).const_mul (C k)).congr (hEq k).symm
  simp_rw [Finset.mul_sum]
  change (∫ r in Ioi 0, ∑ k ∈ Finset.range (n+1), T k r) = 0
  rw [integral_finsetSum _ hInt]
  apply Finset.sum_eq_zero
  intro k hk
  rw [integral_congr_ae (hEq k), integral_const_mul, integral_complex_ofReal]
  have he := vertexMoment_zero hf hc hs hMom ⟨k, Finset.mem_range.mp hk⟩
  simp only [he, Complex.ofReal_zero, mul_zero]

end QG.Scalar.Laboratory
