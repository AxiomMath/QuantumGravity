import QG.Scalar.Scattering.LateTime.Waves.LateSliceIntegral

/-! The scalar (L^2) majorant for the dilated physical spectator lift. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

open private lateSliceIntegral_density from QG.Scalar.Scattering.LateTime.Waves.LateSliceIntegral

/-- The compact spectator set supplies a single (L^2) bound on its
dilated, weighted scalar majorant, uniformly in the date and scale. -/
theorem late_weight_norm (c : Constants) {n : ℕ} {S : Set (Shell n)} (hS : IsCompact S)
    (hleg : ∀ z ∈ S, ∀ i, z i ≠ 0) :
    ∃ C ≥ (0 : ℝ), ∀ {a : ℝ}, 0 < a → ∀ (t D : ℝ), 0 ≤ D →
      ∃ W : Shell n → ℝ, MemLp W 2 volume ∧ Real.sqrt (∫ z, W z ^ 2) ≤ C * D ∧
        ∀ᵐ z : Shell n ∂volume,
          W ((c.hbar⁻¹ * a) • z) = ‖lateSliceWeight c a t z‖ * S.indicator (fun _ => D) z := by
  let ρ := S.indicator (onShell : Shell n → ℝ)
  let L := ∫ z, ρ z
  have hρ : Integrable ρ volume := lateSliceIntegral_density hS hleg
  have hL : 0 ≤ L := integral_nonneg (indicator_nonneg fun z _ => onShell_nonneg z)
  refine ⟨Real.sqrt L, Real.sqrt_nonneg _, ?_⟩
  intro a ha t D hD
  let b := c.hbar⁻¹ * a
  let q := b ^ (3 * n)
  let G (z : Shell n) := ‖lateSliceWeight c a t z‖ * S.indicator (fun _ => D) z
  let W (z : Shell n) := G (b⁻¹ • z)
  have hb : 0 < b := mul_pos (inv_pos.mpr c.quantum) ha
  have hq : 0 < q := pow_pos hb _
  have hDim : Module.finrank ℝ (Shell n) = 3 * n := by
    simp [Shell, Module.finrank_pi_fintype, Nat.mul_comm]
  have hscaled (z : Shell n) : q * G z ^ 2 = ρ z * D ^ 2 := by
    by_cases hz : z ∈ S
    · have hw := late_slice_weight c ha t (hleg z hz)
      rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul] at hw
      have hweight : q * ‖lateSliceWeight c a t z‖ ^ 2 = onShell z :=
        Complex.ofReal_injective hw
      simp only [G, ρ, indicator_of_mem hz, mul_pow, ← mul_assoc, hweight]
    · simp [G, ρ, hz]
  have hGsq : (fun z => G z ^ 2) = fun z => q⁻¹ * (ρ z * D ^ 2) := by
    funext z
    have h := congrArg (fun y : ℝ => q⁻¹ * y) (hscaled z)
    simpa only [← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul] using h
  have hMeas : Measurable (lateSliceWeight (n := n) c a t) := by
    unfold lateSliceWeight forward total nullVec jac
    fun_prop
  have hG : Measurable G := hMeas.norm.mul (measurable_const.indicator hS.measurableSet)
  have hW : Measurable W := hG.comp (measurable_const_smul _)
  refine ⟨W, ?_, ?_, ae_of_all _ fun z => ?_⟩
  · apply (memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).mpr
    change Integrable (fun z => |G (b⁻¹ • z)| ^ 2) volume
    simp_rw [sq_abs]
    have hI : Integrable (fun z => G z ^ 2) volume := by
      rw [hGsq]
      exact (hρ.mul_const _).const_mul _
    exact hI.comp_smul (inv_ne_zero hb.ne')
  · have hInt : (∫ z, W z ^ 2) = L * D ^ 2 := by
      change (∫ z, (fun y => G y ^ 2) (b⁻¹ • z)) = _
      rw [Measure.integral_comp_inv_smul volume (fun z => G z ^ 2) b, hDim,
        abs_of_nonneg hq.le, smul_eq_mul, hGsq, integral_const_mul, ← mul_assoc,
        mul_inv_cancel₀ hq.ne', one_mul, integral_mul_const]
    rw [hInt, Real.sqrt_mul hL, Real.sqrt_sq hD]
  · change G (b⁻¹ • (b • z)) = G z
    rw [inv_smul_smul₀ hb.ne']

end QG.Scalar.Scattering
