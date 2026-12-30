import QG.Boson.Removal.Bounded

/-! Bounded forms of the finite-degree terms in the localized wait
polynomials, on the original Fock sectors with all spectators. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal
open private kernelMeasure integrand term sectorMass raw_measurable form_bound sesquilinearForm
  from QG.Boson.Removal.Bounded

/-- All-occupation removal constant for a fixed number of active legs. -/
def movingRemovalConstant (d : ℕ) : ℝ := Real.sqrt (((d : ℝ)+1)^d)

variable {H : Hilbert} (S : Sectors H) {d e : ℕ}
    {M : Removal.Kernel d e} {D : Modes d × Modes e → ℂ} {ω : Space3 → ℝ}

private theorem moving_normal_term_bound (hω : ∀ k, 0 ≤ ω k)
    (hm : Measurable ω) (hD : MemLp D 2 ((dm d).prod (dm e)))
    (hM : ∀ n, AEStronglyMeasurable (M n) (kernelMeasure d e n))
    (hb : ∀ n, ∀ᵐ p ∂kernelMeasure d e n,
      ‖M n p‖ ≤ ‖D p.1‖ * weight ω p.1.1 p.2 * weight ω p.1.2 p.2)
    (v w : H.E) (n : ℕ) :
    Integrable (integrand S M v w n) (kernelMeasure d e n) ∧
      ‖term S M v w n‖ ≤ (movingRemovalConstant d * movingRemovalConstant e * Real.sqrt (∫ p, ‖D p‖ ^ 2 ∂(dm d).prod (dm e))) *
        (Real.sqrt (sectorMass S v (d + n)) * Real.sqrt (sectorMass S w (e + n))) := by
  have hg := weighted_removal_memLp hω hm (S.valid (d + n) v)
  have hh := weighted_removal_memLp hω hm (S.valid (e + n) w)
  have hgv := weighted_removal_integral_sq hω hm (S.valid (d + n) v)
  have hhw := weighted_removal_integral_sq hω hm (S.valid (e + n) w)
  have hleft := (raw_measurable (S.valid (d + n) v)).comp_quasiMeasurePreserving
    (triple_fst_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n))
  have hright := (raw_measurable (S.valid (e + n) w)).comp_quasiMeasurePreserving
    (triple_snd_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n))
  have hz : AEStronglyMeasurable (integrand S M v w n) (kernelMeasure d e n) :=
    ((hM n).mul (Complex.continuous_conj.comp_aestronglyMeasurable hleft)).mul hright
  obtain ⟨hi, hle⟩ := triple_bound hg hh hD hz (by
    filter_upwards [hb n] with p hp
    have hwa : 0 ≤ weight ω p.1.1 p.2 := Real.sqrt_nonneg _
    have hwb : 0 ≤ weight ω p.1.2 p.2 := Real.sqrt_nonneg _
    simp only [integrand, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hwa, abs_of_nonneg hwb]
    calc
      _ ≤ (‖D p.1‖ * weight ω p.1.1 p.2 * weight ω p.1.2 p.2) *
          ‖raw (S.wave (d + n) v) p.1.1 p.2‖ * ‖raw (S.wave (e + n) w) p.1.2 p.2‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring)
  refine ⟨hi, hle.trans ?_⟩
  calc
    _ ≤ Real.sqrt (∫ p, ‖D p‖ ^ 2 ∂(dm d).prod (dm e)) *
        (movingRemovalConstant d * Real.sqrt (sectorMass S v (d + n))) *
        (movingRemovalConstant e * Real.sqrt (sectorMass S w (e + n))) := by
      gcongr
      · dsimp [movingRemovalConstant]; positivity
      · exact (Real.sqrt_le_sqrt hgv).trans_eq (Real.sqrt_mul (by positivity : 0 ≤ ((d : ℝ)+1)^d) _)
      · exact (Real.sqrt_le_sqrt hhw).trans_eq (Real.sqrt_mul (by positivity : 0 ≤ ((e : ℝ)+1)^e) _)
    _ = _ := by ring

/-- An active square-integrable majorant gives a bounded operator even when the kernel
depends on all spectator modes. -/
theorem moving_normal_bounded_form (hω : ∀ k, 0 ≤ ω k)
    (hm : Measurable ω) (hD : MemLp D 2 ((dm d).prod (dm e)))
    (hM : ∀ n, AEStronglyMeasurable (M n) (((dm d).prod (dm e)).prod (dm n)))
    (hb : ∀ n, ∀ᵐ p ∂((dm d).prod (dm e)).prod (dm n),
      ‖M n p‖ ≤ ‖D p.1‖ * weight ω p.1.1 p.2 * weight ω p.1.2 p.2) :
    ∃ T : Op H, ‖T‖ ≤ movingRemovalConstant d * movingRemovalConstant e * Real.sqrt (∫ p, ‖D p‖ ^ 2 ∂(dm d).prod (dm e)) ∧
      ∀ v w, ⟪v,T w⟫_ℂ = Removal.form S M v w := by
  let C := movingRemovalConstant d * movingRemovalConstant e * Real.sqrt (∫ p, ‖D p‖ ^ 2 ∂(dm d).prod (dm e))
  have hC : 0 ≤ C := by dsimp [C,movingRemovalConstant]; positivity
  have hn := moving_normal_term_bound S hω hm hD hM hb
  have hf := form_bound (M := M) S C hC (fun v w n => (hn v w n).2)
  let B := sesquilinearForm S (fun v w n => (hn v w n).1) (fun v w => (hf v w).1.of_norm)
  let A := InnerProductSpace.continuousLinearMapOfBilin
    (B.mkContinuous₂ C (fun v w => (hf v w).2))
  let T := ContinuousLinearMap.adjoint A
  have hT (v w : H.E) : ⟪v,T w⟫_ℂ = Removal.form S M v w := by
    change ⟪v, ContinuousLinearMap.adjoint A w⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact InnerProductSpace.continuousLinearMapOfBilin_apply _ v w
  refine ⟨T, T.opNorm_le_bound hC ?_, hT⟩
  intro w
  by_cases hv : T w = 0
  · rw [hv, norm_zero]
    exact mul_nonneg hC (norm_nonneg _)
  · have hbnd := (hf (T w) w).2
    rw [← hT, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), pow_two, mul_right_comm] at hbnd
    exact le_of_mul_le_mul_right hbnd (norm_pos_iff.mpr hv)

end QG.Scalar.Fields
