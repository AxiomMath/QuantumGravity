import QG.Scalar.Fields.Peierls.WaitAngularMomentumProjection
import QG.Canonical.StrongFields

/-! Infrared and ordered bounds for the actual longitudinal potential. -/

noncomputable section

open Filter MeasureTheory
open scoped ContDiff ENNReal

namespace QG.Scalar.Fields

open ScalarModel
open private unitFrequency unitFrequency_memLp_top normalizedMomentumDivergence
  normalizedLongitudinalVector from QG.Scalar.Fields.Peierls.WaitAngularMomentumProjection
open private inverseReal_weighted_contDiff momentumDecay_memLp from QG.Canonical.StrongFields

/-- The inverse frequency on the angular potential requires the same inverse-frequency
weight on the entries of the input momentum. -/
theorem angularMomentumPotential_weight_memLp {p : Amp} {w : Space3 → ℝ}
    (hp : ∀ i j : Axis, MemLp (fun k => (w k * ‖k‖⁻¹) • p k (tt i j)) 2 volume)
    (j : Axis) : MemLp (fun k => w k • angularMomentumPotential p j k) 2 volume := by
  let a (k : Space3) := w k * ‖k‖⁻¹
  have hMul {f : Space3 → ℂ} (hf : MemLp (fun k => a k • f k) 2 volume) (i : Axis) :
      MemLp (fun k => a k • (unitFrequency k i * f k)) 2 volume :=
    ((unitFrequency_memLp_top i).fun_mul hf).ae_eq
      (.of_forall fun k => mul_smul_comm (a k) (unitFrequency k i) (f k))
  have hDiv (j : Axis) : MemLp (fun k => a k • normalizedMomentumDivergence p k j) 2 volume := by
    simpa only [normalizedMomentumDivergence, Finset.smul_sum] using
      (memLp_finsetSum Finset.univ fun i _ => hMul (hp i j) i)
  have hDot : MemLp (fun k => a k • (∑ l, unitFrequency k l * normalizedMomentumDivergence p k l))
      2 volume := by
    simpa only [Finset.smul_sum] using
      (memLp_finsetSum Finset.univ fun l _ => hMul (hDiv l) l)
  refine (((hDiv j).sub ((hMul hDot j).const_mul (1 / 4 : ℂ))).const_mul (-Complex.I)).ae_eq ?_
  exact Eventually.of_forall fun k => by
    simp only [Pi.sub_apply, angularMomentumPotential, normalizedLongitudinalVector, a,
      Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv, div_eq_mul_inv]
    ring

/-- Smooth spatial inversion of the longitudinal potential on the same angular
frequency convention. The infrared input is an unweighted inverse-frequency L²
bound, and all the positive moments are ordinary squared Lebesgue norms. -/
theorem angularMomentumPotential_inverseReal_smooth {p : Amp}
    (hLow : ∀ i j : Axis, MemLp (fun k => ‖k‖⁻¹ • p k (tt i j)) 2 volume)
    (hHigh : ∀ n : ℕ, ∀ i j : Axis, MemLp (fun k => bracket k ^ n • p k (tt i j)) 2 volume)
    (j : Axis) : ContDiff ℝ ∞ (inverseReal (angularMomentumPotential p j)) := by
  have hWeighted (n : ℕ) (i j : Axis) :
      MemLp (fun k => (bracket k ^ n * ‖k‖⁻¹) • p k (tt i j)) 2 volume := by
    have h := ((hLow i j).norm.const_mul (2 ^ n : ℝ)).add (hHigh n i j).norm
    apply h.mono'
    · have hMeas : Measurable (fun k : Space3 => bracket k ^ n * ‖k‖⁻¹) := by
        unfold bracket
        fun_prop
      apply hMeas.aestronglyMeasurable.smul
      simpa only [pow_zero, one_smul] using (hHigh 0 i j).aestronglyMeasurable
    · refine Eventually.of_forall fun k => ?_
      have hb : 0 ≤ bracket k := Real.sqrt_nonneg _
      have hr : 0 ≤ ‖k‖⁻¹ := by positivity
      simp only [Pi.add_apply, norm_smul, Real.norm_of_nonneg hr,
        Real.norm_of_nonneg (pow_nonneg hb _), Real.norm_of_nonneg (mul_nonneg (pow_nonneg hb _) hr)]
      by_cases hk : ‖k‖ ≤ 1
      · have hb₂ : bracket k ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by nlinarith [norm_nonneg k]⟩
        calc
          _ ≤ (2 ^ n : ℝ) * (‖k‖⁻¹ * ‖p k (tt i j)‖) := by
            rw [mul_assoc]
            gcongr
          _ ≤ _ := le_add_of_nonneg_right (by positivity)
      · have hi : ‖k‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge hk))
        calc
          _ ≤ bracket k ^ n * ‖p k (tt i j)‖ := by
            calc
              _ ≤ (bracket k ^ n * 1) * ‖p k (tt i j)‖ := by gcongr
              _ = _ := by rw [mul_one]
          _ ≤ _ := le_add_of_nonneg_left (by positivity)
  have hPotential (n : ℕ) : MemLp (fun k => bracket k ^ n • angularMomentumPotential p j k) 2 volume :=
    angularMomentumPotential_weight_memLp (hWeighted n) j
  simpa only [one_mul] using
    (inverseReal_weighted_contDiff (w := fun _ => 1) (N := ⊤) hPotential measurable_const
      (by simpa only [norm_one, one_mul] using momentumDecay_memLp))

end QG.Scalar.Fields
