import QG.Scalar.BlackHoles.Microscopic.Residence.StrictPathCross
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockTests

/-! A whole clock loss on strict outgoing columns before mixer selection.
The common mixer cancels interference in the mean, even when the clock
comparison sections belonging to distinct paths overlap. -/

noncomputable section

open MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate Matrix

namespace QG.Scalar.Evaporation.ClockPathMean

open QG.Scalar.Microscopic StrictMixerPath

variable {Level : Type*} [Preorder Level] [Fintype Level]
  {Edge : Level → Level → Type*} {dim : Level → ℕ} {start finish : Level}
  (A : ∀ s t, Edge s t → Matrix (Fin (dim t)) (Fin (dim s)) ℂ)
  {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [Fintype Level] [Fintype ι] in
/-- On one strict history, the fixed clock error is multiplied by every
component of the exact terminal body column. -/
def column (p : ι → StrictMixerPath Edge start finish) (v : Fin (dim start) → ℂ)
    (e : ι → E) (i : ι) (U : MixerTuple dim) : PiLp 2 (fun _ : Fin (dim finish) => E) :=
  WithLp.toLp 2 fun j => (amplitude A (p i) U *ᵥ v) j • e i

omit [Fintype Level] [Fintype ι] in
theorem column_continuous (p : ι → StrictMixerPath Edge start finish) (v : Fin (dim start) → ℂ)
    (e : ι → E) (i : ι) : Continuous (column A p v e i) := by
  unfold column
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro j
  have h (k : Fin (dim start)) : Continuous (fun U => amplitude A (p i) U j k) :=
    (continuous_apply k).comp ((continuous_apply j).comp (continuous_amplitude A (p i)))
  have hv : Continuous (fun U : MixerTuple dim => ∑ k, amplitude A (p i) U j k * v k) :=
    continuous_finsetSum _ fun k _ => (h k).mul continuous_const
  exact hv.smul (continuous_const (y := e i))

omit [Fintype Level] [Fintype ι] in
theorem column_inner (p : ι → StrictMixerPath Edge start finish) (v : Fin (dim start) → ℂ)
    (e : ι → E) (i j : ι) (U : MixerTuple dim) :
    ⟪column A p v e j U, column A p v e i U⟫_ℂ =
      ⟪e j, e i⟫_ℂ * Matrix.trace (amplitude A (p i) U * Matrix.vecMulVec v (star v) *
        (amplitude A (p j) U)ᴴ) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, Matrix.trace_vecMulVec]
  simp only [PiLp.inner_apply, column, inner_smul_right, inner_smul_left,
    Finset.mul_sum, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => by rw [starRingEnd_apply, Pi.star_apply]; ring

/-- Integrate the complete coherent norm after summing the outgoing paths
at one terminal level. The weights come from the original Haar law and
the incident vector is fixed before the draw. -/
theorem integral_coherent_loss (p : ι → StrictMixerPath Edge start finish) (hp : Function.Injective p)
    (horth : ∀ s t (a b : Edge s t), a ≠ b → Matrix.trace ((A s t b)ᴴ * A s t a) = 0)
    (v : Fin (dim start) → ℂ) (e : ι → E) :
    (∫ U, ‖∑ i, column A p v e i U‖ ^ 2 ∂mixerTupleHaar dim) =
      (∑ i, ⟪e i, e i⟫_ℂ * (numericalWeight A (p i) * Matrix.trace (Matrix.vecMulVec v (star v)))).re := by
  let ν := mixerTupleHaar dim
  let w (i : ι) := column A p v e i
  have hi (i j : ι) : Integrable (fun U => ⟪w j U, w i U⟫_ℂ) ν :=
    ((column_continuous A p v e j).inner (column_continuous A p v e i)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hsum (U : MixerTuple dim) : ⟪∑ i, w i U, ∑ i, w i U⟫_ℂ =
      ∑ i, ∑ j, ⟪w j U, w i U⟫_ℂ := by rw [inner_sum]; simp only [sum_inner]
  have hInt : Integrable (fun U => ⟪∑ i, w i U, ∑ i, w i U⟫_ℂ) ν := by
    simp_rw [hsum]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j
  change (∫ U, ‖∑ i, w i U‖ ^ 2 ∂ν) = _
  simp_rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  rw [integral_re hInt]
  change Complex.re _ = Complex.re _
  apply congrArg Complex.re
  simp_rw [hsum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp_rw [w, column_inner, integral_const_mul]
  rw [Finset.sum_eq_single i]
  · rw [integral_trace]
  · intro j _ hji
    rw [integral_cross_eq_zero A horth _ _ (fun h => hji (hp h.symm)), mul_zero]
  · simp

/-- For a normalized incident vector, the diagonal is the squared
clock error weighted by the numerical strict-path law. -/
theorem integral_coherent_loss_unit (p : ι → StrictMixerPath Edge start finish)
    (hp : Function.Injective p)
    (horth : ∀ s t (a b : Edge s t), a ≠ b → Matrix.trace ((A s t b)ᴴ * A s t a) = 0)
    (v : Fin (dim start) → ℂ) (hv : Matrix.trace (Matrix.vecMulVec v (star v)) = 1)
    (e : ι → E) :
    (∫ U, ‖∑ i, column A p v e i U‖ ^ 2 ∂mixerTupleHaar dim) =
      ∑ i, (numericalWeight A (p i)).re * ‖e i‖ ^ 2 := by
  rw [integral_coherent_loss A p hp horth v e, hv]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_one, inner_self_eq_norm_sq_to_K]
  change ((((‖e i‖ : ℝ) : ℂ) ^ 2) * numericalWeight A (p i)).re = _
  rw [← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]

open scoped ENNReal

/-- Convert a complete-path comparison to a whole-clock menu budget.
The omitted column is paid in squared mean under the same draw. -/
theorem clock_loss_le (p : ι → StrictMixerPath Edge start finish)
    (hp : Function.Injective p)
    (horth : ∀ s t (a b : Edge s t), a ≠ b → Matrix.trace ((A s t b)ᴴ * A s t a) = 0)
    (v : Fin (dim start) → ℂ) (hv : Matrix.trace (Matrix.vecMulVec v (star v)) = 1)
    (e : ι → E) {μ : Measure QG.ScalarModel.Mat3} {fibre : ClockTest → QG.ScalarModel.Hilbert}
    (D : ClockTests (MixerTuple dim) μ fibre) (j : ClockTest)
    (r : MixerTuple dim → ℝ) {B : ℝ}
    (hr : Integrable (fun U => r U ^ 2) (mixerTupleHaar dim))
    (hB : (∫ U, r U ^ 2 ∂mixerTupleHaar dim) ≤ B)
    (hwhole : ∀ᵐ U ∂mixerTupleHaar dim,
      ‖D.actual j U - D.ideal j U‖ ≤ ‖∑ i, column A p v e i U‖ + r U) :
    (∫⁻ U, ENNReal.ofReal (D.loss j U) ∂mixerTupleHaar dim) ≤
      ENNReal.ofReal (2 * (∑ i, (numericalWeight A (p i)).re * ‖e i‖ ^ 2) + 2 * B) := by
  let ν := mixerTupleHaar dim
  let f (U : MixerTuple dim) := ‖∑ i, column A p v e i U‖ ^ 2
  have hint : Integrable f ν := ((continuous_finsetSum _ fun i _ =>
    column_continuous A p v e i).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hb : Integrable (fun U => 2 * f U + 2 * r U ^ 2) ν :=
    (hint.const_mul _).add (hr.const_mul _)
  calc
    _ ≤ ∫⁻ U, ENNReal.ofReal (2 * f U + 2 * r U ^ 2) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hwhole] with U hU
      apply ENNReal.ofReal_le_ofReal
      refine (pow_le_pow_left₀ (norm_nonneg _) hU 2).trans ?_
      dsimp only [f]
      nlinarith [sq_nonneg (‖∑ i, column A p v e i U‖ - r U)]
    _ = ENNReal.ofReal (∫ U, (2 * f U + 2 * r U ^ 2) ∂ν) := by
      symm
      exact ofReal_integral_eq_lintegral_ofReal hb (Filter.Eventually.of_forall fun _ => by
        dsimp [f]; positivity)
    _ ≤ _ := by
      rw [integral_add (hint.const_mul _) (hr.const_mul _), integral_const_mul, integral_const_mul,
        integral_coherent_loss_unit A p hp horth v hv e]
      exact ENNReal.ofReal_le_ofReal
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hB (by norm_num : 0 ≤ (2 : ℝ))))

end QG.Scalar.Evaporation.ClockPathMean
