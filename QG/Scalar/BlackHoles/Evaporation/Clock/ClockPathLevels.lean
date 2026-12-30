import QG.Scalar.BlackHoles.Evaporation.Clock.ClockPathMean
import QG.Scalar.BlackHoles.Evaporation.Observations.Menu

/-! Orthogonal terminal charge blocks and recovery tests on the original
product Haar mixer. -/

noncomputable section

open MeasureTheory
open scoped Classical ENNReal Matrix

namespace QG.Scalar.Evaporation.ClockPathMean

open QG.Scalar.Microscopic StrictMixerPath

variable {Level : Type*} [Preorder Level] [Fintype Level]
  {Edge : Level → Level → Type*} {dim : Level → ℕ} {start : Level}
  (A : ∀ s t, Edge s t → Matrix (Fin (dim t)) (Fin (dim s)) ℂ)
  {ι : Level → Type*} [∀ t, Fintype (ι t)]
  {E : Level → Type*} [∀ t, NormedAddCommGroup (E t)] [∀ t, InnerProductSpace ℂ (E t)]

omit [Fintype Level] in
/-- Preserve every terminal charge sector and add coherently within that sector. -/
def levelColumn (p : ∀ t, ι t → StrictMixerPath Edge start t) (v : Fin (dim start) → ℂ)
    (e : ∀ t, ι t → E t) (U : MixerTuple dim) :
    PiLp 2 (fun t : Level => PiLp 2 (fun _ : Fin (dim t) => E t)) :=
  WithLp.toLp 2 fun t => ∑ i, column A (p t) v (e t) i U

omit [Fintype Level] in
theorem levelColumn_continuous (p : ∀ t, ι t → StrictMixerPath Edge start t)
    (v : Fin (dim start) → ℂ) (e : ∀ t, ι t → E t) :
    Continuous (levelColumn A p v e) := by
  unfold levelColumn
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun t => continuous_finsetSum _ fun i _ =>
    column_continuous A (p t) v (e t) i

/-- The complete orthogonal charge sum has exactly the total numerical
path-weighted squared error. No union bound over charge sectors is needed. -/
theorem integral_levelColumn_sq (p : ∀ t, ι t → StrictMixerPath Edge start t)
    (hp : ∀ t, Function.Injective (p t))
    (horth : ∀ s t (a b : Edge s t), a ≠ b → Matrix.trace ((A s t b)ᴴ * A s t a) = 0)
    (v : Fin (dim start) → ℂ) (hv : Matrix.trace (Matrix.vecMulVec v (star v)) = 1)
    (e : ∀ t, ι t → E t) :
    (∫ U, ‖levelColumn A p v e U‖ ^ 2 ∂mixerTupleHaar dim) =
      ∑ t, ∑ i, (numericalWeight A (p t i)).re * ‖e t i‖ ^ 2 := by
  have hnorm (U : MixerTuple dim) : ‖levelColumn A p v e U‖ ^ 2 =
      ∑ t, ‖∑ i, column A (p t) v (e t) i U‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    rfl
  simp_rw [hnorm]
  rw [integral_finsetSum _]
  · exact Finset.sum_congr rfl fun t _ => integral_coherent_loss_unit A (p t) (hp t) horth v hv (e t)
  · intro t _
    exact ((continuous_finsetSum _ fun i _ =>
      column_continuous A (p t) v (e t) i).norm.pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)

/-- Pay a clock test from the complete charge sum and a separate mean
budget for omitted histories on the same draw. The whole-column bound
can include all forward, inverse and failure components. -/
theorem clockLoss_of_levels (p : ∀ t, ι t → StrictMixerPath Edge start t)
    (hp : ∀ t, Function.Injective (p t))
    (horth : ∀ s t (a b : Edge s t), a ≠ b → Matrix.trace ((A s t b)ᴴ * A s t a) = 0)
    (v : Fin (dim start) → ℂ) (hv : Matrix.trace (Matrix.vecMulVec v (star v)) = 1)
    (e : ∀ t, ι t → E t)
    {μ : Measure QG.ScalarModel.Mat3} {fibre : ClockTest → QG.ScalarModel.Hilbert}
    (D : ClockTests (MixerTuple dim) μ fibre) (j : ClockTest)
    (r : MixerTuple dim → ℝ) {B : ℝ}
    (hr : Integrable (fun U => r U ^ 2) (mixerTupleHaar dim))
    (hB : (∫ U, r U ^ 2 ∂mixerTupleHaar dim) ≤ B)
    (hwhole : ∀ᵐ U ∂mixerTupleHaar dim,
      ‖D.actual j U - D.ideal j U‖ ≤ ‖levelColumn A p v e U‖ + r U) :
    (∫⁻ U, ENNReal.ofReal (D.loss j U) ∂mixerTupleHaar dim) ≤
      ENNReal.ofReal (2 * (∑ t, ∑ i, (numericalWeight A (p t i)).re * ‖e t i‖ ^ 2) + 2 * B) := by
  let ν := mixerTupleHaar dim
  let f (U : MixerTuple dim) := ‖levelColumn A p v e U‖ ^ 2
  have hint : Integrable f ν :=
    ((levelColumn_continuous A p v e).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hb : Integrable (fun U => 2 * f U + 2 * r U ^ 2) ν :=
    (hint.const_mul _).add (hr.const_mul _)
  calc
    _ ≤ ∫⁻ U, ENNReal.ofReal (2 * f U + 2 * r U ^ 2) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hwhole] with U hU
      apply ENNReal.ofReal_le_ofReal
      refine (pow_le_pow_left₀ (norm_nonneg _) hU 2).trans ?_
      dsimp only [f]
      nlinarith [sq_nonneg (‖levelColumn A p v e U‖ - r U)]
    _ = ENNReal.ofReal (∫ U, (2 * f U + 2 * r U ^ 2) ∂ν) := by
      symm
      exact ofReal_integral_eq_lintegral_ofReal hb (Filter.Eventually.of_forall fun _ => by
        dsimp [f]; positivity)
    _ ≤ _ := by
      rw [integral_add (hint.const_mul _) (hr.const_mul _), integral_const_mul, integral_const_mul]
      change ENNReal.ofReal (2 * (∫ U, ‖levelColumn A p v e U‖ ^ 2 ∂ν) +
        2 * (∫ U, r U ^ 2 ∂ν)) ≤ _
      rw [integral_levelColumn_sq A p hp horth v hv e]
      exact ENNReal.ofReal_le_ofReal
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hB (by norm_num : 0 ≤ (2 : ℝ))))

/-- The real power budget in the common selection theorem is sufficient
for its original extended-real moment inequality. -/
theorem ofReal_le_selectionAllowance {r δ cost : ℝ} (hr : 0 < r) (C k : ℕ)
    (h : cost * r ^ (C + k + 2) ≤ δ ^ 2) :
    ENNReal.ofReal cost ≤ ENNReal.ofReal (δ ^ 2) * selectionAllowance (ENNReal.ofReal r) C k := by
  have hpow : 0 < r ^ (C + k + 2) := pow_pos hr _
  have hle := ENNReal.ofReal_le_ofReal ((le_div_iff₀ hpow).mpr h)
  rw [ENNReal.ofReal_div_of_pos hpow, ENNReal.ofReal_pow hr.le, div_eq_mul_inv] at hle
  exact hle

end QG.Scalar.Evaporation.ClockPathMean
