import QG.Scalar.Scattering.Collision.Mixed.MixedRestColumnDressing
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Operator-norm differentiation of the measured angular action. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology

namespace QG.Scalar.Scattering.BoundedFibreKernel

open private integrable_column from QG.Scalar.Scattering.Collision.Mixed.MixedRestColumnDressing

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (μ : Measure X) [IsFiniteMeasure μ]

private local instance columnOperatorRealNormedSpace :
    NormedSpace ℝ (Lp H 2 μ →L[ℂ] Lp H 2 μ) :=
  NormedSpace.restrictScalars ℝ ℂ _

private local instance columnOperatorRealContinuousSMul :
    ContinuousSMul ℝ (Lp H 2 μ →L[ℂ] Lp H 2 μ) :=
  ⟨show Continuous (fun p : ℝ × (Lp H 2 μ →L[ℂ] Lp H 2 μ) => (p.1 : ℂ) • p.2) from
    (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd⟩

/-- The pointwise angular secant keeps the exact entries and their orientation. -/
private def columnSecant (K : ℝ → BoundedFibreKernel X) (x y : ℝ) :
    BoundedFibreKernel X where
  value v u := slope (fun z => (K z).value v u) x y
  measurable := by
    simp only [slope_def_module]
    change Measurable (fun z : X × X => (y-x)⁻¹ •
      ((K y).value z.1 z.2 - (K x).value z.1 z.2))
    exact ((K y).measurable.sub (K x).measurable).const_smul ((y-x)⁻¹)
  bound := ‖(y-x)⁻¹‖ * ((K y).bound + (K x).bound)
  bound_nonneg := mul_nonneg (norm_nonneg _) (add_nonneg (K y).bound_nonneg (K x).bound_nonneg)
  entry_le v u := by
    rw [slope_def_module, norm_smul]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add ((K y).entry_le v u) ((K x).entry_le v u))) (norm_nonneg _)

private theorem columnOperator_columnSecant (K : ℝ → BoundedFibreKernel X) (x y : ℝ) :
    (columnSecant K x y).columnOperator (H := H) μ =
      slope (fun z => (K z).columnOperator μ) x y := by
  apply ContinuousLinearMap.ext
  intro f
  rw [slope_def_module]
  let a : ℂ := ((y-x)⁻¹ : ℝ)
  change ((columnSecant K x y).columnOperator μ) f =
    a • ((K y).columnOperator μ f - (K x).columnOperator μ f)
  apply Lp.ext
  let g := (K y).columnOperator μ f
  let h := (K x).columnOperator μ f
  filter_upwards [(columnSecant K x y).columnOperator_ae_eq μ f, (K y).columnOperator_ae_eq μ f,
    (K x).columnOperator_ae_eq μ f, Lp.coeFn_smul a (g-h), Lp.coeFn_sub g h] with u h₀ hy hx hs hsub
  change ((columnSecant K x y).columnOperator μ f) u = (a • (g-h)) u
  rw [h₀, hs, Pi.smul_apply, hsub, Pi.sub_apply, show g u = _ from hy, show h u = _ from hx]
  unfold actColumn
  have hf := (Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  rw [← integral_sub (integrable_column μ (K y) hf u) (integrable_column μ (K x) hf u),
    ← integral_smul]
  apply integral_congr_ae
  exact Eventually.of_forall fun v => by
    change slope (fun z => (K z).value v u) x y • f v = _
    rw [slope_def_module]
    change (a * ((K y).value v u - (K x).value v u)) • f v =
      a • ((K y).value v u • f v - (K x).value v u • f v)
    rw [← sub_smul, mul_smul]

/-- Uniformly bounded local secants and pointwise entry derivatives on
the original product measure give an operator-norm derivative on the
Hilbert-valued angular column. -/
theorem hasDerivAt_columnOperator_of_entry (K : ℝ → BoundedFibreKernel X) (x : ℝ)
    (J : BoundedFibreKernel X) {C : ℝ}
    (hBound : ∀ᶠ y in 𝓝[≠] x, ∀ u v,
      ‖slope (fun z => (K z).value v u) x y‖ ≤ C)
    (hEntry : ∀ᵐ z : X × X ∂μ.prod μ,
      HasDerivAt (fun y => (K y).value z.2 z.1) (J.value z.2 z.1) x) :
    HasDerivAt (fun y => (K y).columnOperator (H := H) μ) (J.columnOperator μ) x := by
  apply (hasDerivAt_iff_tendsto_slope
    (f := fun y => (K y).columnOperator (H := H) μ)
    (f' := J.columnOperator μ) (x := x)).mpr
  refine (tendsto_columnOperator μ (columnSecant K x) J hBound
    (hEntry.mono fun _ h => h.tendsto_slope)).congr' ?_
  exact Eventually.of_forall (columnOperator_columnSecant (H := H) μ K x)

end QG.Scalar.Scattering.BoundedFibreKernel
