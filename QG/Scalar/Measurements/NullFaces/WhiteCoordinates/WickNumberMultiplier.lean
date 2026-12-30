import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WickNumberOrdering
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WickNumberGraph
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Almost-everywhere identification in the finite Lebesgue coordinate chart. -/

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology

namespace QG.Scalar.Laboratory
open ScalarModel Oscillator

variable {n : ℕ} {hbar : ℝ} {H : Hilbert}
variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

/-- The centered quadratic in the variance-one position coordinates
`x / sqrt (hbar / 2)` of the finite Schrödinger chart. -/
def wickNumberSymbol (hbar : ℝ) (K : WickKernel n) (x : Coord n) : ℂ :=
  ∑ ij, K ij * ((scale hbar : ℂ)⁻¹ ^ 2 * (x ij.1 : ℂ) * (x ij.2 : ℂ) -
    if ij.1 = ij.2 then 1 else 0)

include hh in
private theorem wick_realize (K : WickKernel n) (hK : ∀ i j, K (i, j) = K (j, i))
    (p : CorePoly n) (x : Coord n) :
    realize hbar (wickQuadratic hbar K p) x = wickNumberSymbol hbar K x * realize hbar p x := by
  rw [wickQuadratic_polynomial hh K hK, wickNumberSymbol, Finset.sum_mul]
  simp only [realize_apply, polyAt, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij _
  by_cases h : ij.1 = ij.2 <;>
    simp only [h, ite_true, ite_false, MvPolynomial.smul_eq_C_mul, map_mul, map_sub,
      MvPolynomial.eval_C, MvPolynomial.eval_X, map_zero] <;> ring

private theorem wick_multiplier_core (K : WickKernel n) (hK : ∀ i j, K (i, j) = K (j, i))
    (p : CorePoly n) :
    ∀ᵐ x ∂(volume : Measure (Coord n)), U (core hh U (wickQuadratic hbar K p)) x =
      wickNumberSymbol hbar K x * U (core hh U p) x := by
  filter_upwards [core_rep hh U (wickQuadratic hbar K p), core_rep hh U p] with x hy hx
  rw [hy, hx, wick_realize hh K hK]

/-- The graph extension acts by the original centered polynomial on every
vector in the maximal one-plus-number domain, as a Lebesgue-a.e. identity. -/
theorem wickNumber_multiplier (K : WickKernel n) (hK : ∀ i j, K (i, j) = K (j, i))
    (u : (numberOp hh U 1).domain) :
    ∀ᵐ x ∂(volume : Measure (Coord n)), U (wickNumberOp hh U K u) x =
      wickNumberSymbol hbar K x * U (u : H.E) x := by
  let v : H.E := u
  let w : H.E := numberOp hh U 1 u
  let y : H.E := wickNumberOp hh U K u
  have hw : Graph (numberOp hh U 1) v w := ⟨u.property, rfl⟩
  obtain ⟨s, hs, ht⟩ := mem_closure_iff_seq_limit.mp ((numberOp_core hh U 1 v w).mp hw)
  choose p hp using hs
  have ht' : Tendsto (fun i => (core hh U (p i), core hh U (weight hh U (powerWeight 1) (p i))))
      atTop (𝓝 (v, w)) :=
    ht.congr fun i => (hp i).symm
  have hx : Tendsto (fun i => U (core hh U (p i))) atTop (𝓝 (U v)) :=
    (U.continuous.tendsto _).comp ht'.fst_nhds
  have hy' : Tendsto (fun i => U (core hh U (wickQuadratic hbar K (p i)))) atTop (𝓝 (U y)) := by
    have h := ((wickNumberBounded hh U K).continuous.tendsto w).comp ht'.snd_nhds
    exact ((U.continuous.tendsto _).comp h).congr fun i =>
      congrArg U (wickNumberBounded_core hh U K (p i))
  obtain ⟨a, ha, hxa⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
  obtain ⟨b, hb, hyb⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hy'.comp ha.tendsto_atTop)).exists_seq_tendsto_ae
  have he : ∀ᵐ x ∂(volume : Measure (Coord n)), ∀ i,
      U (core hh U (wickQuadratic hbar K (p (a (b i))))) x =
        wickNumberSymbol hbar K x * U (core hh U (p (a (b i)))) x :=
    ae_all_iff.mpr fun i => wick_multiplier_core hh U K hK (p (a (b i)))
  filter_upwards [hxa, hyb, he] with x h₁ h₂ h₃
  exact tendsto_nhds_unique h₂
    (((h₁.comp hb.tendsto_atTop).const_mul (wickNumberSymbol hbar K x)).congr
      fun i => (h₃ i).symm)

end QG.Scalar.Laboratory
