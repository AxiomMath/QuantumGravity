import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealFourierScalar
import QG.Boson.PlaneSquare.Geometry

/-! The signed cubic Fourier formula for finite families of Schwartz tests. -/

noncomputable section

open MeasureTheory
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem pulseFourier_expand (v : ι → E)
    (D : ContinuousMultilinearMap ℂ (fun _ : Fin 3 => E) ℂ) (a : Fin 3 → ι → ℂ) :
    D (fun j => ∑ i, a j i • v i) =
      ∑ r : Fin 3 → ι, (a 0 (r 0) * a 1 (r 1) * a 2 (r 2)) * D (v ∘ r) := by
  simp only [D.map_sum, D.map_smul_univ, smul_eq_mul, Fin.prod_univ_three]
  exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)

/-- Summing the scalar Fourier identity over the three multilinear slots
gives the cubic identity with the same angular normalization. -/
theorem pulseFourier_multilinear (v : ι → E) (F : ι → Test)
    (D : ContinuousMultilinearMap ℂ (fun _ : Fin 3 => E) ℂ) :
    let X (x : Space3) := ∑ i, (F i x : ℂ) • v i
    let Y (k : Space3) := ∑ i, transform (F i) k • v i
    Integrable (fun x => D (fun _ => X x)) ∧
      Integrable (fun z => D (fun j => Y (planeTriple z j))) ∧
      (∫ x, D (fun _ => X x)) =
        (((2 * Real.pi)^(-3/2 : ℝ) : ℝ) : ℂ) * ∫ z, D (fun j => Y (planeTriple z j)) := by
  intro X Y
  let A : ℂ := (((2 * Real.pi)^(-3/2 : ℝ) : ℝ) : ℂ)
  let P (r : Fin 3 → ι) (x : Space3) := (F (r 0) x : ℂ) * (F (r 1) x : ℂ) * (F (r 2) x : ℂ)
  let Q (r : Fin 3 → ι) (z : Space3 × Space3) :=
    transform (F (r 0)) z.1 * transform (F (r 1)) z.2 * transform (F (r 2)) (-z.1-z.2)
  let C (r : Fin 3 → ι) := D (v ∘ r)
  have hP (r : Fin 3 → ι) : Integrable (P r) := by
    refine ((pulseFourier_triple (F (r 0)) (F (r 1)) (F (r 2))).1.ofReal (𝕜 := ℂ)).congr
      (Filter.Eventually.of_forall fun x => ?_)
    change ((F (r 0) x * F (r 1) x * F (r 2) x : ℝ) : ℂ) = P r x
    simp only [P, Complex.ofReal_mul]
  have hQ (r : Fin 3 → ι) : Integrable (Q r) :=
    (pulseFourier_triple (F (r 0)) (F (r 1)) (F (r 2))).2.1
  have hPQ (r : Fin 3 → ι) : (∫ x, P r x) = A * ∫ z, Q r z := by
    simpa only [P, Q, A, ← Complex.ofReal_mul, integral_complex_ofReal] using
      (pulseFourier_triple (F (r 0)) (F (r 1)) (F (r 2))).2.2
  have hx : (fun x => D (fun _ => X x)) = fun x => ∑ r, P r x * C r := by
    funext x
    exact pulseFourier_expand v D (fun _ i => F i x)
  have hy : (fun z => D (fun j => Y (planeTriple z j))) = fun z => ∑ r, Q r z * C r := by
    funext z
    exact pulseFourier_expand v D (fun j i => transform (F i) (planeTriple z j))
  rw [hx, hy]
  refine ⟨integrable_finsetSum _ fun r _ => (hP r).mul_const (C r),
    integrable_finsetSum _ fun r _ => (hQ r).mul_const (C r), ?_⟩
  rw [integral_finsetSum _ (fun r _ => (hP r).mul_const (C r)),
    integral_finsetSum _ (fun r _ => (hQ r).mul_const (C r)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_mul_const, integral_mul_const, hPQ, mul_assoc]

end QG.Scalar.Dynamics.Radiation
