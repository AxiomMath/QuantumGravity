import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Complex polynomial density on compact sets with real separating coordinates. -/

noncomputable section

open Set MeasureTheory MvPolynomial

namespace QG.Scalar.Scattering.AnnularFrame

variable {Y σ : Type*} [TopologicalSpace Y]

private def complexCoordinate (z : σ → C(Y, ℝ)) (i : σ) : C(Y, ℂ) :=
  ⟨fun y => (z i y : ℂ), Complex.continuous_ofReal.comp (z i).continuous⟩

/-- Evaluate complex polynomials on the given real coordinates. -/
def compactPolynomialEvaluation (z : σ → C(Y, ℝ)) : MvPolynomial σ ℂ →ₐ[ℂ] C(Y, ℂ) :=
  aeval (complexCoordinate z)

theorem compactPolynomialEvaluation_apply (z : σ → C(Y, ℝ)) (p : MvPolynomial σ ℂ) (y : Y) :
    compactPolynomialEvaluation z p y = eval (fun i => (z i y : ℂ)) p := by
  have h : (ContinuousMap.evalAlgHom ℂ ℂ y).comp (compactPolynomialEvaluation z) =
      aeval (fun i => (z i y : ℂ)) := by
    apply algHom_ext
    intro i
    simp [compactPolynomialEvaluation, complexCoordinate]
  have hp := DFunLike.congr_fun h p
  change compactPolynomialEvaluation z p y = aeval (fun i => (z i y : ℂ)) p at hp
  simpa only [aeval_eq_eval] using hp

private theorem conjugate_polynomialEvaluation (z : σ → C(Y, ℝ)) (p : MvPolynomial σ ℂ) :
    compactPolynomialEvaluation z (map (starRingEnd ℂ) p) = star (compactPolynomialEvaluation z p) := by
  ext y
  simp only [ContinuousMap.star_apply, compactPolynomialEvaluation_apply]
  have hcoord : (starRingEnd ℂ) ∘ (fun i => (z i y : ℂ)) = (fun i => (z i y : ℂ)) :=
    funext fun i => Complex.conj_ofReal (z i y)
  change _ = (starRingEnd ℂ) (eval (fun i => (z i y : ℂ)) p)
  simpa only [hcoord] using (map_eval (starRingEnd ℂ) (fun i => (z i y : ℂ)) p).symm

/-- Real coordinates separating points give uniformly dense polynomial functions. -/
theorem compactPolynomialEvaluation_dense [CompactSpace Y] [T2Space Y]
    (z : σ → C(Y, ℝ)) (hz : ∀ x y : Y, x ≠ y → ∃ i, z i x ≠ z i y) :
    DenseRange (compactPolynomialEvaluation z) := by
  let A : StarSubalgebra ℂ C(Y, ℂ) :=
    { (compactPolynomialEvaluation z).range with
      star_mem' := fun {f} hf => by
        obtain ⟨p, rfl⟩ := hf
        exact ⟨map (starRingEnd ℂ) p, conjugate_polynomialEvaluation z p⟩ }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i, hi⟩ := hz x y hxy
    refine ⟨_, ⟨compactPolynomialEvaluation z (X i), ⟨X i, rfl⟩, rfl⟩, ?_⟩
    simpa only [compactPolynomialEvaluation_apply, eval_X, ne_eq, Complex.ofReal_inj] using hi
  have h := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  exact dense_iff_closure_eq.mpr (congrArg (fun B : StarSubalgebra ℂ C(Y, ℂ) => (B : Set C(Y, ℂ))) h)

/-- The same polynomial functions are dense in the finite-measure compact
complex L² space. -/
theorem compactPolynomialLp_dense [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    (z : σ → C(Y, ℝ)) (hz : ∀ x y : Y, x ≠ y → ∃ i, z i x ≠ z i y) :
    DenseRange (fun p => ContinuousMap.toLp 2 μ ℂ (compactPolynomialEvaluation z p)) := by
  have h := ContinuousMap.toLp_denseRange (p := 2) ℂ μ ℂ (by norm_num)
  exact h.comp (compactPolynomialEvaluation_dense z hz) (ContinuousLinearMap.continuous _)

end QG.Scalar.Scattering.AnnularFrame
