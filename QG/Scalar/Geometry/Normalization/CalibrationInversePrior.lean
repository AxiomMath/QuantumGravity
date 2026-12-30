import QG.Scalar.Geometry.ForwardRates.ForwardInstalledDerivative
import QG.Scalar.Geometry.Normalization.RealBlocks
import QG.Canonical.BlackHoles.Collapse

/-! The two compact receiver inputs share the original prior and inverse tangent prices. -/

noncomputable section
open Set

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.ScalarModel.BH

/-- Supply the regularity, order-six and all higher inverse-mode prices used by the
two-reference receiver. At each order and stage the constant is common to both compact date
sets and both real quadratures. -/
theorem paired_calibration_inverse_prior {J : ℝ} (B : Canonical.BH.Pair J) :
    (∀ (i : Bool) (a : ℝ) (n : ℕ), ∀ j : Fin (prior.count n),
      SmoothEnergy (toEnergy units (((B.ref i).evolution.tangent a prior.date).inverse (prior.e j))) ∧
      SmoothEnergy (toEnergy units (((B.ref i).evolution.tangent a prior.date).inverse
        (Complex.I • prior.e j)))) ∧
    ∀ (K : Bool → Set ℝ), (∀ i, IsCompact (K i)) → ∀ (n m : ℕ),
      ∃ C ≥ (0 : ℝ), ∀ i a, a ∈ K i → ∀ j : Fin (prior.count n),
        xNorm m (toEnergy units (((B.ref i).evolution.tangent a prior.date).inverse (prior.e j))) ≤ C ∧
        xNorm m (toEnergy units (((B.ref i).evolution.tangent a prior.date).inverse
          (Complex.I • prior.e j))) ≤ C := by
  refine ⟨?_,?_⟩
  · intro i a n j
    exact ((Dirichlet.compact_inverse_prior (B.ref i).evolution prior n
      (isCompact_singleton (x := a))).1 a (mem_singleton a) j).2.2
  · intro K hK n m
    choose C hC D hD hBound using fun i =>
      (Dirichlet.compact_inverse_prior (B.ref i).evolution prior n (hK i)).2 m
    let L := max (C false) (C true)
    have hL (i : Bool) : C i ≤ L := by cases i <;> simp [L]
    refine ⟨L,(hC false).trans (hL false),fun i a ha j => ?_⟩
    obtain ⟨hReal,hImaginary⟩ := (hBound i a ha j).1
    exact ⟨hReal.trans (hL i),hImaginary.trans (hL i)⟩

end QG.Scalar.Geometry
