import QG.Approximation.GramKernels.ShapedMixture
import QG.Approximation.GramKernels.RecipeTransfer
import QG.Approximation.GramKernels.ReflectedRecipe

/-! Actual equal-time Gram tests on the full occupations. The labels and coefficients precede the rectangular threshold. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator


variable {c : Constants} {P : WeightedAxes} {B : Counts} {H : Hilbert} {h : ℝ}
    {j k r n : ℕ} {L : LabelLists} {ε : ℝ} {d : Levels k}

variable {C : Continuum c.hbar} {S : Boson.Sectors C.H} {l : ℕ → ℕ} {v : Fin k → C.H.E}

theorem shaped_grams
    (P : WeightedAxes) (a : PricedLists (c := c) C.D L l) (hm : Mirrors L)
    (ha : Boson.SmoothActions C.D C.D.energy) (hg : ExpGrowth C.D)
    (hp : Boson.LetterSymmetries S C.D.S) (j : ℕ) (d : Levels k)
    (hv : ∀ i, v i ∈ admissible C.D S (d.sign i)) (he : 0 < ε) :
    ∃ (R : Recipe k) (N : ℕ), ∀ B : Counts, N ≤ min B.g B.s → ∀ θ : Box j j,
      GramClose ε (table (readAt c P (B.box θ)) (R.family d c P B θ) L j)
        (table (current C.D) v L j) := by
  obtain ⟨R,hR⟩ := coherent_recipe (C := C) P a hm ha hg hp j d hv (half_pos he)
  obtain ⟨N,hN⟩ := R.site_uniform P c.hbar d (a.pool j) (half_pos he)
  refine ⟨R,N,fun B hb θ i t => ?_⟩
  obtain ⟨⟨u,hu⟩,i⟩ := i
  obtain ⟨⟨w,hw⟩,t⟩ := t
  have hr := R.evaluation c.quantum (P.basis (B.box θ)) (coordinates _) d i t u w
  refine (dist_triangle _ _ _).trans ((add_le_add ?_ (hR i t u w hu hw)).trans_eq (add_halves ε))
  exact hr.symm ▸ hN B hb θ i t u w hu hw

end QG.Approximation
