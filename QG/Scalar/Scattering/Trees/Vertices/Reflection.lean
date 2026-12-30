import QG.Scalar.Scattering.Trees.Vertices.TreeScale

/-! Reversal of all momenta is dilation by minus one. -/

noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel

theorem squareMass_neg {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ι → Four) (A : Finset ι) : squareMass (-k) A = squareMass k A := by
  simp [squareMass, Finset.sum_neg_distrib, minkowski]

theorem tree_neg {ι : Type} [Fintype ι] [DecidableEq ι] (c : Constants)
    (k : ι → Four) (u : ι → Mode) : tree c (-k) u = tree c k u := by
  simpa using tree_dilate_nonzero c (-1) (by norm_num) k u

end QG.Scalar.Scattering
