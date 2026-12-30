import QG.Scalar.Laboratory.Controls.LabAngleOpening

/-! All entries of the physical opening output, including cross-flag
coherences, on the original stock. -/

noncomputable section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Witness Recognition

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι}

theorem labOpening_enter_sum (o : Opening A) (l : ScalarModel.Lab.Letter) (v : x.H.E) :
    o.supply.enter l v = ∑ f : Flag, o.split.pair (branch o l f v) (ket f) := by
  rw [o.branches, Fintype.sum_option]
  change _ = _ + ∑ k : ScalarModel.Lab.Letter, o.split.pair (branch o l (some k) v) (ket (some k))
  rw [Finset.sum_eq_single l]
  · simp only [branch]
    rfl
  · intro k _ hkl
    simp only [branch, ite_eq_right hkl, zero_apply]
    exact map_zero (pairWith o.split (ket (some k)))
  · simp

/-- The original normal channel retains every matrix entry between
the accepted and missed flags on the same mixed input stock. -/
theorem labOpening_read_flags (o : Opening A) (l k : ScalarModel.Lab.Letter)
    (B : Op x.H) (F : Op (Register Flag)) :
    ⟪ket l, o.supply.output.pull (o.split.left.pull B * o.split.right.pull F) (ket k)⟫_ℂ =
      ∑' i, ∑ f : Flag, ∑ g : Flag,
        ⟪branch o l f (o.supply.stock.vec i), B (branch o k g (o.supply.stock.vec i))⟫_ℂ *
          ⟪ket f, F (ket g)⟫_ℂ := by
  rw [o.supply.independent]
  unfold Density.read
  apply tsum_congr
  intro i
  change ⟪o.supply.stock.vec i, (o.supply.enter l).toContinuousLinearMap.adjoint
    ((o.split.left.pull B * o.split.right.pull F) (o.supply.enter k (o.supply.stock.vec i)))⟫_ℂ = _
  rw [adjoint_inner_right]
  simp only [LinearIsometry.coe_toContinuousLinearMap, labOpening_enter_sum]
  simp only [mul_apply_eq_comp, map_sum, sum_inner, inner_sum, o.split.first, o.split.second, o.split.inner]
  exact Finset.sum_comm

end QG.Scalar.Laboratory
