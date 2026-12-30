import QG.ScalarModel.Oscillators

/-! Elimination checks for the physical label and projection interface. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open TopologicalSpace

theorem separableLabels (m : Modes) : SeparableSpace Label := by
  have ht : SeparableSpace TT := by
    apply isSeparable_univ_iff.mp
    rw [← m.fullG.closure_eq]
    exact (Set.countable_range m.tensor).isSeparable.span.closure
  have hs : SeparableSpace Test := by
    apply isSeparable_univ_iff.mp
    rw [← m.fullS.closure_eq]
    exact (Set.countable_range m.scalar).isSeparable.span.closure
  infer_instance

theorem framePair {g s : ℕ} (B : Resolution g s) (i : Fin (g+s)) :
    sigma (B.frame i, 0) (0, B.frame i) = 1 := by
  change flat (B.frame i) (B.frame i) - flat 0 0 = 1
  rw [B.ortho]
  simp [flat]

theorem physicalPair {hbar : ℝ} (A : Arrays hbar) :
    ∃ z w, sigma z w = 1 := by
  obtain ⟨a, _, _⟩ := A.grid.covers 1 1 Nat.one_pos Nat.one_pos
  exact ⟨_, _, framePair (A.osc a).B ⟨0, Nat.add_pos_left (A.grid.g_pos a) _⟩⟩

theorem flatSymm (v w : Slice) : flat v w = flat w v := by
  simp only [flat, mul_comm]

theorem flatScale (t : ℝ) (v w : Slice) : flat (t • v) w = t * flat v w := by
  simp only [flat, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, Pi.smul_apply,
    smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← mul_add, integral_const_mul]

theorem flatIntegrable (v w : Slice) :
    Integrable (fun x => v.2 x * w.2 x + ∑ i, ∑ j, v.1.val i j x * w.1.val i j x) := by
  have h (f g : Test) : Integrable (fun x => f x * g x) :=
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) f g).integrable
  exact (h v.2 w.2).add (integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => h (v.1.val i j) (w.1.val i j))

theorem flatAdd (u v w : Slice) : flat (u+v) w = flat u w + flat v w := by
  unfold flat
  rw [← integral_add (flatIntegrable u w) (flatIntegrable v w)]
  congr 1
  ext
  simp [add_mul, Finset.sum_add_distrib]
  exact add_add_add_comm _ _ _ _

theorem sigmaScale (t : ℝ) (v w : Label) : sigma (t • v) w = t * sigma v w := by
  simp [sigma, flatScale, mul_sub]

theorem sigmaAdd (u v w : Label) : sigma (u+v) w = sigma u w + sigma v w := by
  simp [sigma, flatAdd]
  ring

theorem sigmaSwap (v w : Label) : sigma v w = -sigma w v := by
  unfold sigma
  rw [flatSymm v.1, flatSymm v.2, neg_sub]

end QG.ScalarModel
