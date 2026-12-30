import QG.Scalar.Scattering.LowerClock.LowerClockActiveAdjoint

/-! Skew symmetry of each actual canonical angular band. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical ActiveBands LogMass

variable {c : Constants} {x : Realized c}

private theorem lowerClock_original_symmetric (A : CollisionData) (c : Constants)
    (w : ℝ → ℝ) : SymmetricBlocks (originalLaw A c w) := by
  intro r s p q i j h
  rcases r with _ | _ | _ | _ | r <;> rcases s with _ | _ | _ | _ | s
  all_goals
    first
    | (simp [originalLaw]; done)
    | simp only [originalLaw, map_mul, Complex.conj_ofReal, pairDistance,
        pairCos_swap p q i j h, pairKernel_adjoint A c true p q i j h]

private theorem lowerClock_other_symmetric (A : CollisionData) (c : Constants)
    (w : ℝ → ℝ) : SymmetricBlocks (otherLaw A c w) := by
  intro r s p q i j h
  rcases r with _ | _ | _ | _ | r <;> rcases s with _ | _ | _ | _ | s <;> simp [otherLaw]

theorem lowerClock_block_symmetric (d : Data) (A : CollisionData) (c : Constants)
    (j : ℕ) : SymmetricBlocks (block d A c j) := by
  cases j with
  | zero =>
    intro r s p q i j h
    simp only [ActiveBands.block, ordinary, Nat.add_comm s r,
      ordinaryBlock_adjoint A c p q i j h, apply_ite (starRingEnd ℂ), map_zero]
  | succ j =>
    simp only [ActiveBands.block]
    split
    · exact lowerClock_original_symmetric A c _
    · exact lowerClock_other_symmetric A c _

theorem lowerClock_band_skew (p : Packets x) (A : CollisionData) (ϑ : Cutoff) (d : Data)
    (j N : ℕ) (u v : x.H.E) :
    LowerClock.band p A ϑ d j N v u = -conj (LowerClock.band p A ϑ d j N u v) := by
  unfold LowerClock.band
  rw [Finset.sum_comm]
  simp only [map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  rw [min_comm b a]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' := Finset.mem_range.mp hn
  have hr : 2 ≤ a-n := by omega
  have hs : 2 ≤ b-n := by omega
  apply lowerClock_activeLift_swapped p hr hs
  exact ((p.coarea _ _ hr hs).1).mono fun z hz i j' =>
    lowerClock_block_symmetric d A c j _ _ _ _ i j' hz.2.2

end QG.Scalar.Scattering
