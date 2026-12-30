import QG.Scalar.Laboratory.Resets.JoinedHermite
import QG.Scalar.Laboratory.Resets.PhaseVacuumNumberBound

/-! The first number graph on the original joined coordinate factors. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Approximation
open private coordinateId from QG.Scalar.Laboratory.Resets.ResetNumber
open private cBasis from QG.Scalar.Laboratory.Resets.JoinedHermite

private theorem joinOccupation_level {n m : ℕ} (a : Occupation n) (b : Occupation m) :
    level (joinOccupation a b) = level a + level b := by
  simp only [level, Fin.sum_univ_add, joinOccupation_left, joinOccupation_right]

/-- On the original joined split, the maximal first `1+N` graph adds the
field number and memory number, with exactly one copy of the identity. -/
theorem joinedNumberGraph_pair {n m : ℕ}
    (C : Split (oscillatorSpace n) (oscillatorSpace m) (oscillatorSpace (n+m)))
    (hC : ∀ a b, C.pair (cBasis n a) (cBasis m b) = cBasis (n+m) (joinOccupation a b))
    {f g : (oscillatorSpace n).E} {u v : (oscillatorSpace m).E}
    (hf : Graph (numberOp one_pos (coordinateId n) 1) f g)
    (hu : Graph (numberOp one_pos (coordinateId m) 1) u v) :
    Graph (numberOp one_pos (coordinateId (n+m)) 1) (C.pair f u)
      (C.pair g u + C.pair f (v-u)) := by
  apply (numberOp_graph one_pos (coordinateId (n+m)) _ _ _).mpr
  intro j
  obtain ⟨⟨a,b⟩,rfl⟩ := (joinOccupationEquiv n m).surjective j
  change (cBasis (n+m)).repr _ (joinOccupation a b) =
    (powerWeight 1 (joinOccupation a b) : ℂ) * (cBasis (n+m)).repr _ (joinOccupation a b)
  have hf' : (cBasis n).repr g a = (powerWeight 1 a : ℂ) * (cBasis n).repr f a :=
    (numberOp_graph one_pos (coordinateId n) _ _ _).mp hf a
  have hu' : (cBasis m).repr v b = (powerWeight 1 b : ℂ) * (cBasis m).repr u b :=
    (numberOp_graph one_pos (coordinateId m) _ _ _).mp hu b
  simp only [HilbertBasis.repr_apply_apply] at hf' hu' ⊢
  rw [← hC a b]
  simp only [inner_add_right, inner_sub_right, C.inner, hf', hu', powerWeight, pow_one,
    joinOccupation_level, Nat.cast_add, Complex.ofReal_add, Complex.ofReal_one]
  ring

/-- The first field phase with the same unmodified memory has a uniform
number bound on the actual pair. The memory's installed number graph
enters through the fixed vector `v-u` and the packet norm. -/
theorem joinedCubicVacuum_numberBound {n m : ℕ}
    (C : Split (oscillatorSpace n) (oscillatorSpace m) (oscillatorSpace (n+m)))
    (hC : ∀ a b, C.pair (cBasis n a) (cBasis m b) = cBasis (n+m) (joinOccupation a b))
    (B : CoordinateCubic n) (hB : CubicSymmetric B) (t : ℝ)
    {u v : (oscillatorSpace m).E} (hu : Graph (numberOp one_pos (coordinateId m) 1) u v) :
    ∃ w : (oscillatorSpace (n+m)).E,
      Graph (numberOp one_pos (coordinateId (n+m)) 1) (C.pair (coordinateCubicPhase B t) u) w ∧
      ‖w‖ ≤ (1 + 36 * |t| * Real.sqrt (cubicCoefficientSq B) +
        972 * t ^ 2 * cubicCoefficientSq B) * ‖u‖ +
        ‖coordinateCubicPhase B t‖ * ‖v-u‖ := by
  obtain ⟨g,hg,hb⟩ := coordinateCubicPhase_numberGraph_bound B hB t
  refine ⟨_, joinedNumberGraph_pair C hC hg hu, ?_⟩
  exact (norm_add_le _ _).trans (by
    erw [Witness.pairNorm C g u, Witness.pairNorm C (coordinateCubicPhase B t) (v-u)]
    exact add_le_add (mul_le_mul_of_nonneg_right hb (norm_nonneg u)) le_rfl)

end QG.Scalar.Laboratory
