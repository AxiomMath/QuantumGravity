import QG.ScalarModel.Oscillators
import QG.Recognition.Dimension
import QG.Recognition.Reconstruction

/-! Derive the separability and dimension hypotheses from the given arrays. -/

noncomputable section
open TopologicalSpace MeasureTheory
open scoped InnerProductSpace
namespace QG.Recognition
open ScalarModel

theorem labelSeparable (m : Modes) : SeparableSpace Label := by
  have : SeparableSpace TT := by
    rw [← isSeparable_univ_iff, ← m.fullG.closure_eq]
    exact (Set.countable_range m.tensor).isSeparable.span.closure
  have : SeparableSpace Test := by
    rw [← isSeparable_univ_iff, ← m.fullS.closure_eq]
    exact (Set.countable_range m.scalar).isSeparable.span.closure
  infer_instance

theorem flatSymm (x y : Slice) : flat x y = flat y x := by
  unfold flat
  simp only [mul_comm]

theorem flatScale (x y : Slice) (r : ℝ) : flat x (r • y) = r * flat x y := by
  unfold flat
  rw [← integral_const_mul]
  congr 1
  ext t
  simp [mul_add, Finset.mul_sum, mul_left_comm]

theorem flatZero (x : Slice) : flat x 0 = 0 := by
  simpa using flatScale x x 0

theorem sigmaSkew (z w : Label) : sigma w z = -sigma z w := by
  rw [sigma, sigma, flatSymm w.1, flatSymm w.2, neg_sub]

theorem sigmaScale (t : ℝ) (z w : Label) : sigma (t • z) w = t * sigma z w := by
  change flat (t • z.1) w.2 - flat (t • z.2) w.1 = _
  rw [flatSymm, flatSymm (t • z.2), flatScale, flatScale, flatSymm, flatSymm w.1,
    ← mul_sub, sigma]

variable {g s : ℕ} {hbar : ℝ} {H : Hilbert}

theorem framePair (B : Resolution g s) (j : Fin (g + s)) :
    sigma (B.frame j, 0) (0, B.frame j) = 1 := by
  simp [sigma, B.ortho, flatZero]

theorem projectedFramePair (B : Resolution g s) (j : Fin (g + s)) (a : ℝ) :
    B.skew (B.frame j, 0) (0, a • B.frame j) = a ∧
    B.skew (0, a • B.frame j) (B.frame j, 0) = -a := by
  simp [Resolution.skew, Resolution.project, PiLp.inner_apply, flatZero, flatScale, B.ortho]
  rfl

theorem oscillatorInfinite (D : Oscillator H hbar g s) (hg : 0 < g) :
    ¬FiniteDimensional ℂ H.E := by
  apply infiniteOfWeyl D.dyn.S
  rw [D.skew]
  let j : Fin (g + s) := ⟨0, by omega⟩
  exact fun a => ⟨_, _, projectedFramePair D.B j a⟩

variable {A : Arrays hbar} {k : Gram Label}

theorem arraySeparable (A : Arrays hbar) : SeparableSpace Label := by
  obtain ⟨i, _, _⟩ := A.grid.covers 1 1 one_pos one_pos
  exact labelSeparable (A.osc i).B.modes

theorem physicalPair (A : Arrays hbar) : ∃ z w, sigma z w ≠ 0 := by
  obtain ⟨i, hg, hs⟩ := A.grid.covers 1 1 one_pos one_pos
  let j : Fin (A.grid.g i + A.grid.s i) := ⟨0, by omega⟩
  exact ⟨_, _, (framePair (A.osc i).B j).trans_ne one_ne_zero⟩

theorem limitInfinite (h : K1 A.net k) : ¬FiniteDimensional ℂ (boundedLimit h).Space :=
  infiniteOfPair (reconstruct h) sigmaSkew sigmaScale (physicalPair A)

end QG.Recognition
