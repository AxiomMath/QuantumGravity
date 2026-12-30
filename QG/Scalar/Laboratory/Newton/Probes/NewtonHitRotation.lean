import QG.Scalar.Laboratory.Newton.Probes.NewtonHitQuotient
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitSquare

/-! The occupation conjugate on bounded count squares. Invariance for
one commutator on the next larger square suffices for arbitrary Stone
times, including both endpoints of the partial rotation. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open private stone_zero from QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants} (D : NewtonLocalGroup c) (A : Op completedHilbert)

/-- Transport on the uncompressed local group. -/
def newtonHitConjugate (t : ℝ) : Op completedHilbert :=
  unitaryOp (D.flow t) * A * unitaryOp (D.flow t).symm

private theorem hit_conjugate_zero : newtonHitConjugate D A 0 = A := by
  have h : D.flow 0 = LinearIsometryEquiv.refl ℂ completedHilbert.E :=
    LinearIsometryEquiv.ext (stone_zero D.stone)
  ext v
  simp only [newtonHitConjugate,h]
  rfl

private theorem hit_conjugate_bound (n : ℕ) (t : ℝ) :
    ‖newtonHitQ n * newtonHitConjugate D A t * newtonHitQ n‖ ≤ ‖A‖ := by
  have hQ (v : completedHilbert.E) : ‖newtonHitQ n v‖ ≤ ‖v‖ :=
    ((newtonHitQ n).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) (newtonHitQ_le n))
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => (hQ _).trans ?_
  change ‖D.flow t (A ((D.flow t).symm (newtonHitQ n v)))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  refine (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [LinearIsometryEquiv.norm_map]
  exact hQ _

theorem newtonHitBracket_sub (n : ℕ) (V : Op completedHilbert) :
    newtonHitBracket D n (A - V) = newtonHitBracket D n A - newtonHitBracket D n V := by
  simp only [newtonHitBracket, mul_sub, sub_mul]
  abel

private theorem hit_bracket_continuous (n : ℕ) :
    Continuous (fun V => newtonHitBracket D n V) := by
  unfold newtonHitBracket
  fun_prop

/-- `sp:II:dy:selected` · Approximation on selected modes. The subspaces are allowed to
vary with the square, as are the approximating lists. -/
theorem newton_hit_rotation (M : ℕ → Submodule ℂ (Op completedHilbert))
    (hM : ∀ n, IsClosed (M n : Set (Op completedHilbert)))
    (hA : ∀ n, newtonHitQ n * A * newtonHitQ n ∈ M n)
    (hK : ∀ n, ∀ V ∈ M (n+1), newtonHitBracket D n V ∈ M n) :
    ∀ n t, let P := newtonHitConjugate D A t
      newtonHitQ n * P * newtonHitQ n ∈ M n ∧ newtonHitBracket D n P ∈ M n := by
  let X (n : ℕ) (t : ℝ) := newtonHitQ n * newtonHitConjugate D A t * newtonHitQ n
  let Y (n : ℕ) (t : ℝ) := Complex.I • newtonHitBracket D n (newtonHitConjugate D A t)
  have h₀ (n : ℕ) : X n 0 ∈ M n := by
    unfold X
    rw [hit_conjugate_zero]
    exact hA n
  have hd (n : ℕ) (t : ℝ) : HasDerivAt (X n) (Y n t) t :=
    (newton_hit_stone D A n).2.2 t
  have hAll : ∀ n t, X n t ∈ M n := by
    refine newton_hit_quotient M hM X Y
      (show 0 < 2*D.C + 1 by positivity [D.nonneg]) (norm_nonneg A) h₀ hd
      (hit_conjugate_bound D A) ?_
    intro n t V hV
    refine ⟨Complex.I • newtonHitBracket D n V, (M n).smul_mem _ (hK n V hV),?_⟩
    have h : Y n t = Complex.I • newtonHitBracket D n (X (n+1) t) := by
      unfold Y X
      rw [newtonHitBracket_square]
    rw [h,← smul_sub,norm_smul,Complex.norm_I,one_mul,← newtonHitBracket_sub]
    exact newtonHitBracket_norm D n _
  intro n t P
  exact ⟨hAll n t, (newtonHitBracket_square D n P) ▸ hK n _ (hAll (n+1) t)⟩

/-- Both operators can be netted simultaneously at each bounded time
range. Only the count-compressed images need norm compactness. -/
theorem newton_hit_rotation_compact (n : ℕ) {I : Set ℝ} (hI : IsCompact I) :
    IsCompact ((fun t => let P := newtonHitConjugate D A t
      (newtonHitQ n * P * newtonHitQ n, newtonHitBracket D n P)) '' I) := by
  have hx (m : ℕ) :
      Continuous fun t => newtonHitQ m * newtonHitConjugate D A t * newtonHitQ m :=
    continuous_iff_continuousAt.mpr fun t => ((newton_hit_stone D A m).2.2 t).continuousAt
  have hy : Continuous fun t => newtonHitBracket D n (newtonHitConjugate D A t) := by
    simpa only [Function.comp_def,newtonHitBracket_square] using
      (hit_bracket_continuous D n).comp (hx (n+1))
  exact hI.image ((hx n).prodMk hy)

end QG.Scalar.Laboratory
