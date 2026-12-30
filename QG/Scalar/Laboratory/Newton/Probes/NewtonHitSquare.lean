import QG.Scalar.Laboratory.Newton.Probes.NewtonHitStone
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitLadder

/-! Count squares for the local products. Truncation is on total
number, including spectators. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

theorem newtonHitQ_project (n : ℕ) : IsStarProjection (newtonHitQ n) := by
  let A := ShellObservable.number.spectral completedSectors
  have h := A.inter (Iic (n:ℝ)) (Iic (n:ℝ)) measurableSet_Iic measurableSet_Iic
  rw [inter_self] at h
  exact ⟨h.symm,A.symm _ measurableSet_Iic⟩

theorem newtonHitQ_adj (n : ℕ) : (newtonHitQ n).adjoint = newtonHitQ n :=
  (newtonHitQ_project n).isSelfAdjoint.adjoint_eq

theorem newtonHitQ_le (n : ℕ) : ‖newtonHitQ n‖ ≤ 1 := (newtonHitQ_project n).norm_le

theorem newtonHitQ_mul {n m : ℕ} (h : n ≤ m) :
    newtonHitQ n * newtonHitQ m = newtonHitQ n ∧ newtonHitQ m * newtonHitQ n = newtonHitQ n := by
  let A := ShellObservable.number.spectral completedSectors
  have hnm := Iic_subset_Iic.mpr (show (n:ℝ) ≤ m by exact_mod_cast h)
  have he := A.inter (Iic (n:ℝ)) (Iic (m:ℝ)) measurableSet_Iic measurableSet_Iic
  have he' := A.inter (Iic (m:ℝ)) (Iic (n:ℝ)) measurableSet_Iic measurableSet_Iic
  rw [inter_eq_self_of_subset_left hnm] at he
  rw [inter_eq_self_of_subset_right hnm] at he'
  exact ⟨he.symm,he'.symm⟩

theorem newtonHitQ_count (c : Constants) (n : ℕ) (v : completedHilbert.E) :
    finiteCount (base c) n (newtonHitQ n v) :=
  DFunLike.congr_fun (newtonHitQ_mul (le_refl n)).1 v

/-- The generator commutator on the square through n. The two
unbounded actions only have to be evaluated on that input cut. -/
def newtonHitBracket {c : Constants} (D : NewtonLocalGroup c) (n : ℕ)
    (A : Op completedHilbert) : Op completedHilbert :=
  let Q := newtonHitQ n
  let R := D.row n * Q
  R.adjoint * A * Q - Q * A * R

theorem newtonHitBracket_square {c : Constants} (D : NewtonLocalGroup c) (n : ℕ)
    (A : Op completedHilbert) :
    newtonHitBracket D n (newtonHitQ (n+1) * A * newtonHitQ (n+1)) =
      newtonHitBracket D n A := by
  let Q := newtonHitQ n
  let P := newtonHitQ (n+1)
  let R := D.row n * Q
  have hR : P * R = R := (newton_hit_stone D A n).2.1
  have hAdj : R.adjoint * P = R.adjoint := by
    have h := congrArg ContinuousLinearMap.adjoint hR
    rw [show (P * R).adjoint = R.adjoint * P.adjoint from
      ContinuousLinearMap.adjoint_comp P R, show P.adjoint = P from newtonHitQ_adj _] at h
    exact h
  have ⟨hQP,hPQ⟩ : Q * P = Q ∧ P * Q = Q := newtonHitQ_mul (Nat.le_succ n)
  change R.adjoint * (P * A * P) * Q - Q * (P * A * P) * R = R.adjoint * A * Q - Q * A * R
  rw [← mul_assoc R.adjoint, ← mul_assoc R.adjoint, hAdj, mul_assoc _ P Q, hPQ,
      ← mul_assoc Q, ← mul_assoc Q, hQP, mul_assoc _ P R, hR]

theorem newtonHitBracket_norm {c : Constants} (D : NewtonLocalGroup c) (n : ℕ)
    (A : Op completedHilbert) :
    ‖newtonHitBracket D n A‖ ≤ (2*D.C+1) * ((n:ℝ)+1) * ‖A‖ := by
  let Q := newtonHitQ n
  let R := D.row n * Q
  let b := D.C * ((n:ℝ)+1)
  have hQ : ‖Q‖ ≤ 1 := newtonHitQ_le n
  have hb : 0 ≤ b := mul_nonneg D.nonneg (by positivity)
  have hR : ‖R‖ ≤ b := (newton_hit_stone D A n).1
  have hA : ‖R.adjoint‖ ≤ b := by
    rw [← ContinuousLinearMap.star_eq_adjoint, norm_star]
    exact hR
  refine (norm_sub_le _ _).trans ?_
  calc
    ‖R.adjoint * A * Q‖ + ‖Q * A * R‖ ≤
        ‖R.adjoint * A‖ * ‖Q‖ + ‖Q * A‖ * ‖R‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ b * ‖A‖ * 1 + 1 * ‖A‖ * b :=
      add_le_add (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right hA (norm_nonneg _))) hQ (norm_nonneg _) (by positivity))
        (mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))) hR (norm_nonneg _) (by positivity))
    _ ≤ _ := by
      dsimp only [b]
      linarith only [show 0 ≤ ((n:ℝ)+1)*‖A‖ by positivity]

end QG.Scalar.Laboratory
