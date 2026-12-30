import QG.Scalar.Integration.SlowRows.RegisteredSlowContactStable
import QG.Scalar.Integration.SlowRows.RegisteredSlowAnnularEvents

/-! Sharp annular contact operators agree with the prefix on low total counts. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering
open private slow_particleCut_count from QG.Scalar.Integration.SlowRows.RegisteredSlowContactPrefix

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The sharp annular block and its adjoint are the corresponding
compressions of the normalized prefix operator on every input through `r`. -/
theorem slow_contact_prefix_cuts (c : Constants) (lo hi : ℝ) (k M : ℕ)
    (T Y X : Op completedHilbert) {N : ℕ} (C : WickVertexCubeFamily N) (a d : WickVertexCubeLabel N)
    {r L : ℕ} (hL : r+3 ≤ L)
    (hRead : ∀ u v : completedHilbert.E, ⟪u, X v⟫_ℂ =
      slowContactForm completedSectors c.hbar T C a d
        (particleCut completedSectors L u) (particleCut completedSectors L v)) :
    let P (j : ℕ) := (slowAnnularCount c lo hi k).P {(j : ℝ)}
    let F := particleCut completedSectors r
    (∀ u v : completedHilbert.E, ⟪u, Y v⟫_ℂ =
      slowContactForm completedSectors c.hbar T C a d (P (M+3) u) (P M v)) →
    Y * F = P (M+3) * X * P M * F ∧
      Y.adjoint * F = P M * X.adjoint * P (M+3) * F := by
  intro P F hY
  have hStar (j : ℕ) : (P j).adjoint = P j :=
    ((slowAnnularCount c lo hi k).symm _ (measurableSet_singleton _)).star_eq
  have hLow (j : ℕ) (v : completedHilbert.E) : P j (F v) ∈ orderedLow completedSectors r := by
    have hComm : Commute (P j) F := slow_annular_number c lo hi k (measurableSet_singleton _) r
    have hv : P j (F v) = F (P j v) := DFunLike.congr_fun hComm.eq v
    rw [hv]
    intro n hn
    exact (slow_particleCut_count completedSectors r n (P j v)).1.trans
      (ite_eq_right (not_le_of_gt hn))
  have hPair (u v : completedHilbert.E)
      (h : P (M+3) u ∈ orderedLow completedSectors r ∨ P M v ∈ orderedLow completedSectors r) :
      ⟪u, Y v⟫_ℂ = ⟪P (M+3) u, X (P M v)⟫_ℂ := by
    rw [hY]
    exact (slow_contact_prefix_stable completedSectors c.hbar T X C a d hRead hL _ _ h).symm
  constructor
  · ext v : 1
    apply ext_inner_left ℂ
    intro u
    change ⟪u, Y (F v)⟫_ℂ = ⟪u, P (M+3) (X (P M (F v)))⟫_ℂ
    rw [← (P (M+3)).adjoint_inner_left, hStar]
    exact hPair u (F v) (Or.inr (hLow M v))
  · ext v : 1
    apply ext_inner_left ℂ
    intro u
    change ⟪u, Y.adjoint (F v)⟫_ℂ = ⟪u, P M (X.adjoint (P (M+3) (F v)))⟫_ℂ
    rw [Y.adjoint_inner_right, ← (P M).adjoint_inner_left, hStar, X.adjoint_inner_right]
    calc
      _ = star ⟪F v, Y u⟫_ℂ := (inner_conj_symm (Y u) (F v)).symm
      _ = star ⟪P (M+3) (F v), X (P M u)⟫_ℂ :=
        congrArg star (hPair (F v) u (Or.inl (hLow (M+3) v)))
      _ = _ := inner_conj_symm _ _

end QG.Scalar.Integration.RegisteredSplitting
