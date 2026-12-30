import QG.Approximation.Regulators.HighPart
import QG.Oscillator.BandSymbol

/-! The ideal from the partial jets forces positive order in each pair, including both
final modes. All maps act on symbols. -/

noncomputable section
open Filter Set MvPolynomial
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator

variable {g s G S u v n l J : ℕ} {hbar : ℝ} {A : PhasePoly n}

def PairIdeal (hbar : ℝ) (J : ℕ) (A : PhasePoly n) :=
  ∀ i : Fin n, modeRadius hbar i ^ (J+1) ∣ A

namespace PairIdeal

theorem above (h : PairIdeal hbar J A) (hn : 0 < n) : Above J A := by
  classical
  intro d hd
  ext1 m
  rw [coeff_homogeneousComponent,AddMonoidAlgebra.coeff_zero]
  split
  · rename_i hm
    let i : Fin n := ⟨0,hn⟩
    have hu : m (.inl i) + m (.inr i) ≤ m.degree := by
      rw [Finsupp.degree_eq_sum]
      let t : Finset (Variable n) := {.inl i,.inr i}
      have ht := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ t)
        (f := fun j => m j) (fun _ _ _ => Nat.zero_le _)
      simpa [t] using ht
    rw [hm] at hu
    rw [pair_coeff_eq (P := A) (Q := 0) (hbar := hbar) (i := i) (J := J)
      (by rw [sub_zero]; exact h i) m (hu.trans hd),AddMonoidAlgebra.coeff_zero]
  rfl

theorem kill (h : PairIdeal hbar J A) (L : PhasePoly n →ₐ[ℂ] PhasePoly l)
    (i : Fin n) (hq : L (X (.inl i)) = 0) (hp : L (X (.inr i)) = 0) :
    L A = 0 := by
  have hr : L (modeRadius hbar i) = 0 := by simp [modeRadius,hq,hp]
  simpa [map_pow,hr] using map_dvd L (h i)

theorem pure {A : PhasePoly (g+s)} (h : PairIdeal hbar J A)
    (hg : 0 < g) (hs : 0 < s) (q : Bool) : diagonalMap (keep g s q) A = 0 := by
  cases q with
  | false =>
    let j : Fin s := ⟨0,hs⟩
    apply h.kill _ (Fin.natAdd g j)
    · change diagonalMap _ (X (Slot.gradient (g := g) j).coord) = 0
      rw [diagonal_X,keep_coord]
      simp [scalarField,Slot.field]
    change diagonalMap _ (X (Slot.velocity (g := g) j).coord) = 0
    rw [diagonal_X,keep_coord]
    simp [scalarField,Slot.field]
  | true =>
    let j : Fin g := ⟨0,hg⟩
    apply h.kill _ (Fin.castAdd s j)
    · change diagonalMap _ (X (Slot.ricci (s := s) j).coord) = 0
      rw [diagonal_X,keep_coord]
      simp [scalarField,Slot.field]
    change diagonalMap _ (X (Slot.curvature (s := s) j).coord) = 0
    rw [diagonal_X,keep_coord]
    simp [scalarField,Slot.field]

theorem earlier {A : PhasePoly (g+s)} (h : PairIdeal hbar J A)
    (hg : g ≤ G) (hs : s ≤ S) (he : u < g ∨ v < s) :
    resize G S u v (resize g s G S A) = 0 := by
  let L := (resize G S u v).comp (resize g s G S)
  have hz (i : Slot g s) (hi : (i.up hg hs).change u v = none) :
      L (X i.coord) = 0 := by
    rw [show L (X i.coord) = resize G S u v (resize g s G S (X i.coord)) from rfl,
      resize_up hg hs,resize_missing hi]
  rcases he with he|he
  · let j : Fin g := ⟨u,he⟩
    exact h.kill L (Fin.castAdd s j)
      (hz (.ricci j) (by simp [Slot.up,Slot.change,j]))
      (hz (.curvature j) (by simp [Slot.up,Slot.change,j]))
  let j : Fin s := ⟨v,he⟩
  exact h.kill L (Fin.natAdd g j)
    (hz (.gradient j) (by simp [Slot.up,Slot.change,j]))
    (hz (.velocity j) (by simp [Slot.up,Slot.change,j]))

end PairIdeal
end QG.Approximation
