import QG.Scalar.Geometry.MassVariation.MassRayMixed

/-! Ordered spatial derivatives on an open time slab. -/

noncomputable section
open Set

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry

/-- Joint smoothness survives any fixed ordered list of spatial derivatives. -/
theorem forward_spatial_word_joint {I : Set ℝ} (hI : IsOpen I) {F : ℝ × Space3 → ℝ}
    (hF : ∀ n : ℕ, ContDiffOn ℝ n F (I ×ˢ univ)) (l : List Axis) (n : ℕ) :
    ContDiffOn ℝ n (fun p : ℝ × Space3 => spatialDerivative (fun x => F (p.1,x)) l p.2)
      (I ×ˢ univ) := by
  induction l generalizing n with
  | nil => exact hF n
  | cons i l ih =>
    have h := contDiffOn_partialD_of_joint hI (n := n)
      (F := fun p => spatialDerivative (fun x => F (p.1,x)) l p.2)
      (by simpa only [← Nat.cast_succ] using ih (n+1)) i
    exact h

/-- A pointwise time derivative commutes with every fixed ordered spatial word
on a jointly smooth open slab. -/
theorem forward_spatial_word_time_derivative {I : Set ℝ} (hI : IsOpen I)
    {F : ℝ × Space3 → ℝ} (hF : ∀ n : ℕ, ContDiffOn ℝ n F (I ×ˢ univ))
    {t : ℝ} (ht : t ∈ I) {D : Space3 → ℝ}
    (hD : ∀ x, HasDerivAt (fun s => F (s,x)) (D x) t) (l : List Axis) (x : Space3) :
    HasDerivAt (fun s => spatialDerivative (fun z => F (s,z)) l x)
      (spatialDerivative D l x) t := by
  induction l generalizing x with
  | nil => exact hD x
  | cons i l ih =>
    let G (p : ℝ × Space3) := spatialDerivative (fun x => F (p.1,x)) l p.2
    have hG : ContDiffOn ℝ 2 G (I ×ˢ univ) := forward_spatial_word_joint hI hF l 2
    have hd := hasDerivAt_partialD_of_joint_contDiff hI hG ht x i
    have he : (fun z => deriv (fun s => G (s,z)) t) = spatialDerivative D l :=
      funext fun z => (ih z).deriv
    rwa [he] at hd

end QG.Scalar.Geometry.Dirichlet
