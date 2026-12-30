import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedExtract

/-! Coordinate tests for the extracted adjoint and its covariance under the physical mate. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Binding.OccupiedAxisTest

open MovingCellInternal (Allowed basis split split_pair_apply)
open MovingReleaseFibre (extension_onPair)
open OccupiedExtract (MeasureAxis Read embed)

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    (I : QG.Canonical.BH.Inputs B) (j : ℕ) {N : ℕ} (read : Read I j N)

local notation "residual" =>
  (QG.Canonical.ReleasedColumn.Placement.residual (I.released.placement (r j)))

/-- The adjoint at one allowed axis is tested using the corresponding physical pair. -/
theorem adjoint_axis_test (i : Allowed N) (t : x.H.E) (v : Lp x.H.E 2 (MeasureAxis I j)) :
    ⟪t, (embed I j read).adjoint v i⟫_ℂ =
      ∫ e, ⟪(residual).pair (read (basis N i) e) t, v e⟫_ℂ ∂MeasureAxis I j := by
  let a := (split x.H N).pair t (basis N i)
  have ha : a = lp.single (E := fun _ : Allowed N => x.H.E) 2 i t := by
    apply lp.ext
    funext k
    change (split x.H N).pair t (basis N i) k = lp.single (E := fun _ : Allowed N => x.H.E) 2 i t k
    rw [split_pair_apply, orthonormal_iff_ite.mp (basis N).orthonormal]
    by_cases h : k = i
    · subst k
      rw [ite_eq_left rfl, one_smul, lp.single_apply_self]
    · rw [ite_eq_right h, zero_smul, lp.single_apply_ne _ _ _ h]
  calc
    _ = ⟪a, (embed I j read).adjoint v⟫_ℂ := by rw [ha, lp.inner_single_left]
    _ = ⟪embed I j read a, v⟫_ℂ := (embed I j read).adjoint_inner_right a v
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [extension_onPair (split x.H N) residual read t (basis N i)] with e he
      change embed I j read a e = _ at he
      rw [he]

local notation "mate" => x.θ.boundary.symmetry.mate

/-- Mate covariance of the adjoint at every allowed axis, on the same measure. -/
theorem adjoint_mate (read' : Read I j N)
    (hpair : ∀ u t, mate ((residual).pair u t) = (residual).pair (mate u) (mate t))
    (hread : ∀ i : Allowed N, ∀ᵐ e ∂MeasureAxis I j, read' (basis N i) e = mate (read (basis N i) e))
    (v v' : Lp x.H.E 2 (MeasureAxis I j)) (hv : ∀ᵐ e ∂MeasureAxis I j, v' e = mate (v e))
    (i : Allowed N) :
    (embed I j read').adjoint v' i = mate ((embed I j read).adjoint v i) := by
  apply ext_inner_left ℂ
  intro t
  have ht : mate (mate t) = t := x.θ.boundary.symmetry.involutive t
  calc
    _ = ∫ e, ⟪(residual).pair (read' (basis N i) e) t, v' e⟫_ℂ ∂MeasureAxis I j :=
      adjoint_axis_test I j read' i t v'
    _ = ∫ e, conj ⟪(residual).pair (read (basis N i) e) (mate t), v e⟫_ℂ ∂MeasureAxis I j := by
      apply integral_congr_ae
      filter_upwards [hread i, hv] with e he he'
      have hp : mate ((residual).pair (read (basis N i) e) (mate t)) =
          (residual).pair (mate (read (basis N i) e)) t := by rw [hpair, ht]
      rw [he, he', ← hp]
      exact x.θ.boundary.symmetry.anti _ _
    _ = conj (∫ e, ⟪(residual).pair (read (basis N i) e) (mate t), v e⟫_ℂ ∂MeasureAxis I j) :=
      integral_conj
    _ = conj ⟪mate t, (embed I j read).adjoint v i⟫_ℂ := by
      rw [adjoint_axis_test I j read i (mate t) v]
    _ = _ := by
      simpa only [ht] using (x.θ.boundary.symmetry.anti (mate t) ((embed I j read).adjoint v i)).symm

end QG.Scalar.Binding.OccupiedAxisTest
