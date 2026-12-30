import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalVisitNorm
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedFocusedRange

/-! Read the exact visit budget through the actual body adjoints and
the canonical orthogonal date projections. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Canonical
open QG.ScalarModel.BH.IdleLaw (dimension threshold mass)
open QG.Canonical.BH.IdleLaw (Opening Exit Live moving)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalVisitMovingBudget

open private residentBody residentBody_contract from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedFocusedRange
open private projection_norm_le from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalEmissionAction
open private free_le from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedContinuationL2

set_option maxHeartbeats 1000000

private theorem adjoints_sq_le {H K : Hilbert} {ι : Type*} (L : ι → Between H K)
    (hL : ∀ i u, ‖L i u‖ ≤ ‖u‖)
    (hApart : ∀ i j, i ≠ j → ∀ u v, ⟪L i u,L j v⟫_ℂ = 0)
    (S : Finset ι) (u : K.E) :
    ∑ i ∈ S, ‖(L i).adjoint u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  let a (i : ι) := (L i).adjoint u
  let v (i : ι) := L i (a i)
  let y := ∑ i ∈ S, v i
  have hy : ‖y‖ ^ 2 = ∑ i ∈ S, ‖v i‖ ^ 2 := by
    change ‖∑ i ∈ S, v i‖ ^ 2 = _
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    simp only [sum_inner, inner_sum]
    change (∑ i ∈ S, ∑ j ∈ S, ⟪v j,v i⟫_ℂ).re = _
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single_of_mem i hi]
    · exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    · intro j _ hj
      exact hApart j i hj _ _
  have hInner : (⟪y,u⟫_ℂ).re = ∑ i ∈ S, ‖a i‖ ^ 2 := by
    simp only [y, sum_inner, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (⟪L i (a i),u⟫_ℂ).re = _
    rw [← (L i).adjoint_inner_right]
    exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  have hNorm : ‖y‖ ^ 2 ≤ ∑ i ∈ S, ‖a i‖ ^ 2 :=
    hy.trans_le (Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hL i (a i)) 2)
  have hsub := norm_sub_sq (𝕜 := ℂ) y u
  rw [RCLike.re_to_complex, hInner] at hsub
  change ∑ i ∈ S, ‖a i‖ ^ 2 ≤ _
  linarith only [hsub, hNorm, sq_nonneg ‖y - u‖]

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {s : QG.ScalarModel.BH.IdleLaw.Setting} (P : Opening B s) (E : Exit P)

abbrev ResidentIndex := ℕ × ℕ × Option P.partnerFrame.Index

private def residentRow (q : ResidentIndex P) : Between x.H P.transport.K :=
  residentBody P q.2.2 (q.1, q.2.1)

private theorem residentRow_apart (q q' : ResidentIndex P) (h : q ≠ q')
    (u u' : x.H.E) : ⟪residentRow P q u, residentRow P q' u'⟫_ℂ = 0 := by
  unfold residentRow residentBody
  split
  next hq =>
    split
    next hq' =>
      exact P.transport.separate q.1 q'.1 ⟨q.2.1,hq.2⟩ ⟨q'.2.1,hq'.2⟩ q.2.2 q'.2.2 h u u'
    next => simp
  next => simp

/-- All partner axes and resident rows of a given interpolation axis
use one Bessel bound, including the canonical invalid-row zeros. -/
theorem resident_sq_le (i : Fin 2) (t : ℝ) (S : Finset (ResidentIndex P))
    (u : P.transport.K.E) :
    (∑ q ∈ S, ‖moving P E (.resident i q.1 q.2.1) t q.2.2 u‖ ^ 2) ≤
      ‖P.transport.ongoing P.turn t i u‖ ^ 2 := by
  have h (q : ResidentIndex P) :
      moving P E (.resident i q.1 q.2.1) t q.2.2 u =
        (residentRow P q).adjoint (P.transport.ongoing P.turn t i u) := by
    by_cases hq : 0 < q.1 ∧ q.2.1 < dimension P.d q.1
    · simp only [moving, residentRow, residentBody, dite_eq_left hq]
    · simp only [moving, residentRow, residentBody, dite_eq_right hq,
        map_zero ContinuousLinearMap.adjoint, zero_apply]
  simp_rw [h]
  exact adjoints_sq_le (residentRow P) (fun q => residentBody_contract q.2.2 (q.1,q.2.1))
    (residentRow_apart P) S _

/-- The literal spent axes on the original mutually orthogonal date
projections, including the unresolved date `none`. -/
theorem departed_sq_le (i : Fin 3) (t : ℝ) (S : Finset (Option ℕ))
    (u : P.transport.K.E) :
    (∑ q ∈ S, ‖moving P E (.departed i q) t none u‖ ^ 2) ≤
      ‖P.transport.lastSector P.turn t i u‖ ^ 2 := by
  let v := P.transport.lastSector P.turn t i u
  have hZ (q : Option ℕ) : (E.Z q).adjoint = E.Z q := (E.resolve.1 q).1.adjoint_eq
  have hApart (q q' : Option ℕ) (h : q ≠ q') (a b : x.H.E) :
      ⟪E.Z q a, E.Z q' b⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hZ]
    change ⟪a, (E.Z q * E.Z q') b⟫_ℂ = 0
    rw [E.resolve.2.1 h, zero_apply, inner_zero_right]
  calc
    _ ≤ ∑ q ∈ S, ‖(E.Z q).adjoint v‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro q _
      rw [hZ]
      exact pow_le_pow_left₀ (norm_nonneg _) (free_le _ _) 2
    _ ≤ _ := adjoints_sq_le E.Z (fun q => projection_norm_le _ (E.resolve.1 q)) hApart S v

private theorem moving_budget_of_joint (t : ℝ)
    (S : Fin 2 → Finset (ResidentIndex P)) (D : Fin 3 → Finset (Option ℕ))
    (u : P.transport.K.E)
    (hj : (∑ i : Fin 2, ‖P.transport.ongoing P.turn t i u‖ ^ 2) +
      (∑ i : Fin 3, ‖P.transport.lastSector P.turn t i u‖ ^ 2) = ‖u‖ ^ 2) :
    (∑ i : Fin 2, ∑ q ∈ S i, ‖moving P E (.resident i q.1 q.2.1) t q.2.2 u‖ ^ 2) +
      (∑ i : Fin 3, ∑ q ∈ D i, ‖moving P E (.departed i q) t none u‖ ^ 2) ≤ ‖u‖ ^ 2 :=
  (add_le_add (Finset.sum_le_sum fun i _ => resident_sq_le P E i t (S i) u)
    (Finset.sum_le_sum fun i _ => departed_sq_le P E i t (D i) u)).trans_eq hj

/-- One finite budget across both resident arms, all three last axes,
the body multiplicity and the original date sectors. -/
theorem moving_budget (t : ℝ)
    (hfree : Commute (projector P.transport.empty) (P.transport.energy.bounded (forward 1 t)))
    (S : Fin 2 → Finset (ResidentIndex P)) (D : Fin 3 → Finset (Option ℕ))
    (u : P.transport.K.E) :
    (∑ i : Fin 2, ∑ q ∈ S i, ‖moving P E (.resident i q.1 q.2.1) t q.2.2 u‖ ^ 2) +
      (∑ i : Fin 3, ∑ q ∈ D i, ‖moving P E (.departed i q) t none u‖ ^ 2) ≤ ‖u‖ ^ 2 :=
  moving_budget_of_joint P E t S D u
    (PhysicalVisitNorm.joint_norm_sq P.transport P.turn
      (P.shape.2.1 0).continuous.measurable t hfree u)

/-- The actually constructed exterior transport realizes the single
budget on any one of the chosen stationary openings. -/
theorem stationary_moving_budget (A : PhysicalStationaryOpening.Family B) (key : Live B)
    (E : Exit (A.table.atKey key)) (t : ℝ)
    (S : Fin 2 → Finset (ResidentIndex (A.table.atKey key))) (D : Fin 3 → Finset (Option ℕ))
    (u : (A.table.atKey key).transport.K.E) :
    let P := A.table.atKey key
    (∑ i : Fin 2, ∑ q ∈ S i, ‖moving P E (.resident i q.1 q.2.1) t q.2.2 u‖ ^ 2) +
      (∑ i : Fin 3, ∑ q ∈ D i, ‖moving P E (.departed i q) t none u‖ ^ 2) ≤ ‖u‖ ^ 2 := by
  let I := A.atKey key
  let P := A.table.atKey key
  exact moving_budget_of_joint P E t S D u
    (PhysicalVisitNorm.exterior_joint_norm_sq I.partnerDesign I.exterior I.partnerClearance I.decay
      P.turn (P.shape.2.1 0).continuous.measurable t u)

end QG.Scalar.Microscopic.PhysicalVisitMovingBudget
