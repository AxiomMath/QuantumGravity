import QG.Scalar.Integration.Shapes.RegisteredShapeRawPlace
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedSameArmGram

/-! Orthogonality of the original raw placement on each fixed slot. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Boson QG.Recognition QG.Witness QG.Scalar.Microscopic
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open private rawPlaceAxis from QG.Scalar.Integration.Shapes.RegisteredShapeRawPlace
open private historyTensor from QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalPartnerHistoryData
open private coherent_pairs_total from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOpeningContinuation
open private frequencyProjection indicator_coherent complement_coherent
  from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedSameArmGram

set_option autoImplicit false

variable {c : Constants} (x : Realized c) {s : QG.ScalarModel.BH.IdleLaw.Setting}

private theorem bodyMomenta_measurable (s : QG.ScalarModel.BH.IdleLaw.Setting) (m : ℕ) (C : ℝ) :
    MeasurableSet (frequency c ⁻¹' BodyPlacement.occupiedBands s (mass s m) C) :=
  (PhysicalPostCut.occupiedBands_measurable s (mass s m) C).preimage
    (continuous_const.mul continuous_norm).measurable

private theorem rawPlaceAxis_split (C : ℝ) {m : ℕ} (hm : 0 < m) {b : x.H.E}
    (hb : BodyPlacement.Supported x b (fun _ k _ =>
      ∀ i, frequency c (k i) ∈ BodyPlacement.occupiedBands s (mass s m) C))
    (v : x.H.E) :
    splitLift x.F (historyTensor x.H) (frequencyProjection (bodyMomenta_measurable (c := c) s m C))
        (rawPlaceAxis x (s := s) C m b v) =
      (historyTensor x.H).pair b (PhysicalPostCut.beforeCut x s C m v) := by
  let D := historyTensor x.H
  let I := BodyPlacement.occupiedBands s (mass s m) C
  let hW := bodyMomenta_measurable (c := c) s m C
  let T := PhysicalPostCut.beforeCut x s C m v
  let E := splitLift x.F D (frequencyProjection hW)
  have hv : BodyPlacement.Vacant x T I := PhysicalPostCut.beforeCut_vacant x s C hm v
  refine eqByTotal (coherent_pairs_total x D) fun p => ?_
  let f := p.1
  let g := p.2
  change ⟪D.pair (x.F.expVec f.val) (x.F.expVec g.val),
      E.toContinuousLinearMap (rawPlaceAxis x (s := s) C m b v)⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_left]
  change ⟪mergeLift x.F D (frequencyProjection hW)
      (D.pair (x.F.expVec f.val) (x.F.expVec g.val)),
      PhysicalBodyPacking.withBody x I (PhysicalPostCut.occupiedBands_measurable _ _ _) b T⟫_ℂ =
    ⟪D.pair (x.F.expVec f.val) (x.F.expVec g.val), D.pair b T⟫_ℂ
  rw [mergeLift_expVec x.F D _ f.property g.property, D.inner,
    PhysicalBodyPacking.withBody_coherent x I _ hb hv
      ((frequencyProjection hW).valid_merge f.property g.property),
    indicator_coherent hW hb f.property g.property, complement_coherent hW hv f.property g.property]

/-- At a fixed slot, distinct carried labels have orthogonal placed
images for arbitrary incoming vectors. Only the stored high axes
require support and same-row orthogonality. -/
theorem rawPlace_apart {ι : Type} (d : Mesh s) (C : ℝ)
    (axis : ∀ m, Fin (dimension d m) → x.H.E)
    (partner : ∀ m, Fin (dimension d m) → ι → x.H.E)
    (hsupport : ∀ m, 0 < m → threshold s < mass s m → ∀ j a,
      BodyPlacement.Supported x (partner m j a) (fun _ k _ =>
        ∀ i, frequency c (k i) ∈ BodyPlacement.occupiedBands s (mass s m) C))
    (hapart : ∀ m, 0 < m → threshold s < mass s m → ∀ j (a a' : ι), a ≠ a' →
      ⟪partner m j a, partner m j a'⟫_ℂ = 0)
    (z : QG.ScalarModel.BH.IdleLaw.Slot) {l l' : Option ι} (hne : l ≠ l') (u v : x.H.E) :
    ⟪rawPlace x d C axis partner z l u, rawPlace x d C axis partner z l' v⟫_ℂ = 0 := by
  cases z with
  | departed i date =>
      cases l <;> cases l' <;> simp_all [rawPlace]
  | resident i m k =>
      by_cases hh : threshold s < mass s m
      · have hlow := not_le_of_gt hh
        cases l with
        | none =>
            simp [rawPlace, PartnerWalk.legal, Slot.amount, hlow]
        | some a =>
            cases l' with
            | none =>
                simp [rawPlace, PartnerWalk.legal, Slot.amount, hlow]
            | some a' =>
                by_cases h : 0 < m ∧ threshold s < mass s m ∧ k < dimension d m
                · simp only [rawPlace, PartnerWalk.legal, Slot.amount, ite_eq_left hh, dite_eq_left h]
                  let D := historyTensor x.H
                  let E := splitLift x.F D
                    (frequencyProjection (bodyMomenta_measurable (c := c) s m C))
                  let j : Fin (dimension d m) := ⟨k, h.2.2⟩
                  rw [← E.inner_map_map,
                    rawPlaceAxis_split x C h.1 (hsupport m h.1 hh j a) u,
                    rawPlaceAxis_split x C h.1 (hsupport m h.1 hh j a') v,
                    D.inner, hapart m h.1 hh j a a' (fun he => hne (congrArg some he)), zero_mul]
                · simp only [rawPlace, PartnerWalk.legal, Slot.amount, ite_eq_left hh, dite_eq_right h,
                    zero_apply, inner_zero_left]
      · cases l with
        | none =>
            cases l' with
            | none => exact (hne rfl).elim
            | some a => simp [rawPlace, PartnerWalk.legal, Slot.amount, hh]
        | some a => simp [rawPlace, PartnerWalk.legal, Slot.amount, hh]

/-- The original partner body data supply both placement premises. -/
theorem rawPlace_apart_of_partnerBody {b : Radius} {p : Body.Calibration b} {μ : Measure Mat3}
    {d : Mesh s} {D : PartnerFrame.Data s μ} {τ C : ℝ}
    {axis : ∀ m, Fin (dimension d m) → x.H.E}
    {large : ∀ m, 0 < m → threshold s < mass s m →
      BodyPlacement.Large x p s d.partner (mass s m) τ C (axis m)}
    (W : PartnerBody.Data x p d D τ C axis large)
    (z : QG.ScalarModel.BH.IdleLaw.Slot) {l l' : Option D.Index} (hne : l ≠ l') (u v : x.H.E) :
    ⟪rawPlace x d C axis W.axis z l u, rawPlace x d C axis W.axis z l' v⟫_ℂ = 0 := by
  refine rawPlace_apart x d C axis W.axis ?_ ?_ z hne u v
  · intro m hm hh j a n
    filter_upwards [W.whole m hm hh j a n] with k hk σ hn i
    have hi := (hk σ hn).1 i
    simp only [BodyPlacement.occupiedBands, ite_eq_left hh, Set.mem_union] at hi ⊢
    tauto
  · intro m hm hh j a a' ha
    simpa [ha] using W.basis m hm hh m hm hh j j a a'

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
