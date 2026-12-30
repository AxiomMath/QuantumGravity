import QG.Scalar.Integration.Shapes.RegisteredShapeRawPlace
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedSameArmGram

/-! Same-arm Gram for restored raw high placements with a common frequency cut. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Boson QG.Recognition QG.Witness QG.Scalar.Microscopic
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open private historyTensor from QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalPartnerHistoryData
open private coherent_pairs_total from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOpeningContinuation
open private frequencyProjection indicator_coherent complement_coherent restore_probe restore_expVec
  high_level_pos from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedSameArmGram

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {s : QG.ScalarModel.BH.IdleLaw.Setting}
  {b : Radius} {p : Body.Calibration b} {μ : Measure Mat3}
  {d : Mesh s} {D : PartnerFrame.Data s μ} {τ C : ℝ}
  {axis : ∀ m, Fin (dimension d m) → x.H.E}
  {large : ∀ m, 0 < m → threshold s < mass s m →
    BodyPlacement.Large x p s d.partner (mass s m) τ C (axis m)}

private theorem cutoff_measurable (cutoff : ℝ) :
    MeasurableSet {k : Space3 | cutoff < frequency c k} :=
  measurableSet_lt measurable_const (continuous_const.mul continuous_norm).measurable

private theorem split_raw_high (W : PartnerBody.Data x p d D τ C axis large)
    (i : Fin 2) {m : ℕ} (j : Fin (dimension d m)) (hh : threshold s < mass s m)
    {cutoff : ℝ} (hd : C * r s.1 ^ (-9 / 10 : ℝ) ≤ cutoff)
    (hband : ∀ h ∈ BodyPlacement.occupiedBands s (mass s m) C, cutoff < h)
    (l : D.Index) (y : Space3) (v : x.H.E) :
    splitLift x.F (historyTensor x.H) (frequencyProjection (cutoff_measurable (c := c) cutoff))
        (restore x 0 y (rawPlace x d C axis W.axis (.resident i m j.val) (some l) v)) =
      (historyTensor x.H).pair (restore x 0 y (W.axis m j l))
        (restore x 0 y (PhysicalPostCut.beforeCut x s C m v)) := by
  let T := historyTensor x.H
  let A := W.axis m j l
  let t := PhysicalPostCut.beforeCut x s C m v
  let I := BodyPlacement.occupiedBands s (mass s m) C
  let hI := PhysicalPostCut.occupiedBands_measurable s (mass s m) C
  let K := {k : Space3 | cutoff < frequency c k}
  let hK := cutoff_measurable (c := c) cutoff
  let E := splitLift x.F T (frequencyProjection hK)
  have hm := high_level_pos hh
  have hA : BodyPlacement.Supported x A (fun _ k _ => ∀ a, frequency c (k a) ∈ I) := by
    intro n
    filter_upwards [W.whole m hm hh j l n] with k hk σ hn a
    have ha := (hk σ hn).1 a
    change frequency c (k a) ∈ BodyPlacement.occupiedBands s (mass s m) C
    simp only [BodyPlacement.occupiedBands, ite_eq_left hh, Set.mem_union] at ha ⊢
    tauto
  have hbody : BodyPlacement.Supported x A (fun _ k _ => ∀ a, k a ∈ K) :=
    fun n => (hA n).mono fun _ hk σ hn a => hband _ (hk σ hn a)
  have htravel : BodyPlacement.Supported x t (fun _ k _ => ∀ a, k a ∉ K) := by
    intro n
    filter_upwards [PhysicalPostCut.beforeCut_highTravel x s C hh v n] with k hk σ hn a
    exact not_lt_of_ge (((hk σ hn).2.2 a).trans hd)
  have hPacked (f : Amp) (hf : Amplitude f) :
      ⟪x.F.expVec f, rawPlace x d C axis W.axis (.resident i m j.val) (some l) v⟫_ℂ =
        ⟪x.F.expVec f, A⟫_ℂ * ⟪x.F.expVec f, t⟫_ℂ := by
    have hLegal : PartnerWalk.legal s (QG.ScalarModel.BH.IdleLaw.Slot.resident i m j.val).amount
        (some l) := hh
    have hGuard : 0 < m ∧ threshold s < mass s m ∧ j.val < dimension d m := ⟨hm, hh, j.isLt⟩
    simp only [rawPlace, ite_eq_left hLegal, dite_eq_left hGuard]
    change ⟪x.F.expVec f, PhysicalBodyPacking.withBody x I hI A t⟫_ℂ = _
    exact PhysicalBodyPacking.withBody_coherent x I hI hA
      (PhysicalPostCut.beforeCut_vacant x s C hm v) hf
  refine eqByTotal (coherent_pairs_total x T) fun z => ?_
  let f := z.1
  let g := z.2
  change ⟪T.pair (x.F.expVec f.val) (x.F.expVec g.val),
      E.toContinuousLinearMap (restore x 0 y
        (rawPlace x d C axis W.axis (.resident i m j.val) (some l) v))⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_left]
  change ⟪mergeLift x.F T (frequencyProjection hK) (T.pair (x.F.expVec f.val) (x.F.expVec g.val)),
      restore x 0 y (rawPlace x d C axis W.axis (.resident i m j.val) (some l) v)⟫_ℂ = _
  have ha := (frequencyProjection hK).valid_merge f.property g.property
  rw [mergeLift_expVec x.F T _ f.property g.property, T.inner, restore_probe, restore_expVec (-y) ha,
    hPacked _ (space_valid _ ha), ← restore_expVec (-y) ha, ← restore_probe y, ← restore_probe y,
    indicator_coherent hK (PhysicalOrderedSameArmGram.restore_supported y hbody) f.property g.property,
    complement_coherent hK (PhysicalOrderedSameArmGram.restore_supported y htravel) f.property g.property]

/-- A common frequency cut isolates both stored bodies. Their cross-translation
Gram gives orthogonality of the restored raw sums for independent incident fields. -/
theorem rawPlace_high_high_inner_of_body (W : PartnerBody.Data x p d D τ C axis large)
    (i : Fin 2) {m m' : ℕ} (j : Fin (dimension d m)) (j' : Fin (dimension d m'))
    (hh : threshold s < mass s m) (hh' : threshold s < mass s m')
    {cutoff : ℝ} (hd : C * r s.1 ^ (-9 / 10 : ℝ) ≤ cutoff)
    (hband : ∀ h ∈ BodyPlacement.occupiedBands s (mass s m) C, cutoff < h)
    (hband' : ∀ h ∈ BodyPlacement.occupiedBands s (mass s m') C, cutoff < h)
    (hBody : ∀ (l l' : D.Index) (X X' : Space3),
      ⟪restore x 0 X (W.axis m j l), restore x 0 X' (W.axis m' j' l')⟫_ℂ = 0)
    (y y' : Space3) (f f' : Option D.Index → x.H.E) :
    ⟪restore x 0 y (∑ l, rawPlace x d C axis W.axis (.resident i m j.val) l (f l)),
      restore x 0 y' (∑ l, rawPlace x d C axis W.axis (.resident i m' j'.val) l (f' l))⟫_ℂ = 0 := by
  simp only [map_sum]
  rw [sum_inner]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [inner_sum]
  refine Finset.sum_eq_zero fun l' _ => ?_
  cases l with
  | none => simp [rawPlace, PartnerWalk.legal, Slot.amount, not_le_of_gt hh]
  | some l =>
    cases l' with
    | none => simp [rawPlace, PartnerWalk.legal, Slot.amount, not_le_of_gt hh']
    | some l' =>
      let T := historyTensor x.H
      let E := splitLift x.F T (frequencyProjection (cutoff_measurable (c := c) cutoff))
      rw [← E.inner_map_map, split_raw_high W i j hh hd hband l y (f (some l)),
        split_raw_high W i j' hh' hd hband' l' y' (f' (some l')), T.inner,
        hBody l l' y y', zero_mul]

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
