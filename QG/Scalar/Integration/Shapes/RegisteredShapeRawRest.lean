import QG.Scalar.Integration.Shapes.RegisteredShapeRawPlace
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighRest

/-! Residual momentum and spin support for the original legal-slot placement. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.ScalarModel.Null QG.Canonical QG.Scalar.Microscopic
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open BodyPlacement (markerBand nearestScale)
open BandFockProduct (InRegion join join_coherent join_support eq_of_coherent)
open private rawBasePlacement from QG.Scalar.Integration.Shapes.RegisteredShapeRawPlace
open private read_high travelTest from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighRest
open private region region_measurable fully_in outside soft_region hard_region partner_region
  join_union hardMeas partnerMeas from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLargeBodyProduct

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {s : QG.ScalarModel.BH.IdleLaw.Setting}

/-- At or below threshold only the empty partner label survives, and the
original post-cut gives low residual support through spatial restoration. -/
theorem rawPlace_lowRest {ι : Type} [Fintype ι] (d : Mesh s) (C : ℝ)
    (axis : ∀ m, Fin (dimension d m) → x.H.E)
    (partner : ∀ m, Fin (dimension d m) → ι → x.H.E)
    (z : QG.ScalarModel.BH.IdleLaw.Slot) (hLow : mass s z.amount ≤ threshold s) (y : Space3)
    (f : Option ι → x.H.E) :
    BodyPlacement.LowRest x s (restore x 0 y (∑ l, rawPlace x d C axis partner z l (f l))) := by
  rw [Fintype.sum_option]
  simp [rawPlace, PartnerWalk.legal, hLow, not_lt_of_ge hLow]
  apply PhysicalOrderedSameArmGram.restore_supported
  exact PhysicalPostCut.afterCut_lowRest x s (not_lt_of_ge hLow)
    (rawBasePlacement x d C axis z (f none))

variable {b : Radius} {p : Body.Calibration b} {μ : Measure Mat3}
  {d : Mesh s} {D : PartnerFrame.Data s μ} {τ C : ℝ}
  {axis : ∀ m, Fin (dimension d m) → x.H.E}
  {large : ∀ m, 0 < m → threshold s < mass s m →
    BodyPlacement.Large x p s d.partner (mass s m) τ C (axis m)}

private theorem rawPlace_some_high (W : PartnerBody.Data x p d D τ C axis large)
    (i : Fin 2) {m : ℕ} (k : Fin (dimension d m))
    (hm : 0 < m) (hh : threshold s < mass s m)
    (sep : LargeBodyReads.Separation s (mass s m) C) (l : D.Index) (v : x.H.E) :
    BodyPlacement.Supported x (rawPlace x d C axis W.axis (.resident i m k.val) (some l) v)
      (fun _ q σ => EmissionRest.High c p s d.partner (mass s m) τ C q σ) := by
  let L := large m hm hh
  let t := PhysicalPostCut.beforeCut x s C m v
  let hF := soft_region (L.filled k)
  let hH := hard_region L.phased
  let hP := partner_region (W.stored m hm hh l)
  let hAway := outside hF sep.soft_hard
  let u := join (hardMeas (mass s m)) hAway hH
  have hu := join_support (hardMeas (mass s m)) hAway hH
    (LargeBodyReads.filling_support (L.filled k)) (LargeBodyReads.hard_support L.phased)
  have huRegion : InRegion x (region c (LargeBodyReads.soft (mass s m) ∪ Body.hardBand (mass s m))) u :=
    join_union (hardMeas (mass s m)) hAway hH hF hH
  let huAway := outside huRegion (disjoint_union_left.mpr ⟨sep.soft_partner, sep.hard_partner⟩)
  let a := W.axis m k l
  have ha : a = join (partnerMeas s C) huAway hP := by
    apply eq_of_coherent
    intro f hf
    rw [W.product m hm hh k l f hf, join_coherent _ _ _ hf,
      show ⟪x.F.expVec f,u⟫_ℂ = _ from join_coherent _ _ _ hf]
  have haSplit := join_support (partnerMeas s C) huAway hP hu
    (LargeBodyReads.partner_support (W.stored m hm hh l))
  rw [← ha] at haSplit
  let I := BodyPlacement.occupiedBands s (mass s m) C
  have hI : MeasurableSet (region c I) :=
    region_measurable (PhysicalPostCut.occupiedBands_measurable s (mass s m) C)
  have haRegion : InRegion x (region c I) a := by
    apply fully_in (W.whole m hm hh k l)
    intro _ _ _ h j
    change _ ∈ BodyPlacement.occupiedBands s (mass s m) C
    rw [BodyPlacement.occupiedBands, ite_eq_left hh]
    rcases h.1 j with h | ⟨_, (h | h) | h⟩
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have htRegion : InRegion x (region c I)ᶜ t := PhysicalPostCut.beforeCut_vacant x s C hm v
  have ht : BodyPlacement.HighTravel x s C t := PhysicalPostCut.beforeCut_highTravel x s C hh v
  have htSplit : BodyPlacement.Supported x t (travelTest c s (mass s m) C) := by
    intro n
    filter_upwards [ht n, htRegion n] with q hq hVac σ hn
    exact ⟨(hq σ hn).1, (hq σ hn).2.1, (hq σ hn).2.2, hVac σ hn⟩
  have hStored : rawPlace x d C axis W.axis (.resident i m k.val) (some l) v =
      join hI htRegion haRegion := by
    have hGuard : 0 < m ∧ threshold s < mass s m ∧ k.val < dimension d m := ⟨hm, hh, k.isLt⟩
    have hLegal : PartnerWalk.legal s (QG.ScalarModel.BH.IdleLaw.Slot.resident i m k.val).amount
        (some l) := hh
    simp only [rawPlace, ite_eq_left hLegal, dite_eq_left hGuard]
    apply eq_of_coherent
    intro f hf
    change ⟪x.F.expVec f, PhysicalBodyPacking.withBody x I
      (PhysicalPostCut.occupiedBands_measurable s (mass s m) C) a t⟫_ℂ = _
    rw [PhysicalBodyPacking.withBody_coherent x I _ haRegion htRegion hf,
      join_coherent _ _ _ hf, mul_comm]
  rw [hStored]
  intro n
  filter_upwards [join_support hI htRegion haRegion htSplit haSplit n] with q hq σ hn
  obtain ⟨t, u, E, ht, hu⟩ := hq σ hn
  exact read_high sep hh ⟨u, t, (Equiv.sumComm _ _).trans E, hu, ht⟩

/-- Above threshold the restored sum retains the four occupied-band tests
and the separate travelling bounds on every momentum and spin sector. -/
theorem rawPlace_high_supported (W : PartnerBody.Data x p d D τ C axis large)
    (i : Fin 2) {m : ℕ} (k : Fin (dimension d m))
    (hm : 0 < m) (hh : threshold s < mass s m)
    (sep : LargeBodyReads.Separation s (mass s m) C) (y : Space3)
    (f : Option D.Index → x.H.E) :
    BodyPlacement.Supported x
      (restore x 0 y (∑ l, rawPlace x d C axis W.axis (.resident i m k.val) l (f l)))
      (fun _ q σ => EmissionRest.High c p s d.partner (mass s m) τ C q σ) := by
  apply PhysicalOrderedSameArmGram.restore_supported
  apply PhysicalOrderedFeedProduct.supported_sum
  intro l _
  cases l with
  | none =>
    have hz : rawPlace x d C axis W.axis (.resident i m k.val) none = 0 := by
      simp [rawPlace, PartnerWalk.legal, Slot.amount, not_le_of_gt hh]
    rw [hz, zero_apply]
    intro n
    filter_upwards [QG.Scalar.Fields.wave_zero
      ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩ n] with q hq σ hn
    exact (hn (congrFun hq σ)).elim
  | some l => exact rawPlace_some_high W i k hm hh sep l _

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
