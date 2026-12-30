import QG.Scalar.Integration.Shapes.RegisteredShapeRawPlace
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLowSlotGram

/-! Distinct low-body digits separate the restored raw placement columns. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null QG.Canonical
open QG.Scalar.Microscopic
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open BandFockProduct (InRegion join join_coherent eq_of_coherent)
open PhysicalLowBodyDigits (digitBand_disjoint digitBand_subset)
open private rawPlaceAxis rawBasePlacement from QG.Scalar.Integration.Shapes.RegisteredShapeRawPlace
open private HasDigit bodyInRegion joined_digit from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLowSlotGram
open private inner_eq_zero_of_wave_products from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonInstalledGram

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096

variable {c : Constants} (x : Realized c) (H : Harmonics) {s : QG.ScalarModel.BH.IdleLaw.Setting}
  {ι : Type} [Fintype ι] (d : Mesh s) (C : ℝ)
  (axis : ∀ m, Fin (dimension d m) → x.H.E)
  (partner : ∀ m, Fin (dimension d m) → ι → x.H.E)

private theorem rawPlace_low_digit (i : Fin 2) {m : ℕ} (j : Fin (dimension d m))
    (hm : 0 < m) (hl : mass s m ≤ threshold s)
    (hAxis : axis m j = PhysicalLowBodyWave.vector H s x (Nat.pair m j.val))
    (f : Option ι → x.H.E) (y : Space3) :
    BodyPlacement.Supported x
      (restore x 0 y (∑ l : Option ι, rawPlace x d C axis partner (.resident i m j.val) l (f l)))
      (fun _ k _ => HasDigit (c := c) H s (Nat.pair m j.val) k) := by
  let a := PhysicalLowBodyWave.vector H s x (Nat.pair m j.val)
  let z := QG.ScalarModel.BH.IdleLaw.Slot.resident i m j.val
  have hsum : (∑ l : Option ι, rawPlace x d C axis partner z l (f l)) =
      PhysicalPostCut.afterCut x s m (rawPlaceAxis x (s := s) C m a (f none)) := by
    rw [Fintype.sum_option]
    simp [rawPlace, rawBasePlacement, PartnerWalk.legal, z, Slot.amount, hl, not_lt_of_ge hl,
      j.isLt, hm, hAxis, a]
  change BodyPlacement.Supported x (restore x 0 y (∑ l : Option ι,
    rawPlace x d C axis partner z l (f l))) _
  rw [hsum]
  apply PhysicalOrderedSameArmGram.restore_supported
  let I := BodyPlacement.occupiedBands s (mass s m) C
  let V := {k : Space3 | frequency c k ∈ I}
  have hV : MeasurableSet V := (show Measurable (frequency c) by unfold frequency; fun_prop)
    (PhysicalPostCut.occupiedBands_measurable s (mass s m) C)
  let t := PhysicalPostCut.beforeCut x s C m (f none)
  have hv : BodyPlacement.Vacant x t I := PhysicalPostCut.beforeCut_vacant x s C hm (f none)
  have hOut : InRegion x Vᶜ t := hv
  have hIn : InRegion x V a := bodyInRegion H s _ hl
  let W := rawPlaceAxis x (s := s) C m a (f none)
  have he : W = join hV hOut hIn := by
    apply eq_of_coherent
    intro g hg
    change ⟪x.F.expVec g, PhysicalBodyPacking.withBody x I
        (PhysicalPostCut.occupiedBands_measurable _ _ _) a t⟫_ℂ = _
    rw [PhysicalBodyPacking.withBody_coherent x I _ hIn hv hg, join_coherent hV hOut hIn hg,
      mul_comm]
  have hDigit : BodyPlacement.Supported x W (fun _ k _ => HasDigit (c := c) H s (Nat.pair m j.val) k) := by
    rw [he]
    exact joined_digit H s _ hl hv
  have hAfter := PhysicalPostCut.afterCut_spec x s m W
  rw [PostCut.After, ite_eq_right (not_lt_of_ge hl)] at hAfter
  intro n
  filter_upwards [hAfter n, hDigit n] with k hk hD σ hn
  change x.F.wave n (PhysicalPostCut.afterCut x s m W) k σ ≠ 0 at hn
  rw [hk] at hn
  by_cases h : EmissionRest.Low c s k
  · exact hD σ (by simpa only [ite_eq_left h] using hn)
  · simp [h] at hn

/-- At different positive low rows on the same arm, the original restored
raw placements are orthogonal for independent inputs and restorations. -/
theorem rawPlace_low_inner (i : Fin 2) {m m' : ℕ}
    (j : Fin (dimension d m)) (j' : Fin (dimension d m'))
    (hm : 0 < m) (hm' : 0 < m') (hl : mass s m ≤ threshold s) (hl' : mass s m' ≤ threshold s)
    (hne : (m,j.val) ≠ (m',j'.val))
    (hAxis : axis m j = PhysicalLowBodyWave.vector H s x (Nat.pair m j.val))
    (hAxis' : axis m' j' = PhysicalLowBodyWave.vector H s x (Nat.pair m' j'.val))
    (f f' : Option ι → x.H.E) (y y' : Space3) :
    ⟪restore x 0 y (∑ l : Option ι, rawPlace x d C axis partner (.resident i m j.val) l (f l)),
      restore x 0 y' (∑ l : Option ι, rawPlace x d C axis partner (.resident i m' j'.val) l (f' l))⟫_ℂ = 0 := by
  have hd : Nat.pair m j.val ≠ Nat.pair m' j'.val := by
    intro he
    obtain ⟨hmEq, hjEq⟩ := Nat.pair_eq_pair.mp he
    exact hne (Prod.ext hmEq hjEq)
  apply inner_eq_zero_of_wave_products
  intro n
  filter_upwards [rawPlace_low_digit x H d C axis partner i j hm hl hAxis f y n,
    rawPlace_low_digit x H d C axis partner i j' hm' hl' hAxis' f' y' n] with k hk hk' σ
  by_contra! h
  obtain ⟨l, hDigit⟩ := (hk σ h.1).1
  exact Set.disjoint_left.mp (digitBand_disjoint H s false hd) hDigit
    ((hk' σ h.2).2 l (digitBand_subset H s false _ hDigit))

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
