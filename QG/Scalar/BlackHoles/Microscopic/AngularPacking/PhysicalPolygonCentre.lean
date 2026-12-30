import QG.Canonical.BlackHoles.PolygonView
import Mathlib.MeasureTheory.Group.Prod

/-! The exact total-momentum and centred-legs coordinates for the
sixteen-particle polygon, with unit Lebesgue Jacobian. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical.PolygonView

namespace QG.Scalar.Microscopic.PhysicalPolygonCentre

abbrev FreeLegs := Fin 15 → Space3

private def lastAndPrefix : Order ≃ᵐ Space3 × FreeLegs :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin 16 => Space3) (Fin.last 15)

private theorem lastAndPrefix_apply (k : Order) :
    lastAndPrefix k = (k (Fin.last 15), fun j => k j.castSucc) := by
  change (k (Fin.last 15), fun j => k ((Fin.last 15).succAbove j)) = _
  simp only [Fin.succAbove_last]

private theorem lastAndPrefix_preserving : MeasurePreserving lastAndPrefix :=
  volume_preserving_piFinSuccAbove (fun _ : Fin 16 => Space3) (Fin.last 15)

/-- Shift the last leg to the sum, keeping all remaining coordinates. -/
private def sumShift : Space3 × FreeLegs ≃ᵐ Space3 × FreeLegs where
  toFun z := (z.1 + ∑ j, z.2 j, z.2)
  invFun z := (z.1 - ∑ j, z.2 j, z.2)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := by
    change Measurable (fun z : Space3 × FreeLegs => (z.1 + ∑ j, z.2 j, z.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun z : Space3 × FreeLegs => (z.1 - ∑ j, z.2 j, z.2))
    fun_prop

private theorem sumShift_preserving : MeasurePreserving sumShift := by
  have h : MeasurePreserving (fun z : FreeLegs × Space3 => (z.1, (∑ j, z.1 j) + z.2)) :=
    (MeasurePreserving.id (volume : Measure FreeLegs)).skew_product (by fun_prop)
      (.of_forall fun u => map_add_left_eq_self (volume : Measure Space3) (∑ j, u j))
  convert (Measure.measurePreserving_swap.comp h).comp Measure.measurePreserving_swap using 1
  funext z
  simp [sumShift, Function.comp_def, add_comm]

private def mean (p : Space3) : Space3 := (16 : ℝ)⁻¹ • p

/-- Subtract the common one-sixteenth momentum from each free leg. -/
private def meanShift : Space3 × FreeLegs ≃ᵐ Space3 × FreeLegs where
  toFun z := (z.1, z.2 - fun _ => mean z.1)
  invFun z := (z.1, z.2 + fun _ => mean z.1)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := by
    change Measurable (fun z : Space3 × FreeLegs => (z.1, z.2 - fun _ => mean z.1))
    unfold mean
    fun_prop
  measurable_invFun := by
    change Measurable (fun z : Space3 × FreeLegs => (z.1, z.2 + fun _ => mean z.1))
    unfold mean
    fun_prop

private theorem meanShift_preserving : MeasurePreserving meanShift := by
  have h : MeasurePreserving (fun z : Space3 × FreeLegs => (z.1, (- fun _ => mean z.1) + z.2)) :=
    (MeasurePreserving.id (volume : Measure Space3)).skew_product (by unfold mean; fun_prop)
      (.of_forall fun p => map_add_left_eq_self (volume : Measure FreeLegs) (- fun _ => mean p))
  convert h using 1
  funext z
  simp [meanShift, sub_eq_add_neg, add_comm]

/-- The first coordinate is the actual TT total momentum. The remaining
coordinates are the first fifteen centred legs. -/
def centred : Order ≃ᵐ Space3 × FreeLegs :=
  (lastAndPrefix.trans sumShift).trans meanShift

theorem centred_apply (k : Order) :
    centred k = (∑ j, k j, fun j => k j.castSucc - (16 : ℝ)⁻¹ • ∑ i, k i) := by
  simp only [centred, MeasurableEquiv.trans_apply, lastAndPrefix_apply, sumShift, meanShift,
    MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, mean]
  have hsum : k (Fin.last 15) + (∑ j : Fin 15, k j.castSucc) = ∑ j, k j :=
    (add_comm _ _).trans (Fin.sum_univ_castSucc k).symm
  rw [hsum]
  rfl

theorem centred_preserving : MeasurePreserving centred :=
  meanShift_preserving.comp (sumShift_preserving.comp lastAndPrefix_preserving)

/-- The inverse restores the shared mean and the closing sixteenth leg. -/
theorem centred_symm_apply (z : Space3 × FreeLegs) :
    centred.symm z = Fin.snoc (fun j => (16 : ℝ)⁻¹ • z.1 + z.2 j)
      ((16 : ℝ)⁻¹ • z.1 - ∑ j, z.2 j) := by
  let k := centred.symm z
  have hk := centred.apply_symm_apply z
  rw [show centred.symm z = k from rfl, centred_apply] at hk
  have hsum : ∑ j, k j = z.1 := congrArg Prod.fst hk
  have hpref (j : Fin 15) : k j.castSucc = (16 : ℝ)⁻¹ • z.1 + z.2 j := by
    have h := congrFun (congrArg Prod.snd hk) j
    change k j.castSucc - (16 : ℝ)⁻¹ • ∑ i, k i = z.2 j at h
    rw [hsum] at h
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]
    rw [Fin.sum_univ_castSucc, Finset.sum_congr rfl (fun j _ => hpref j),
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hsum
    have h := eq_sub_of_add_eq' hsum
    change k (Fin.last 15) = _
    rw [h, ← Nat.cast_smul_eq_nsmul ℝ]
    module
  · rw [Fin.snoc_castSucc]
    exact hpref j

private def addScalar : (Space3 × FreeLegs) × Space3 ≃ᵐ (Space3 × FreeLegs) × Space3 where
  toFun z := ((z.1.1 + z.2, z.1.2), z.2)
  invFun z := ((z.1.1 - z.2, z.1.2), z.2)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := by
    change Measurable (fun z : (Space3 × FreeLegs) × Space3 => ((z.1.1 + z.2, z.1.2), z.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun z : (Space3 × FreeLegs) × Space3 => ((z.1.1 - z.2, z.1.2), z.2))
    fun_prop

private theorem addScalar_preserving (ν : Measure Space3) [SFinite ν] :
    MeasurePreserving addScalar (volume.prod ν) (volume.prod ν) := by
  have h : MeasurePreserving
      (fun z : Space3 × (Space3 × FreeLegs) => (z.1, (z.1 + z.2.1, z.2.2)))
      (ν.prod volume) (ν.prod volume) :=
    (MeasurePreserving.id ν).skew_product
      (by change Measurable (fun z : Space3 × (Space3 × FreeLegs) =>
            (z.1 + z.2.1, z.2.2)); fun_prop)
      (.of_forall fun p =>
        ((measurePreserving_add_left volume p).prod (MeasurePreserving.id volume)).map_eq)
  convert (Measure.measurePreserving_swap.comp h).comp Measure.measurePreserving_swap using 1
  funext z
  simp [addScalar, Function.comp_def, add_comm]

/-- The optional scalar leg changes the total momentum by its actual
value while leaving every centred TT leg and the scalar coordinate. -/
def withScalar : CarrierMomenta ≃ᵐ (Space3 × FreeLegs) × Space3 :=
  (centred.prodCongr (MeasurableEquiv.refl Space3)).trans addScalar

theorem withScalar_apply (a : CarrierMomenta) :
    withScalar a = ((a.2 + ∑ j, a.1 j, fun j => a.1 j.castSucc - (16 : ℝ)⁻¹ • ∑ i, a.1 i), a.2) := by
  change addScalar (centred a.1, a.2) = _
  rw [centred_apply]
  simp only [addScalar, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, add_comm]

theorem withScalar_preserving (odd : Bool) :
    MeasurePreserving withScalar (momenta odd) (volume.prod (scalarMeasure odd)) := by
  let ν := scalarMeasure odd
  let : SFinite ν := by
    cases odd
    · exact inferInstanceAs (SFinite (Measure.dirac (0 : Space3)))
    · exact inferInstanceAs (SFinite (volume : Measure Space3))
  exact (addScalar_preserving ν).comp (centred_preserving.prod (MeasurePreserving.id ν))

/-- In the polygon parametrization the centred read removes exactly
the common TT momentum and keeps the original scalar momentum. -/
theorem withScalar_coordinates (shape : Shape41 → Order) (scale : Row → ℝ) (a : Row)
    (closed : (∑ j, shape a.shape j) = 0) :
    withScalar (coordinates shape scale a) =
      ((a.momentum, fun j => scale a • rotate a.frame (shape a.shape j.castSucc)), a.scalar) := by
  have hsum : (∑ j, rotate a.frame (shape a.shape j)) = 0 := by
    ext i
    have hz (b : Axis) : (∑ j, shape a.shape j b) = 0 := by
      simpa only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply] using
        congrArg (fun v : Space3 => v b) closed
    simp only [rotate, WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hz, mul_zero, Finset.sum_const_zero]
  have hTT : ∑ j, legs (shape a.shape) a (scale a) j = a.momentum - a.scalar := by
    simp only [legs, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.smul_sum, hsum, smul_zero, add_zero, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  have hm : a.scalar + (a.momentum - a.scalar) = a.momentum := by abel
  simp only [withScalar_apply, coordinates, hTT, hm]
  simp only [legs, add_sub_cancel_left]

end QG.Scalar.Microscopic.PhysicalPolygonCentre
