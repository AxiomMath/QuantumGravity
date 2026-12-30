import QG.Scalar.Scattering.Collision.Generators.FullCollisionData

/-! Operator-norm bounds for selecting and truncating degrees on a fixed lab-energy band. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private collisionBandLinear collisionBandLinear_bound
  from QG.Scalar.Scattering.Collision.Generators.CollisionBandPerturbation

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

private theorem higherOrdinaryBlock_liftIntegrable_of_univ
    (h : CollisionLiftIntegrable p (higherOrdinaryBlock A c univ)) (S : Set ℕ) :
    CollisionLiftIntegrable p (higherOrdinaryBlock A c S) := by
  intro r s n hr hs u v β
  by_cases hS : r+s ∈ S
  · have he (k : Shell n) :
        spectatorColumn (x := x) (higherOrdinaryBlock A c S) r s n u v β k =
        spectatorColumn (x := x) (higherOrdinaryBlock A c univ) r s n u v β k := by
      funext z
      simp only [spectatorColumn, higherOrdinaryBlock, mem_univ, and_true, hS]
    simpa only [he] using h r s n hr hs u v β
  · have he (k : Shell n) :
        spectatorColumn (x := x) (higherOrdinaryBlock A c S) r s n u v β k = 0 := by
      funext z
      simp [spectatorColumn, higherOrdinaryBlock, hS, contraction]
    simp [he]

namespace OrdinaryBandReserve

theorem bandBound (h : OrdinaryBandReserve p A) (S : Set ℕ) (D : ℝ) :
    CollisionLiftBandBound p (higherOrdinaryBlock A c S) D
      (∑' d, ordinaryDegreeBudget (c.vertex * max D 0) 0 S d) := by
  intro u v hu hv
  exact higherOrdinaryBlock_collisionCoreElement_le p A
    (fun N w z => h S N (max D 0) w z (le_max_right _ _)) u v
    (boundedEnergy_mono (le_max_left _ _) hu) (boundedEnergy_mono (le_max_left _ _) hv)

private theorem countBound (h : OrdinaryBandReserve p A) (S : Set ℕ) :
    CollisionLiftCountBound p (higherOrdinaryBlock A c S) := by
  intro D
  let C := ∑' d, ordinaryDegreeBudget (c.vertex * max D 0) 0 S d
  have hC : 0 ≤ C := tsum_nonneg (ordinaryDegreeBudget_nonneg (mul_nonneg (vertex_pos c).le (le_max_right D 0)) _ _)
  refine ⟨C, hC, fun N u v hu hv _ => (h.bandBound S D u v hu hv).trans ?_⟩
  calc
    C * ‖u‖ * ‖v‖ = C * 1 * ‖u‖ * ‖v‖ := by rw [mul_one]
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (Nat.cast_nonneg N)

end OrdinaryBandReserve

namespace FullCollisionCoreBounds

variable (h : FullCollisionCoreBounds p A) (hreserve : OrdinaryBandReserve p A)

/-- The bounded full ordinary lift with only the selected degrees, on the same conserving measures. -/
def selectedOrdinaryBandOperator (S : Set ℕ) (D : ℝ) : Op x.H :=
  collisionBandOperator (symmetric_higherOrdinaryBlock A c S)
    (higherOrdinaryBlock_liftIntegrable_of_univ h.integrable_ordinary S) (hreserve.countBound S) D

theorem selectedOrdinaryBandOperator_selfAdjoint (S : Set ℕ) (D : ℝ) :
    IsSelfAdjoint (h.selectedOrdinaryBandOperator hreserve S D) :=
  collisionBandOperator_selfAdjoint _ _ _
    (tsum_nonneg (ordinaryDegreeBudget_nonneg (mul_nonneg (vertex_pos c).le (le_max_right D 0)) _ _)) (hreserve.bandBound S D)

theorem selectedOrdinaryBandOperator_norm_le (S : Set ℕ) {D : ℝ} (hD : 0 ≤ D) :
    ‖h.selectedOrdinaryBandOperator hreserve S D‖ ≤ ∑' d, ordinaryDegreeBudget (c.vertex * D) 0 S d := by
  unfold selectedOrdinaryBandOperator collisionBandOperator
  have hC : 0 ≤ ∑' d, ordinaryDegreeBudget (c.vertex * max D 0) 0 S d :=
    tsum_nonneg (ordinaryDegreeBudget_nonneg (mul_nonneg (vertex_pos c).le (le_max_right D 0)) _ _)
  simpa only [max_eq_left hD] using
    (LinearMap.opNorm_extendOfNorm_le (dense_collisionCore x).denseRange_val hC
      (collisionBandLinear_bound (symmetric_higherOrdinaryBlock A c S)
        (higherOrdinaryBlock_liftIntegrable_of_univ h.integrable_ordinary S)
        (hreserve.countBound S) hC (hreserve.bandBound S D)))

theorem selectedOrdinaryBandOperator_core_inner (S : Set ℕ) (D : ℝ)
    (u v : collisionCoreSubmodule x) :
    ⟪(v : x.H.E), h.selectedOrdinaryBandOperator hreserve S D u⟫_ℂ =
      collisionCoreElement p (higherOrdinaryBlock A c S) (energyCutCore D u) v := by
  unfold selectedOrdinaryBandOperator
  rw [collisionBandOperator_apply_core _ _ _
    (tsum_nonneg (ordinaryDegreeBudget_nonneg (mul_nonneg (vertex_pos c).le (le_max_right D 0)) _ _)) (hreserve.bandBound S D)]
  exact collisionLiftCoreOperator_inner _ _ _ _ _

/-- Degree truncation and its complement sum to the actual installed ordinary band operator. -/
theorem ordinaryBandOperator_eq_selected_add (S : Set ℕ) (D : ℝ) :
    h.ordinaryBandOperator D =
      h.selectedOrdinaryBandOperator hreserve S D + h.selectedOrdinaryBandOperator hreserve Sᶜ D := by
  apply DFunLike.coe_injective
  apply Continuous.ext_on (dense_collisionCore x)
    (h.ordinaryBandOperator D).continuous (ContinuousLinearMap.continuous _)
  intro u hu
  apply (dense_collisionCore x).denseRange_val.eq_of_inner_right ℂ
  intro v
  let w : collisionCoreSubmodule x := ⟨u, hu⟩
  let z : collisionCoreSubmodule x := ⟨v, v.property⟩
  change ⟪(z : x.H.E), h.ordinaryBandOperator D w⟫_ℂ =
    ⟪(z : x.H.E), h.selectedOrdinaryBandOperator hreserve S D w +
      h.selectedOrdinaryBandOperator hreserve Sᶜ D w⟫_ℂ
  rw [inner_add_right, h.selectedOrdinaryBandOperator_core_inner hreserve S D w z,
    h.selectedOrdinaryBandOperator_core_inner hreserve Sᶜ D w z, h.ordinaryBandOperator_core]
  rw [show ⟪(z : x.H.E), h.ordinaryCoreOperator (energyCutCore D w)⟫_ℂ =
      collisionCoreElement p (higherOrdinaryBlock A c univ) (energyCutCore D w) z
    from collisionLiftCoreOperator_inner _ _ _ _ _]
  rw [← collisionCoreElement_add_blocks (higherOrdinaryBlock_liftIntegrable_of_univ h.integrable_ordinary S)
    (higherOrdinaryBlock_liftIntegrable_of_univ h.integrable_ordinary Sᶜ)]
  congr 1
  funext r s
  by_cases hS : r + s ∈ S <;> by_cases hd : 5 ≤ r + s <;>
    simp [higherOrdinaryBlock, hS, hd, Pi.add_apply]

end FullCollisionCoreBounds

/-- On (0 ≤ U ≤ 1), a selected degree set carries any common lower
bound for its energy exponents. -/
theorem ordinaryDegreeBudget_tsum_le_rpow {U q : ℝ} (hU : U ∈ Icc 0 1) (hq : 0 ≤ q)
    (S : Set ℕ) (hS : ∀ d ∈ S, 5 ≤ d → q ≤ (d : ℝ)-2-1/4) :
    (∑' d, ordinaryDegreeBudget U 0 S d) ≤ U^q * ∑' d, ordinaryDegreeBudget 1 0 S d := by
  rw [← tsum_mul_left]
  refine (summable_ordinaryDegreeBudget hU.1 0 S).tsum_le_tsum ?_
    ((summable_ordinaryDegreeBudget zero_le_one 0 S).mul_left _)
  intro d
  unfold ordinaryDegreeBudget
  by_cases hd : 5 ≤ d ∧ d ∈ S
  · simp only [hd, zero_mul, Real.exp_zero, mul_one, Real.one_rpow]
    rw [mul_comm (U^q)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge' hU.1 hU.2 hq (hS d hd.2 hd.1)) (Real.exp_nonneg _)
  · simp [hd]

/-- Dropping ordinary degrees above (d+2) costs the band power
(d+3/4), using the actual bounded operator on the common energy band. -/
theorem FullCollisionCoreBounds.ordinaryBandOperator_truncation_error
    (h : FullCollisionCoreBounds p A) (hreserve : OrdinaryBandReserve p A) (d : ℕ)
    {D : ℝ} (hD : 0 ≤ D) (hU : c.vertex * D ≤ 1) :
    ‖h.ordinaryBandOperator D - h.selectedOrdinaryBandOperator hreserve (Iic (d+2)) D‖ ≤
      (c.vertex * D)^((d : ℝ)+3/4) * ∑' j, ordinaryDegreeBudget 1 0 (Ioi (d+2)) j := by
  rw [h.ordinaryBandOperator_eq_selected_add hreserve (Iic (d+2)) D, add_sub_cancel_left]
  rw [compl_Iic]
  refine (h.selectedOrdinaryBandOperator_norm_le hreserve (Ioi (d+2)) hD).trans
    (ordinaryDegreeBudget_tsum_le_rpow ⟨by positivity [vertex_pos c], hU⟩ (by positivity) _ ?_)
  intro j hj _
  have hj' : (d : ℝ) + 3 ≤ j := by
    exact_mod_cast (show d + 3 ≤ j from Nat.succ_le_of_lt hj)
  linarith

end QG.Scalar.Scattering
