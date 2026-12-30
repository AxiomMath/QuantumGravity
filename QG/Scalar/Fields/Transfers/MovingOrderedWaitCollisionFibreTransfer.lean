import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionEnergyCharts

/-! Both unchanged soft lists cancel in the upper transfer width
of the measured interaction. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Scattering
open private HardEnergySupported hardEnergyCut hardEnergyEvent hardEnergyEvent_measurable
  hardEnergyCut_supported from QG.Scalar.Fields.Transfers.MovingHardSpectatorEnergyTransfer
open private collisionEnergySupported collisionActiveEnergy collisionCartesianEnergy
  collisionActiveChart_support_iff collisionAnnularFubini_support_iff collisionSpectatorFubini_support_iff
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionEnergyCharts
open private collisionActiveRestriction from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionActiveCompression

variable {c : Constants} {V : Set Space3} (hV : MeasurableSet V) {h r : ℝ}

private theorem collisionActiveRestriction_support (p b : ℕ) (D : ℝ)
    (u : Lp ℂ 2 (dm (p+b))) (hu : HardEnergySupported c.hbar D u) :
    collisionEnergySupported (collisionActiveEnergy c) D (collisionActiveRestriction hV h r p b u) := by
  let J := movingOrderedWait_collisionActiveChart hV h r p b
  let S := movingOrderedWait_collisionActiveEvent V h r p b
  let R := LpToLpRestrictCLM _ ℂ ℂ (dm (p+b)) 2 S
  apply (collisionActiveChart_support_iff (c := c) hV p b D _).mpr
  change collisionEnergySupported _ D (J (J.symm (R u)))
  rw [J.apply_symm_apply]
  filter_upwards [LpToLpRestrictCLM_coeFn ℂ S u,
    hu.filter_mono (ae_mono (Measure.restrict_le_self (s := S)))] with z hz hzero he
  exact hz.trans (hzero he)

set_option maxHeartbeats 750000 in
private theorem collisionActiveRestriction_adjoint_support (p b : ℕ) (D : ℝ)
    (u : CollisionActiveL2 V h r p b) (hu : collisionEnergySupported (collisionActiveEnergy c) D u) :
    HardEnergySupported c.hbar D ((collisionActiveRestriction hV h r p b).adjoint u) := by
  let J := movingOrderedWait_collisionActiveChart hV h r p b
  let S := movingOrderedWait_collisionActiveEvent V h r p b
  let R := LpToLpRestrictCLM _ ℂ ℂ (dm (p+b)) 2 S
  let C := hardEnergyCut (B := Iic D) measurableSet_Iic c.hbar (p+b)
  have hC : C.adjoint = C := (hardModeCut_selfAdjoint (hardEnergyEvent_measurable
    (B := Iic D) measurableSet_Iic c.hbar (p+b))).adjoint_eq
  have hU := (collisionActiveChart_support_iff (c := c) hV p b D u).mp hu
  have hh : C (R.adjoint (J u)) = R.adjoint (J u) := by
    apply ext_inner_left ℂ
    intro w
    calc
      ⟪w, C (R.adjoint (J u))⟫_ℂ = ⟪C w, R.adjoint (J u)⟫_ℂ := by
        simpa only [hC] using C.adjoint_inner_right w (R.adjoint (J u))
      _ = ⟪R (C w), J u⟫_ℂ := R.adjoint_inner_right _ _
      _ = ⟪R w, J u⟫_ℂ := by
        simp only [L2.inner_def]
        apply integral_congr_ae
        have hc := (hardModeCut_ae (hardEnergyEvent_measurable (B := Iic D) measurableSet_Iic
          c.hbar (p+b)) w).filter_mono (ae_mono (Measure.restrict_le_self (s := S)))
        filter_upwards [LpToLpRestrictCLM_coeFn ℂ S (C w), LpToLpRestrictCLM_coeFn ℂ S w, hc, hU]
          with z h₁ h₂ h₃ h₄
        change R (C w) z = C w z at h₁
        change R w z = w z at h₂
        change C w z = _ at h₃
        by_cases hz : (freeTotal c.hbar z.1).1 ≤ D
        · rw [h₁, h₂, h₃, indicator_of_mem (show z ∈ hardEnergyEvent c.hbar (p+b) (Iic D) from hz)]
        · rw [h₄ (lt_of_not_ge hz), inner_zero_right, inner_zero_right]
      _ = ⟪w, R.adjoint (J u)⟫_ℂ := (R.adjoint_inner_right _ _).symm
  have hS := hardEnergyCut_supported c.hbar D (R.adjoint (J u))
  change HardEnergySupported c.hbar D (C (R.adjoint (J u))) at hS
  rw [hh] at hS
  change HardEnergySupported c.hbar D
    ((J.symm.toLinearIsometry.toContinuousLinearMap.comp R).adjoint u)
  have hJ : J.symm.toLinearIsometry.toContinuousLinearMap.adjoint =
      J.toLinearIsometry.toContinuousLinearMap := J.symm.adjoint_eq_symm
  rw [ContinuousLinearMap.adjoint_comp, hJ]
  exact hS

private theorem collisionActiveCompress_transfer {p q a b : ℕ} {w : ℝ}
    (T : Lp ℂ 2 (dm (p+a)) →L[ℂ] Lp ℂ 2 (dm (q+b)))
    (hT : ∀ D u, HardEnergySupported c.hbar D u → HardEnergySupported c.hbar (D+w) (T u))
    (D : ℝ) (u : CollisionActiveL2 V h r p a) (hu : collisionEnergySupported (collisionActiveEnergy c) D u) :
    collisionEnergySupported (collisionActiveEnergy c) (D+w)
      (movingOrderedWait_collisionActiveCompress hV h r T u) :=
  collisionActiveRestriction_support hV q b _ _
    (hT D _ (collisionActiveRestriction_adjoint_support hV p a D u hu))

private theorem collisionAnnularLift_fibre {p q a b : ℕ}
    (T : CollisionActiveL2 V h r p a →L[ℂ] CollisionActiveL2 V h r q b)
    (s : ℕ) (u : CollisionActiveL2 V h r (s+p) a) :
    ∀ᵐ z ∂collisionAnnularMeasure V s,
      movingOrderedWait_collisionAnnularFubini hV h r s q b
        (movingOrderedWait_collisionAnnularLift hV T s u) z =
      T (movingOrderedWait_collisionAnnularFubini hV h r s p a u z) := by
  let J := movingOrderedWait_collisionAnnularFubini hV h r s p a
  let K := movingOrderedWait_collisionAnnularFubini hV h r s q b
  let S := T.compLpL 2 (collisionAnnularMeasure V s)
  change ∀ᵐ z ∂collisionAnnularMeasure V s, K (K.symm (S (J u))) z = T (J u z)
  rw [K.apply_symm_apply]
  exact T.coeFn_compLpL (J u)

private theorem collisionAnnularLift_transfer {p q a b : ℕ} {w : ℝ}
    (T : CollisionActiveL2 V h r p a →L[ℂ] CollisionActiveL2 V h r q b)
    (hT : ∀ D u, collisionEnergySupported (collisionActiveEnergy c) D u →
      collisionEnergySupported (collisionActiveEnergy c) (D+w) (T u))
    (s : ℕ) (D : ℝ) (u : CollisionActiveL2 V h r (s+p) a)
    (hu : collisionEnergySupported (collisionActiveEnergy c) D u) :
    collisionEnergySupported (collisionActiveEnergy c) (D+w)
      (movingOrderedWait_collisionAnnularLift hV T s u) := by
  have h := (collisionAnnularFubini_support_iff (c := c) hV s p a D u).mp hu
  apply (collisionAnnularFubini_support_iff (c := c) hV s q b (D+w) _).mpr
  filter_upwards [h, collisionAnnularLift_fibre hV T s u] with z hz ht
  rw [ht, show D+w-(freeTotal c.hbar z.1).1 = D-(freeTotal c.hbar z.1).1+w by ring]
  exact hT _ _ hz

private theorem collisionInactiveLift_transfer {p q a b : ℕ} {w : ℝ}
    (T : CollisionActiveL2 V h r p a →L[ℂ] CollisionActiveL2 V h r q b)
    (hT : ∀ D u, collisionEnergySupported (collisionActiveEnergy c) D u →
      collisionEnergySupported (collisionActiveEnergy c) (D+w) (T u))
    (d : ℕ) (D : ℝ) (u : CollisionCartesianL2 V h r p a d)
    (hu : collisionEnergySupported (collisionCartesianEnergy c) D u) :
    collisionEnergySupported (collisionCartesianEnergy c) (D+w)
      (movingOrderedWait_collisionInactiveLift T d u) := by
  have h := (collisionSpectatorFubini_support_iff (c := c) p a d D u).mp hu
  apply (collisionSpectatorFubini_support_iff (c := c) q b d (D+w) _).mpr
  filter_upwards [h, movingOrderedWait_collisionInactiveLift_fibre T d u] with z hz ht
  rw [ht, show D+w-(freeTotal c.hbar z.1).1 = D-(freeTotal c.hbar z.1).1+w by ring]
  exact hT _ _ hz

end QG.Scalar.Fields
