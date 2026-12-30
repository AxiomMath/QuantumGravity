import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionMomentumCharts
import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionFibreTransfer

/-! Spatial conservation through the active restriction and both
spectator identity factors of the physical mixed collision. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Removal
open QG.Scalar.Binding.BindingSourceFubini (indicatorL2 indicatorL2_ae)
open private collisionActiveChart_smul from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionPhaseCharts
open private collisionIndicator_smul collisionActiveMomentum collisionActiveMomentum_measurable
  collisionActiveMomentumCut collisionMomentum_append collisionCartesianMomentumCut
  collisionTranslateSet_measurable collisionAnnularFubini_momentum collisionSpectatorFubini_momentum
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionMomentumCharts
open private collisionActiveRestriction from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionActiveCompression
open private hardMomentumEvent hardMomentumEvent_measurable
  from QG.Scalar.Fields.Transfers.MovingHardSpectatorConservation
open private collisionAnnularLift_fibre from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionFibreTransfer

private theorem collisionIndicator_symmetric {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {S : Set X} (hS : MeasurableSet S)
    (u v : Lp E 2 μ) :
    ⟪indicatorL2 hS u, v⟫_ℂ = ⟪u, indicatorL2 hS v⟫_ℂ := by
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [indicatorL2_ae hS u, indicatorL2_ae hS v] with z hu hv
  rw [hu, hv]
  by_cases hz : z ∈ S <;> simp [hz]

private theorem collisionAdjoint_intertwines {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (A : E →L[ℂ] G) (P : E → E) (Q : G → G)
    (hP : ∀ u v, ⟪P u, v⟫_ℂ = ⟪u, P v⟫_ℂ)
    (hQ : ∀ u v, ⟪Q u, v⟫_ℂ = ⟪u, Q v⟫_ℂ)
    (hA : ∀ u, A (P u) = Q (A u)) (v : G) :
    A.adjoint (Q v) = P (A.adjoint v) := by
  apply ext_inner_left ℂ
  intro u
  rw [A.adjoint_inner_right, ← hQ, ← hA, ← A.adjoint_inner_right, hP]

variable {c : Constants} {V : Set Space3} (hV : MeasurableSet V) {h r : ℝ}

set_option maxHeartbeats 1000000 in
private theorem collisionActiveRestriction_momentum {S : Set Space3} (hS : MeasurableSet S)
    (p b : ℕ) (v : Lp ℂ 2 (dm (p+b))) :
    collisionActiveRestriction hV h r p b (hardMomentumCut hS c.hbar (p+b) v) =
      collisionActiveMomentumCut c hS (collisionActiveRestriction hV h r p b v) := by
  let J := movingOrderedWait_collisionActiveChart hV h r p b
  let D := movingOrderedWait_collisionActiveEvent V h r p b
  let R := LpToLpRestrictCLM _ ℂ ℂ (dm (p+b)) 2 D
  let P := hardMomentumCut hS c.hbar (p+b)
  let u := J.symm (R v)
  let E := (collisionActiveMomentum c : Shell p × Shell b → Space3) ⁻¹' S
  let φ := E.indicator (fun _ => (1 : ℂ))
  have hu : ∀ᵐ z ∂collisionActiveMeasure V h r p b,
      collisionActiveMomentumCut c hS u z = φ z • u z :=
    (indicatorL2_ae (hS.preimage (collisionActiveMomentum_measurable c _ _)) u).mono
      fun z hz => hz.trans (collisionIndicator_smul E u z)
  have hJ := collisionActiveChart_smul hV h r p b (collisionActiveMomentumCut c hS u) u φ hu
  change J.symm (R (P v)) = collisionActiveMomentumCut c hS u
  apply J.injective
  rw [J.apply_symm_apply]
  apply Lp.ext
  have hp := (hardModeCut_ae (hardMomentumEvent_measurable hS c.hbar (p+b)) v).filter_mono
    (ae_mono (Measure.restrict_le_self (s := D)))
  filter_upwards [LpToLpRestrictCLM_coeFn ℂ D (P v), LpToLpRestrictCLM_coeFn ℂ D v, hp, hJ]
    with z h₁ h₂ h₃ h₄
  change R (P v) z = P v z at h₁
  change R v z = v z at h₂
  change P v z = _ at h₃
  change J (collisionActiveMomentumCut c hS u) z = φ ((trialAnnularAppend p b).symm z.1) • J u z at h₄
  have hJu : J u = R v := J.apply_symm_apply _
  rw [h₁, h₃, h₄, hJu, h₂, collisionIndicator_smul]
  have he := collisionMomentum_append c ((trialAnnularAppend p b).symm z.1)
  rw [(trialAnnularAppend p b).apply_symm_apply] at he
  have hE : (trialAnnularAppend p b).symm z.1 ∈ E ↔ z ∈ hardMomentumEvent c.hbar (p+b) S := by
    change collisionActiveMomentum c ((trialAnnularAppend p b).symm z.1) ∈ S ↔ (freeTotal c.hbar z.1).2 ∈ S
    rw [he]
  congr 1
  by_cases hz : z ∈ hardMomentumEvent c.hbar (p+b) S <;> simp [φ, hE, hz]

private theorem collisionActiveRestrictAdjoint_momentum {S : Set Space3} (hS : MeasurableSet S)
    (p b : ℕ) (u : CollisionActiveL2 V h r p b) :
    (collisionActiveRestriction hV h r p b).adjoint (collisionActiveMomentumCut c hS u) =
      hardMomentumCut hS c.hbar (p+b) ((collisionActiveRestriction hV h r p b).adjoint u) := by
  apply collisionAdjoint_intertwines
  · exact fun u v => (hardModeCut_selfAdjoint (hardMomentumEvent_measurable hS c.hbar (p+b))).isSymmetric u v
  · exact collisionIndicator_symmetric (hS.preimage (collisionActiveMomentum_measurable c p b))
  · exact collisionActiveRestriction_momentum hV hS p b

private theorem collisionActiveCompress_momentum {p q a b : ℕ}
    (T : Lp ℂ 2 (dm (p+a)) →L[ℂ] Lp ℂ 2 (dm (q+b)))
    (hT : ∀ {S : Set Space3} (hS : MeasurableSet S) u,
      T (hardMomentumCut hS c.hbar (p+a) u) = hardMomentumCut hS c.hbar (q+b) (T u))
    {S : Set Space3} (hS : MeasurableSet S) (u : CollisionActiveL2 V h r p a) :
    movingOrderedWait_collisionActiveCompress hV h r T (collisionActiveMomentumCut c hS u) =
      collisionActiveMomentumCut c hS (movingOrderedWait_collisionActiveCompress hV h r T u) := by
  simp only [movingOrderedWait_collisionActiveCompress, ContinuousLinearMap.comp_apply,
    collisionActiveRestrictAdjoint_momentum hV hS, hT hS, collisionActiveRestriction_momentum hV hS]

private theorem collisionAnnularLift_momentum {p q a b : ℕ}
    (T : CollisionActiveL2 V h r p a →L[ℂ] CollisionActiveL2 V h r q b)
    (hT : ∀ {S : Set Space3} (hS : MeasurableSet S) u,
      T (collisionActiveMomentumCut c hS u) = collisionActiveMomentumCut c hS (T u))
    (s : ℕ) {S : Set Space3} (hS : MeasurableSet S) (u : CollisionActiveL2 V h r (s+p) a) :
    movingOrderedWait_collisionAnnularLift hV T s (collisionActiveMomentumCut c hS u) =
      collisionActiveMomentumCut c hS (movingOrderedWait_collisionAnnularLift hV T s u) := by
  apply (movingOrderedWait_collisionAnnularFubini hV h r s q b).injective
  apply Lp.ext
  filter_upwards [collisionAnnularLift_fibre hV T s (collisionActiveMomentumCut c hS u),
    collisionAnnularLift_fibre hV T s u, collisionAnnularFubini_momentum hV hS s p a u,
    collisionAnnularFubini_momentum hV hS s q b (movingOrderedWait_collisionAnnularLift hV T s u)]
    with z h₁ h₂ h₃ h₄
  rw [h₁, h₄, h₃, h₂, hT (collisionTranslateSet_measurable hS (freeTotal c.hbar z.1).2)]

private theorem collisionInactiveLift_momentum {p q a b : ℕ}
    (T : CollisionActiveL2 V h r p a →L[ℂ] CollisionActiveL2 V h r q b)
    (hT : ∀ {S : Set Space3} (hS : MeasurableSet S) u,
      T (collisionActiveMomentumCut c hS u) = collisionActiveMomentumCut c hS (T u))
    (d : ℕ) {S : Set Space3} (hS : MeasurableSet S) (u : CollisionCartesianL2 V h r p a d) :
    movingOrderedWait_collisionInactiveLift T d (collisionCartesianMomentumCut c hS u) =
      collisionCartesianMomentumCut c hS (movingOrderedWait_collisionInactiveLift T d u) := by
  apply (movingOrderedWait_collisionSpectatorFubini V h r q b d).injective
  apply Lp.ext
  filter_upwards [movingOrderedWait_collisionInactiveLift_fibre T d (collisionCartesianMomentumCut c hS u),
    movingOrderedWait_collisionInactiveLift_fibre T d u, collisionSpectatorFubini_momentum hS p a d u,
    collisionSpectatorFubini_momentum hS q b d (movingOrderedWait_collisionInactiveLift T d u)] with z h₁ h₂ h₃ h₄
  rw [h₁, h₄, h₃, h₂, hT (collisionTranslateSet_measurable hS (freeTotal c.hbar z.1).2)]

end QG.Scalar.Fields
