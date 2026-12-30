import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionCartesianSum
import QG.Scalar.BlackHoles.Records.Outgoing.RotorFubini
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegCarrier
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCarrier

/-! The inactive soft momenta and their spin label are a literal product
spectator in the separated hard collision. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering
open private trialLpReindex from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCarrier
open private trialLpValueReindex from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegCarrier

private def collisionSpinSplit (p b d : ℕ) :
    Spins p × Spins (b+d) ≃ (Spins p × Spins b) × Spins d :=
  ((Equiv.refl (Spins p)).prodCongr
    ((Equiv.piCongrLeft (fun _ : Fin (b+d) => Component) finSumFinEquiv).symm.trans
      (Equiv.sumPiEquivProdPi fun _ : Fin b ⊕ Fin d => Component))).trans
    (Equiv.prodAssoc _ _ _).symm

private def collisionSpinLp (V : Set Space3) (h r : ℝ) (p b d : ℕ) :
    CollisionCartesianL2 V h r p b d ≃ₗᵢ[ℂ]
      Lp (EuclideanSpace ℂ ((Spins p × Spins b) × Spins d)) 2
        (movingOrderedWait_collisionCartesianMeasure V h r p b d) :=
  trialLpValueReindex _ (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (collisionSpinSplit p b d))

/-- The active soft coordinates and the full hard list keep their
original physical product measure. -/
def collisionActiveMeasure (V : Set Space3) (h r : ℝ) (p b : ℕ) :
    Measure (Shell p × Shell b) :=
  (volume.restrict (trialLegSet V p)).prod
    (volume.restrict (trialLegSet (movingOrderedWait_softBand h r)ᶜ b))

/-- The inactive soft coordinates have their original restricted
Lebesgue measure and counting spin measure. -/
def collisionInactiveMeasure (V : Set Space3) (h r : ℝ) (d : ℕ) :
    Measure (Shell d × Spins d) :=
  (volume.restrict (trialLegSet (movingOrderedWait_softBand h r \ V) d)).prod count

abbrev CollisionActiveL2 (V : Set Space3) (h r : ℝ) (p b : ℕ) :=
  Lp (EuclideanSpace ℂ (Spins p × Spins b)) 2 (collisionActiveMeasure V h r p b)

private def collisionSpectatorChart (p b d : ℕ) : (Shell d × Spins d) × (Shell p × Shell b) ≃ᵐ
    (Shell p × (Shell b × Shell d)) × Spins d :=
  MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.prodAssoc.symm.trans
      (MeasurableEquiv.prodAssoc.prodCongr (MeasurableEquiv.refl (Spins d))))

private theorem collisionSpectatorChart_measure (V : Set Space3) (h r : ℝ) (p b d : ℕ) :
    MeasurePreserving (collisionSpectatorChart p b d)
      ((collisionInactiveMeasure V h r d).prod (collisionActiveMeasure V h r p b))
      ((movingOrderedWait_collisionCartesianMeasure V h r p b d).prod count) := by
  let μ : Measure (Shell p) := volume.restrict (trialLegSet V p)
  let ν : Measure (Shell b) := volume.restrict (trialLegSet (movingOrderedWait_softBand h r)ᶜ b)
  let ρ : Measure (Shell d) := volume.restrict (trialLegSet (movingOrderedWait_softBand h r \ V) d)
  let σ : Measure (Spins d) := count
  let _ : SFinite μ := inferInstanceAs (SFinite
    ((volume : Measure (Shell p)).restrict (trialLegSet V p)))
  let _ : SFinite ν := inferInstanceAs (SFinite
    ((volume : Measure (Shell b)).restrict (trialLegSet (movingOrderedWait_softBand h r)ᶜ b)))
  let _ : SFinite ρ := inferInstanceAs (SFinite
    ((volume : Measure (Shell d)).restrict (trialLegSet (movingOrderedWait_softBand h r \ V) d)))
  let _ : SFinite σ := inferInstanceAs (SFinite (count : Measure (Spins d)))
  change MeasurePreserving (collisionSpectatorChart p b d)
    ((ρ.prod σ).prod (μ.prod ν)) ((μ.prod (ν.prod ρ)).prod σ)
  exact (((measurePreserving_prodAssoc μ ν ρ).prod (MeasurePreserving.id σ)).comp
    ((measurePreserving_prodAssoc (μ.prod ν) ρ σ).symm MeasurableEquiv.prodAssoc)).comp
      measurePreserving_swap

private instance collisionActiveMeasure_sFinite (V : Set Space3) (h r : ℝ) (p b : ℕ) :
    SFinite (collisionActiveMeasure V h r p b) := by
  unfold collisionActiveMeasure
  infer_instance

private instance collisionActiveMeasure_isSeparable (V : Set Space3) (h r : ℝ) (p b : ℕ) :
    IsSeparable (collisionActiveMeasure V h r p b) := by
  let _ : MeasurableSpace.CountablyGenerated (Shell p × Shell b) := BorelSpace.countablyGenerated
  infer_instance

/-- The exact Fubini chart for an inactive soft list in the collision. -/
def movingOrderedWait_collisionSpectatorFubini (V : Set Space3) (h r : ℝ) (p b d : ℕ) :
    CollisionCartesianL2 V h r p b d ≃ₗᵢ[ℂ]
      Lp (CollisionActiveL2 V h r p b) 2 (collisionInactiveMeasure V h r d) :=
  ((collisionSpinLp V h r p b d).trans
    ((trialSpinFlattenEquiv _).trans
      (trialLpReindex (collisionSpectatorChart p b d)
        (collisionSpectatorChart_measure V h r p b d)))).trans
      (QG.Scalar.Records.RotorFubini.productFubini _ _)

/-- The same measured operator in every inactive soft fibre. -/
def movingOrderedWait_collisionInactiveLift {V : Set Space3} {h r : ℝ} {p q a b : ℕ}
    (T : CollisionActiveL2 V h r p a →L[ℂ] CollisionActiveL2 V h r q b) (d : ℕ) :
    CollisionCartesianL2 V h r p a d →L[ℂ] CollisionCartesianL2 V h r q b d :=
  (movingOrderedWait_collisionSpectatorFubini V h r q b d).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((T.compLpL 2 _).comp
      (movingOrderedWait_collisionSpectatorFubini V h r p a d).toLinearIsometry.toContinuousLinearMap)

theorem movingOrderedWait_collisionInactiveLift_norm {V : Set Space3} {h r : ℝ} {p q a b : ℕ}
    (T : CollisionActiveL2 V h r p a →L[ℂ] CollisionActiveL2 V h r q b) (d : ℕ) :
    ‖movingOrderedWait_collisionInactiveLift T d‖ ≤ ‖T‖ := by
  let J := movingOrderedWait_collisionSpectatorFubini V h r p a d
  let K := movingOrderedWait_collisionSpectatorFubini V h r q b d
  let S := T.compLpL 2 (collisionInactiveMeasure V h r d)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  change ‖K.symm (S (J u))‖ ≤ ‖T‖ * ‖u‖
  rw [K.symm.norm_map, ← J.norm_map u]
  exact (S.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (T.norm_compLpL_le (p := 2) (μ := collisionInactiveMeasure V h r d))
      (norm_nonneg _))

theorem movingOrderedWait_collisionInactiveLift_fibre {V : Set Space3} {h r : ℝ} {p q a b : ℕ}
    (T : CollisionActiveL2 V h r p a →L[ℂ] CollisionActiveL2 V h r q b) (d : ℕ)
    (u : CollisionCartesianL2 V h r p a d) :
    ∀ᵐ z ∂collisionInactiveMeasure V h r d,
      movingOrderedWait_collisionSpectatorFubini V h r q b d
        (movingOrderedWait_collisionInactiveLift T d u) z =
      T (movingOrderedWait_collisionSpectatorFubini V h r p a d u z) := by
  let J := movingOrderedWait_collisionSpectatorFubini V h r p a d
  let K := movingOrderedWait_collisionSpectatorFubini V h r q b d
  let S := T.compLpL 2 (collisionInactiveMeasure V h r d)
  change ∀ᵐ z ∂collisionInactiveMeasure V h r d, K (K.symm (S (J u))) z = T (J u z)
  rw [K.apply_symm_apply]
  exact T.coeFn_compLpL (J u)

end QG.Scalar.Fields
