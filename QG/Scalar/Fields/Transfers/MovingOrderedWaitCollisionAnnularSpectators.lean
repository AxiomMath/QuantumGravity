import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionSpectatorFibre

/-! Remove the unchanged legs within the active annulus before applying
the fixed-degree measured soft–hard collision. -/

noncomputable section
open MeasureTheory MeasureTheory.Measure Set

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering
open private trialLpReindex from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCarrier
open private trialLegSet_append_preimage from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionComplement
open private trialLpValueReindex from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegCarrier

private def collisionAnnularSpinSplit (s p b : ℕ) :
    Spins (s+p) × Spins b ≃ (Spins p × Spins b) × Spins s :=
  (((Equiv.piCongrLeft (fun _ : Fin (s+p) => Component) finSumFinEquiv).symm.trans
      (Equiv.sumPiEquivProdPi fun _ : Fin s ⊕ Fin p => Component)).prodCongr (Equiv.refl (Spins b))).trans
        ((Equiv.prodAssoc _ _ _).trans (Equiv.prodComm _ _))

/-- The measure of the retained annular leg list, with its physical spins. -/
def collisionAnnularMeasure (V : Set Space3) (s : ℕ) : Measure (Shell s × Spins s) :=
  (volume.restrict (trialLegSet V s)).prod count

private theorem collisionAnnularAppend_measure (hV : MeasurableSet V) (s p : ℕ) :
    MeasurePreserving (trialAnnularAppend s p)
      ((volume.restrict (trialLegSet V s)).prod (volume.restrict (trialLegSet V p)))
      (volume.restrict (trialLegSet V (s+p))) := by
  have hp : MeasurePreserving (trialAnnularAppend s p) volume volume := by
    convert fin_append_volume_preserving (V := Space3) s p using 1
    funext z
    exact trialAnnularAppend_apply s p z
  rw [Measure.prod_restrict, ← trialLegSet_append_preimage]
  exact hp.restrict_preimage (trialLegSet_measurable hV _)

private def collisionAnnularChart (s p b : ℕ) :
    (Shell s × Spins s) × (Shell p × Shell b) ≃ᵐ (Shell (s+p) × Shell b) × Spins s :=
  (MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.refl (Shell s)).prodCongr MeasurableEquiv.prodComm)).trans
    (MeasurableEquiv.prodAssoc.symm.trans
      ((MeasurableEquiv.prodAssoc.symm.prodCongr (MeasurableEquiv.refl (Spins s))).trans
        (((trialAnnularAppend s p).prodCongr (MeasurableEquiv.refl (Shell b))).prodCongr
          (MeasurableEquiv.refl (Spins s)))))

private theorem collisionAnnularChart_measure (hV : MeasurableSet V) (h r : ℝ) (s p b : ℕ) :
    MeasurePreserving (collisionAnnularChart s p b)
      ((collisionAnnularMeasure V s).prod (collisionActiveMeasure V h r p b))
      ((collisionActiveMeasure V h r (s+p) b).prod count) := by
  let μ : Measure (Shell s) := volume.restrict (trialLegSet V s)
  let ν : Measure (Shell p) := volume.restrict (trialLegSet V p)
  let ρ : Measure (Shell b) := volume.restrict (trialLegSet (movingOrderedWait_softBand h r)ᶜ b)
  let σ : Measure (Spins s) := count
  let _ : SFinite μ := inferInstanceAs (SFinite
    ((volume : Measure (Shell s)).restrict (trialLegSet V s)))
  let _ : SFinite ν := inferInstanceAs (SFinite
    ((volume : Measure (Shell p)).restrict (trialLegSet V p)))
  let _ : SFinite ρ := inferInstanceAs (SFinite
    ((volume : Measure (Shell b)).restrict (trialLegSet (movingOrderedWait_softBand h r)ᶜ b)))
  let _ : SFinite σ := inferInstanceAs (SFinite (count : Measure (Spins s)))
  change MeasurePreserving (collisionAnnularChart s p b) ((μ.prod σ).prod (ν.prod ρ))
    ((((volume : Measure (Shell (s+p))).restrict (trialLegSet V (s+p))).prod ρ).prod σ)
  have h₁ := measurePreserving_prodAssoc μ σ (ν.prod ρ)
  have h₂ : MeasurePreserving (Prod.map id Prod.swap) (μ.prod (σ.prod (ν.prod ρ)))
      (μ.prod ((ν.prod ρ).prod σ)) :=
    (MeasurePreserving.id μ).prod measurePreserving_swap
  have h₃ := (measurePreserving_prodAssoc μ (ν.prod ρ) σ).symm MeasurableEquiv.prodAssoc
  have h₄ := ((measurePreserving_prodAssoc μ ν ρ).symm MeasurableEquiv.prodAssoc).prod
    (MeasurePreserving.id σ)
  have h₅ := ((collisionAnnularAppend_measure hV s p).prod (MeasurePreserving.id ρ)).prod
    (MeasurePreserving.id σ)
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

/-- Disintegrate the full active annular list into unchanged annular
spectators and the fixed number of actual collision legs. -/
def movingOrderedWait_collisionAnnularFubini (hV : MeasurableSet V) (h r : ℝ) (s p b : ℕ) :
    CollisionActiveL2 V h r (s+p) b ≃ₗᵢ[ℂ]
      Lp (CollisionActiveL2 V h r p b) 2 (collisionAnnularMeasure V s) :=
  ((trialLpValueReindex _
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (collisionAnnularSpinSplit s p b))).trans
    ((trialSpinFlattenEquiv _).trans
      (trialLpReindex (collisionAnnularChart s p b)
        (collisionAnnularChart_measure hV h r s p b)))).trans
      (QG.Scalar.Records.RotorFubini.productFubini _ _)

def movingOrderedWait_collisionAnnularLift {h r : ℝ} {p q a b : ℕ}
    (hV : MeasurableSet V)
    (T : CollisionActiveL2 V h r p a →L[ℂ] CollisionActiveL2 V h r q b) (s : ℕ) :
    CollisionActiveL2 V h r (s+p) a →L[ℂ] CollisionActiveL2 V h r (s+q) b :=
  (movingOrderedWait_collisionAnnularFubini hV h r s q b).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((T.compLpL 2 _).comp
      (movingOrderedWait_collisionAnnularFubini hV h r s p a).toLinearIsometry.toContinuousLinearMap)

theorem movingOrderedWait_collisionAnnularLift_norm {h r : ℝ} {p q a b : ℕ}
    (hV : MeasurableSet V)
    (T : CollisionActiveL2 V h r p a →L[ℂ] CollisionActiveL2 V h r q b) (s : ℕ) :
    ‖movingOrderedWait_collisionAnnularLift hV T s‖ ≤ ‖T‖ := by
  let J := movingOrderedWait_collisionAnnularFubini hV h r s p a
  let K := movingOrderedWait_collisionAnnularFubini hV h r s q b
  let S := T.compLpL 2 (collisionAnnularMeasure V s)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  change ‖K.symm (S (J u))‖ ≤ ‖T‖ * ‖u‖
  rw [K.symm.norm_map, ← J.norm_map u]
  exact (S.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (T.norm_compLpL_le (p := 2) (μ := collisionAnnularMeasure V s))
      (norm_nonneg _))

variable {H : Hilbert} {h₀ : ℝ} (F : Fock H h₀) (hV : MeasurableSet V)
  {h r : ℝ} (hSoft : V ⊆ movingOrderedWait_softBand h r) {B : ℝ}

/-- The physical occupation sum for a single fixed-degree measured
coefficient. Its norm uses only the two active blocks and the dyadic
annular cap. It is uniform in both unchanged soft occupations. -/
def movingOrderedWait_collisionOfActiveRow (o i b a l : ℕ)
    (T : CollisionActiveL2 V h r i (l+a) →L[ℂ] CollisionActiveL2 V h r o (l+b))
    (hr : 1 ≤ r) (hB : 0 ≤ B) : Op H :=
  movingOrderedWait_collisionCartesianSum F hV hSoft o i b a l hr hB (norm_nonneg T)
    (fun s d => movingOrderedWait_collisionInactiveLift (movingOrderedWait_collisionAnnularLift hV T s) d)
    (fun s d => (movingOrderedWait_collisionInactiveLift_norm _ d).trans
      (movingOrderedWait_collisionAnnularLift_norm hV T s))

theorem movingOrderedWait_collisionOfActiveRow_norm (o i b a l : ℕ)
    (T : CollisionActiveL2 V h r i (l+a) →L[ℂ] CollisionActiveL2 V h r o (l+b))
    (hr : 1 ≤ r) (hB : 0 ≤ B) :
    ‖movingOrderedWait_collisionOfActiveRow F hV hSoft o i b a l T hr hB‖ ≤
      trialAnnularRowPrice B o i ‖T‖ :=
  movingOrderedWait_collisionCartesianSum_norm F hV hSoft o i b a l hr hB (norm_nonneg T) _ _

end QG.Scalar.Fields
