import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSignedSlots
import QG.Scalar.Scattering.Collision.Occupation.OccupationFibreIntegral

/-! The product measure on the two quadratic pairs and the signed Taylor slots. -/

noncomputable section
open MeasureTheory MeasureTheory.Measure

namespace QG.Scalar.Scattering
open ScalarModel

private def crossProduct {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] : (A × B) × (C × D) ≃ᵐ (A × C) × (B × D) :=
  MeasurableEquiv.prodAssoc.trans <|
    ((MeasurableEquiv.refl A).prodCongr
      (MeasurableEquiv.prodAssoc.symm.trans
        ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl D)).trans
          MeasurableEquiv.prodAssoc))).trans MeasurableEquiv.prodAssoc.symm

private theorem crossProduct_preserving {A B C D : Type*} [MeasureSpace A] [MeasureSpace B]
    [MeasureSpace C] [MeasureSpace D] [SFinite (volume : Measure A)] [SFinite (volume : Measure B)]
    [SFinite (volume : Measure C)] [SFinite (volume : Measure D)] :
    MeasurePreserving (crossProduct (A := A) (B := B) (C := C) (D := D)) volume volume := by
  let μ : Measure A := volume
  let ν : Measure B := volume
  let ρ : Measure C := volume
  let σ : Measure D := volume
  have hsw : MeasurePreserving (MeasurableEquiv.prodComm (α := B) (β := C))
      (ν.prod ρ) (ρ.prod ν) := measurePreserving_swap
  exact ((measurePreserving_prodAssoc μ ρ (ν.prod σ)).symm MeasurableEquiv.prodAssoc).comp <|
    ((MeasurePreserving.id μ).prod
      ((measurePreserving_prodAssoc ρ ν σ).comp ((hsw.prod (MeasurePreserving.id σ)).comp
        ((measurePreserving_prodAssoc ν ρ σ).symm MeasurableEquiv.prodAssoc)))).comp
      (measurePreserving_prodAssoc μ ν (ρ.prod σ))

private abbrev SpatialPair := Space3 × Space3

private def firstTwoSlots (r : ℕ) : Shell (r+2) ≃ᵐ Space3 × (Space3 × Shell r) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r+2) => Space3) 0).trans
    ((MeasurableEquiv.refl Space3).prodCongr
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r+1) => Space3) 0))

private theorem firstTwoSlots_preserving (r : ℕ) :
    MeasurePreserving (firstTwoSlots r) volume volume :=
  ((MeasurePreserving.id (volume : Measure Space3)).prod
    (volume_preserving_piFinSuccAbove (fun _ : Fin (r+1) => Space3) 0)).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin (r+2) => Space3) 0)

/-- The two quadratic pairs come first, followed by the Taylor columns
in their original signed order. This is a permutation of Cartesian legs. -/
private def trialSquaredSlots {n : ℕ} (ε : Fin n → Bool) :
    Shell (Fintype.card (TrialNegativeSlots ε)+2) ×
      Shell (Fintype.card (TrialPositiveSlots ε)+2) ≃ᵐ SpatialPair × (SpatialPair × Shell n) :=
  ((firstTwoSlots _).prodCongr (firstTwoSlots _)).trans <|
    crossProduct.trans <|
      (MeasurableEquiv.refl SpatialPair).prodCongr <|
        crossProduct.trans <|
          (MeasurableEquiv.refl SpatialPair).prodCongr <|
            (MeasurableEquiv.sumPiEquivProdPi (fun _ => Space3)).symm.trans
              (MeasurableEquiv.piCongrLeft (fun _ => Space3) (trialSignedSlots ε))

private theorem trialSquaredSlots_preserving {n : ℕ} (ε : Fin n → Bool) :
    MeasurePreserving (trialSquaredSlots ε) volume volume := by
  have : SFinite (volume : Measure (Shell n)) := inferInstanceAs (SFinite (volume : Measure (Fin n → Space3)))
  have : SFinite (volume : Measure (Shell (Fintype.card (TrialNegativeSlots ε)))) := inferInstanceAs (SFinite (volume : Measure (Fin _ → Space3)))
  have : SFinite (volume : Measure (Shell (Fintype.card (TrialPositiveSlots ε)))) := inferInstanceAs (SFinite (volume : Measure (Fin _ → Space3)))
  exact ((MeasurePreserving.id (volume : Measure SpatialPair)).prod
    (((MeasurePreserving.id (volume : Measure SpatialPair)).prod
      ((volume_measurePreserving_piCongrLeft (fun _ => Space3) (trialSignedSlots ε)).comp
        (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ => Space3)))).comp
      crossProduct_preserving)).comp
    (crossProduct_preserving.comp ((firstTwoSlots_preserving _).prod (firstTwoSlots_preserving _)))

private theorem trialSquaredSlots_apply {n : ℕ} (ε : Fin n → Bool)
    (u : Shell (Fintype.card (TrialNegativeSlots ε)+2))
    (v : Shell (Fintype.card (TrialPositiveSlots ε)+2)) :
    trialSquaredSlots ε (u,v) = ((u 0,v 0),((u 1,v 1),trialSignedTail ε u v)) := by
  change ((u 0,v 0),((u 1,v 1), _)) = _
  congr 2
  funext i
  obtain ⟨j, rfl⟩ := (trialSignedSlots ε).surjective i
  change MeasurableEquiv.piCongrLeft (fun _ => Space3) (trialSignedSlots ε)
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ => Space3)).symm
      (fun j => u j.succ.succ, fun j => v j.succ.succ)) (trialSignedSlots ε j) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  unfold trialSignedTail
  rw [Equiv.symm_apply_apply]
  cases j <;> rfl

/-- The two quadratic pair integrals and the signed Taylor integral
multiply to a single integral over the original two occupations. -/
theorem trialSquaredSlots_integral {n : ℕ} (ε : Fin n → Bool)
    (U V : (Space3 × Space3) → ℂ) (T : Shell n → ℂ) :
    (∫ k, U k) * (∫ l, V l) * (∫ q, T q) =
      ∫ z : Shell (Fintype.card (TrialNegativeSlots ε)+2) ×
          Shell (Fintype.card (TrialPositiveSlots ε)+2),
        U (z.1 0,z.2 0) * V (z.1 1,z.2 1) * T (trialSignedTail ε z.1 z.2) := by
  rw [mul_assoc, ← integral_prod_mul, ← integral_prod_mul]
  let f (z : SpatialPair × (SpatialPair × Shell n)) := U z.1 * (V z.2.1 * T z.2.2)
  change (∫ z, f z) = _
  rw [← (trialSquaredSlots_preserving ε).integral_comp (trialSquaredSlots ε).measurableEmbedding f]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by dsimp [f]; rw [trialSquaredSlots_apply]; ring

end QG.Scalar.Scattering
