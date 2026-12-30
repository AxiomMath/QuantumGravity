import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearPosition
import QG.Scalar.Scattering.UpperClock.Energy.FittedTaylorWickSymmetryKernel

/-! The remaining five momenta in the common exterior chart. -/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped Classical ComplexConjugate

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Scattering Scattering.FittedTaylorWickSymmetry
open private crossProduct crossProduct_preserving from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSquaredSlots
open private trialSignedScalar from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialPolarization

set_option autoImplicit false

variable (ε : Fin 3 → Bool)

local notation "o" => Fintype.card (TrialNegativeSlots ε)
local notation "i" => Fintype.card (TrialPositiveSlots ε)

private def orbitFiveSlots : Shell (o+1) × Shell (i+1) ≃ᵐ (Space3 × Space3) × Shell 3 :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (o+1) => Space3) 0).prodCongr
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (i+1) => Space3) 0)).trans <|
    crossProduct.trans <|
      (MeasurableEquiv.refl _).prodCongr <|
        (MeasurableEquiv.sumPiEquivProdPi (fun _ => Space3)).symm.trans
          (MeasurableEquiv.piCongrLeft (fun _ => Space3) (trialSignedSlots ε))

private theorem orbit_five_slots_preserving :
    MeasurePreserving (orbitFiveSlots ε) volume volume := by
  have : SFinite (volume : Measure (Shell o)) :=
    inferInstanceAs (SFinite (volume : Measure (Fin o → Space3)))
  have : SFinite (volume : Measure (Shell i)) :=
    inferInstanceAs (SFinite (volume : Measure (Fin i → Space3)))
  exact ((MeasurePreserving.id (volume : Measure (Space3 × Space3))).prod
    ((volume_measurePreserving_piCongrLeft (fun _ => Space3) (trialSignedSlots ε)).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ => Space3)))).comp
    (crossProduct_preserving.comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin (o+1) => Space3) 0).prod
        (volume_preserving_piFinSuccAbove (fun _ : Fin (i+1) => Space3) 0)))

private theorem orbit_five_slots_apply (u : Shell (o+1)) (v : Shell (i+1)) :
    orbitFiveSlots ε (u,v) = ((u 0,v 0),signedTail ε (Fin.tail u) (Fin.tail v)) := by
  change ((u 0,v 0), _) = _
  congr 1
  funext t
  obtain ⟨j,rfl⟩ := (trialSignedSlots ε).surjective t
  change MeasurableEquiv.piCongrLeft (fun _ => Space3) (trialSignedSlots ε)
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ => Space3)).symm
      (Fin.tail u, Fin.tail v)) (trialSignedSlots ε j) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply,signedTail,Equiv.symm_apply_apply]
  cases j <;> rfl

theorem orbit_five_integral (U : Space3 × Space3 → ℂ) (T : Shell 3 → ℂ) :
    (∫ k, U k) * (∫ q, T q) =
      ∫ z : Shell (o+1) × Shell (i+1),
        U (z.1 0,z.2 0) * T (signedTail ε (Fin.tail z.1) (Fin.tail z.2)) := by
  rw [← integral_prod_mul]
  let f (z : (Space3 × Space3) × Shell 3) := U z.1 * T z.2
  change (∫ z, f z) = _
  rw [← (orbit_five_slots_preserving ε).integral_comp (orbitFiveSlots ε).measurableEmbedding f]
  apply integral_congr_ae
  exact .of_forall fun z => by dsimp [f]; rw [orbit_five_slots_apply]

theorem orbit_five_sum (u : Shell (o+1)) (v : Shell (i+1)) :
    let q := signedTail ε (Fin.tail u) (Fin.tail v)
    (v 0-u 0) + (∑ t, if ε t then q t else -q t) = (∑ t, v t) - ∑ t, u t := by
  dsimp only
  rw [← (trialSignedSlots ε).sum_comp, Fintype.sum_sum_type,
    Fin.sum_univ_succ v, Fin.sum_univ_succ u]
  simp only [signedTail, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
    trialSignedSlots_negative, trialSignedSlots_positive, Bool.false_eq_true,
    ↓reduceIte, Fin.tail, Finset.sum_neg_distrib]
  abel

theorem orbit_five_prod (f : Amp) (a : Spins o) (b : Spins i) (u : Shell o) (v : Shell i) :
    (∏ t, trialSignedScalar (ε t) (f (signedTail ε u v t) (signedTail ε a b t))) =
      conj (∏ t, f (u t) (a t)) * ∏ t, f (v t) (b t) := by
  rw [← (trialSignedSlots ε).prod_comp, Fintype.prod_sum_type, map_prod]
  simp [signedTail, trialSignedSlots_negative, trialSignedSlots_positive, trialSignedScalar]

end QG.Scalar.Dynamics.Einstein
