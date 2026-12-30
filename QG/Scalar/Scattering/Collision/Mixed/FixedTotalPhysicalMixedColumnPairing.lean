import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedColumn
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedExit
import QG.Scalar.Scattering.Collision.Mixed.MixedRestColumnPairing

/-! The Hilbert-space crossing columns represent the normalized Wick coefficients. -/

noncomputable section
set_option maxRecDepth 10000
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private ShapeL2 selectSpin quasi_selectSpin from QG.Scalar.Scattering.Collision.Mixed.MixedRestSpinAction
open private fixedTotalRestShapeWave from QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestColumnShape

private abbrev RestHilbert := fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future
private abbrev ExitColumn := Lp RestHilbert.E 2 angularPhase

private theorem mixedRestSpinAction_of_entry (n : ℕ) (P : futureCone)
    (f : ShapeL2 n) (F : OrdinaryRestIndex n → ℂ) (hf : f =ᵐ[ordinaryRestPhase n] F) :
    mixedRestSpinAction n P f =ᵐ[ordinaryRestPhase n] fun z =>
      (Real.sqrt 2 : ℂ) * ∑ j : Spins (2+n),
        conj (fixedTotalSpinCoeff P z.1.val z.2 j) * F (z.1,j) := by
  filter_upwards [mixedRestSpinAction_ae n P f,
    ae_all_iff.mpr (fun j => (quasi_selectSpin n j).ae hf)] with z hz hj
  rw [hz]
  congr 1
  exact Finset.sum_congr rfl fun j _ => congrArg (fun b =>
    conj (fixedTotalSpinCoeff P z.1.val z.2 j) * b) (hj j)

/-- In the ordinary degree, both the `L²` column and the Wick form use the
same normalized coefficient on the common shape and spin measure. -/
theorem ae_fixedTotalPhysicalOrdinaryShapeColumn (A : CollisionData) (c : Constants)
    (P : futureCone) (n : ℕ) :
    ∀ᵐ a ∂angularPhase,
      mixedRestSpinAction n P (ordinaryMixedRestColumnLp A c n P a)
        =ᵐ[ordinaryRestPhase n] fixedTotalPhysicalMixedOrdinaryEntry A c n P a := by
  filter_upwards [coe_ordinaryMixedRestColumnLp A c n P.property] with a ha
  rw [ha]
  exact (mixedRestSpinAction_of_entry n P _ _
    (ordinaryMixedRestColumn_ae_eq A c n P.property a)).mono fun z hz =>
      hz.trans (fixedTotalPhysicalMixedOrdinaryEntry_eq A c n P a z).symm

/-- The added-mark `L²` column has the same coefficient as the added-mark
Wick form, including the extra factor of the invariant mass. -/
theorem ae_fixedTotalPhysicalAddedShapeColumn (A : CollisionData) (c : Constants)
    (P : futureCone) (hA : A.Rs ≤ 1/2) (hz : c.vertex * invariantMass P < 1) :
    ∀ᵐ a ∂angularPhase,
      mixedRestSpinAction 1 P (markedPhysicalRestColumnLp A c P a)
        =ᵐ[ordinaryRestPhase 1] fixedTotalPhysicalMixedAddedEntry A c P a := by
  filter_upwards [coe_markedPhysicalRestColumnLp A c hA P.property hz] with a ha
  rw [ha]
  exact (mixedRestSpinAction_of_entry 1 P _ _
    (markedPhysicalRestColumn_ae_eq A c hA P.property hz a)).mono fun z hz => by
      rw [hz, fixedTotalPhysicalMixedAddedEntry_eq]
      simp only [Complex.real_smul]

private theorem ae_inner_physicalColumnTerm (n : ℕ) (P : futureCone)
    (v : RestHilbert.E) (f : Lp (ShapeL2 n) 2 angularPhase)
    (F : AngularIndex → OrdinaryRestIndex n → ℂ)
    (hF : ∀ᵐ a ∂angularPhase, mixedRestSpinAction n P (f a) =ᵐ[ordinaryRestPhase n] F a) :
    ∀ᵐ a ∂angularPhase,
      ⟪v, (((fixedTotalRestColumnInclusion n).comp (mixedRestSpinAction n P)).compLp f) a⟫_ℂ =
        ∫ z, conj (fixedTotalRestShapeWave (v n) z) * F a z ∂ordinaryRestPhase n := by
  filter_upwards [hF, ((fixedTotalRestColumnInclusion n).comp (mixedRestSpinAction n P)).coeFn_compLp f]
    with a ha hcol
  rw [hcol, ContinuousLinearMap.comp_apply, inner_fixedTotalRestColumnInclusion, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha, fixedTotalRestShapeIsometry_ae n (v n)] with z hz hv
  rw [hz, hv]
  exact RCLike.inner_apply' _ _

/-- Testing the ordinary column recovers the normalized occupation
entry integrated against the screened rest test wave. -/
theorem ae_inner_fixedTotalPhysicalOrdinaryColumnTerm (A : CollisionData) (c : Constants)
    (P : futureCone) (n : ℕ) (v : RestHilbert.E) :
    ∀ᵐ a ∂angularPhase,
      ⟪v, fixedTotalPhysicalOrdinaryColumnTerm A c P n a⟫_ℂ =
        ∫ z, conj (fixedTotalOccupationWave (v n) z.1.val z.2) *
          fixedTotalPhysicalMixedOrdinaryEntry A c n P a z ∂ordinaryRestPhase n :=
  ae_inner_physicalColumnTerm n P v _ _ (ae_fixedTotalPhysicalOrdinaryShapeColumn A c P n)

/-- The same outgoing test identity holds for the added mark on the
three-particle shape measure. -/
theorem ae_inner_fixedTotalPhysicalAddedColumnTerm (A : CollisionData) (c : Constants)
    (P : futureCone) (hA : A.Rs ≤ 1/2) (hz : c.vertex * invariantMass P < 1) (v : RestHilbert.E) :
    ∀ᵐ a ∂angularPhase,
      ⟪v, fixedTotalPhysicalAddedColumnTerm A c P a⟫_ℂ =
        ∫ z, conj (fixedTotalOccupationWave (v 1) z.1.val z.2) *
          fixedTotalPhysicalMixedAddedEntry A c P a z ∂ordinaryRestPhase 1 :=
  ae_inner_physicalColumnTerm 1 P v (markedPhysicalRestColumnLp A c P)
    (fixedTotalPhysicalMixedAddedEntry A c P) (ae_fixedTotalPhysicalAddedShapeColumn A c P hA hz)

end QG.Scalar.Scattering
