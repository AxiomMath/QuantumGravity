import QG.Scalar.Fields.Transfers.MovingHardSpectatorAverage
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegCarrier

/-! The original hard sector in active-spin and spectator coordinates. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Scattering
open private trialLpValueReindex from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegCarrier
open private trialLpReindex spectatorChart from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCarrier
open private trialAnnularSpinAppend from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularExtension

private def hardScalarSpin : EuclideanSpace ℂ Unit ≃ₗᵢ[ℂ] ℂ where
  __ := (PiLp.equivOfUnique 2 ℂ (fun _ : Unit => ℂ)).toLinearEquiv
  norm_map' u := by
    rw [EuclideanSpace.norm_eq, Fintype.sum_unique, Real.sqrt_sq (norm_nonneg _)]
    rfl

private def hardUnitSpin (j : ℕ) : EuclideanSpace ℂ (Spins j) ≃ₗᵢ[ℂ]
    EuclideanSpace ℂ (Unit × Spins j) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.uniqueProd (Spins j) Unit).symm

private def hardOriginalSpin (j : ℕ) :
    Lp (EuclideanSpace ℂ (Spins j)) 2 (volume : Measure (Shell j)) ≃ₗᵢ[ℂ] Lp ℂ 2 (dm j) :=
  (trialLpValueReindex volume (hardUnitSpin j)).trans
    ((trialSpinFlattenEquiv volume).trans (trialLpValueReindex (dm j) hardScalarSpin))

private theorem hardOriginalSpin_ae (j : ℕ)
    (u : Lp (EuclideanSpace ℂ (Spins j)) 2 (volume : Measure (Shell j))) :
    (hardOriginalSpin j u : Modes j → ℂ) =ᵐ[dm j] fun z => u z.1 z.2 := by
  let v := (hardUnitSpin j).toLinearIsometry.toContinuousLinearMap.compLpL 2 volume u
  let w := trialSpinFlattenEquiv volume v
  let g := hardScalarSpin.toLinearIsometry.toContinuousLinearMap
  have hv := (quasiMeasurePreserving_fst (μ := (volume : Measure (Shell j)))
    (ν := (count : Measure (Spins j)))).ae
    ((hardUnitSpin j).toLinearIsometry.toContinuousLinearMap.coeFn_compLpL u)
  filter_upwards [g.coeFn_compLpL w, trialSpinFlattenEquiv_ae_eq volume v, hv] with z hg hw hv'
  change g.compLpL 2 ((volume : Measure (Shell j)).prod (count : Measure (Spins j))) w z = _
  rw [hg]
  change w z = _ at hw
  rw [hw]
  change v z.1 = hardUnitSpin j (u z.1) at hv'
  rw [hv']
  rfl

private theorem hardOriginalSpin_symm_ae (j : ℕ) (u : Lp ℂ 2 (dm j)) :
    ∀ᵐ k ∂(volume : Measure (Shell j)), ∀ d, (hardOriginalSpin j).symm u k d = u (k,d) := by
  have h := hardOriginalSpin_ae j ((hardOriginalSpin j).symm u)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact (ae_ae_of_ae_prod h).mono fun k hk d => ((ae_count_iff.mp hk) d).symm

private def hardSpinSplit (j l : ℕ) : EuclideanSpace ℂ (Spins (j+l)) ≃ₗᵢ[ℂ]
    EuclideanSpace ℂ (Spins j × Spins l) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (trialAnnularSpinAppend j l).symm

private theorem hardMomentumAppend_preserving (j l : ℕ) :
    MeasurePreserving (trialAnnularAppend j l)
      ((volume : Measure (Shell j)).prod (volume : Measure (Shell l)))
      (volume : Measure (Shell (j+l))) := by
  convert fin_append_volume_preserving (V := Space3) j l using 1
  funext z
  exact trialAnnularAppend_apply j l z

private theorem hardSpectatorChart_preserving (j l : ℕ) :
    MeasurePreserving (spectatorChart j l)
      ((dm l).prod (volume : Measure (Shell j)))
      (((volume : Measure (Shell j)).prod (volume : Measure (Shell l))).prod
        (count : Measure (Spins l))) :=
  ((measurePreserving_prodAssoc (volume : Measure (Shell j))
    (volume : Measure (Shell l)) (count : Measure (Spins l))).symm
      MeasurableEquiv.prodAssoc).comp measurePreserving_swap

/-- A unitary change of coordinates of the original hard sector. Active
spins are a finite Euclidean fibre and spectator spins keep counting measure. -/
def hardSpectatorCarrier (j l : ℕ) :
    Lp ℂ 2 (dm (j+l)) ≃ₗᵢ[ℂ] TrialActiveSpinL2 (dm l) j :=
  (hardOriginalSpin (j+l)).symm.trans
    ((trialLpReindex (trialAnnularAppend j l) (hardMomentumAppend_preserving j l)).trans
      ((trialLpValueReindex _ (hardSpinSplit j l)).trans
        ((trialSpinFlattenEquiv _).trans
          (trialLpReindex (spectatorChart j l) (hardSpectatorChart_preserving j l)))))

/-- The coordinate change evaluates on the original appended list. -/
theorem hardSpectatorCarrier_ae (j l : ℕ) (u : Lp ℂ 2 (dm (j+l))) :
    ∀ᵐ z ∂((dm l).prod (volume : Measure (Shell j))), ∀ d,
      hardSpectatorCarrier j l u z d = u (Fin.append z.2 z.1.1, Fin.append d z.1.2) := by
  let a := trialAnnularAppend j l
  let b := spectatorChart j l
  let ha := hardMomentumAppend_preserving j l
  let hb := hardSpectatorChart_preserving j l
  let f := (hardOriginalSpin (j+l)).symm u
  let g := Lp.compMeasurePreserving a ha f
  let e := hardSpinSplit j l
  let v := e.toLinearIsometry.toContinuousLinearMap.compLpL 2 _ g
  let w := trialSpinFlattenEquiv _ v
  have hq := (quasiMeasurePreserving_fst
    (μ := (volume : Measure (Shell j)).prod (volume : Measure (Shell l)))
    (ν := (count : Measure (Spins l)))).comp hb.quasiMeasurePreserving
  filter_upwards [Lp.coeFn_compMeasurePreserving w hb,
    hb.quasiMeasurePreserving.ae (trialSpinFlattenEquiv_ae_eq _ v),
    hq.ae (e.toLinearIsometry.toContinuousLinearMap.coeFn_compLpL g),
    hq.ae (Lp.coeFn_compMeasurePreserving f ha),
    (ha.quasiMeasurePreserving.comp hq).ae (hardOriginalSpin_symm_ae (j+l) u)]
    with z h₁ h₂ h₃ h₄ h₅ d
  change (Lp.compMeasurePreserving b hb w) z d = _
  rw [h₁, Function.comp_apply]
  change w (b z) = _ at h₂
  rw [h₂]
  change v (b z).1 (d,(b z).2) = _
  change v (b z).1 = e (g (b z).1) at h₃
  change g (b z).1 = f (a (b z).1) at h₄
  rw [h₃, h₄]
  change hardSpinSplit j l (f (trialAnnularAppend j l (z.2,z.1.1))) (d,z.1.2) = _
  rw [hardSpinSplit, LinearIsometryEquiv.piLpCongrLeft_apply]
  change f (trialAnnularAppend j l (z.2,z.1.1)) (Fin.append d z.1.2) = _
  have h := h₅ (Fin.append d z.1.2)
  change f (trialAnnularAppend j l (z.2,z.1.1)) (Fin.append d z.1.2) =
    u (trialAnnularAppend j l (z.2,z.1.1), Fin.append d z.1.2) at h
  rw [h, trialAnnularAppend_apply]

/-- A full-list almost-everywhere property pulls back to the active-spin
sections with no density factor. -/
theorem hardSpectatorCarrier_ae_pullback (j l : ℕ) {P : Modes (j+l) → Prop}
    (h : ∀ᵐ z ∂dm (j+l), P z) :
    ∀ᵐ z ∂((dm l).prod (volume : Measure (Shell j))), ∀ d,
      P (Fin.append z.2 z.1.1, Fin.append d z.1.2) := by
  have hf : ∀ᵐ k ∂(volume : Measure (Shell (j+l))), ∀ d, P (k,d) :=
    (ae_ae_of_ae_prod (show ∀ᵐ z ∂(volume : Measure (Shell (j+l))).prod
      (count : Measure (Spins (j+l))), P z from h)).mono fun _ hk => ae_count_iff.mp hk
  have hq := (quasiMeasurePreserving_fst
    (μ := (volume : Measure (Shell j)).prod (volume : Measure (Shell l)))
    (ν := (count : Measure (Spins l)))).comp
      (hardSpectatorChart_preserving j l).quasiMeasurePreserving
  filter_upwards [((hardMomentumAppend_preserving j l).quasiMeasurePreserving.comp hq).ae hf]
    with z hz d
  have hd := hz (Fin.append d z.1.2)
  change P (trialAnnularAppend j l (z.2,z.1.1), Fin.append d z.1.2) at hd
  rwa [trialAnnularAppend_apply] at hd

end QG.Scalar.Fields
