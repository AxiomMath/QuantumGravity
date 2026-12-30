import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCarrier

/-! Unchanged active legs move into the measured spectator space. The
changed-leg Wick row still acts on its original Cartesian product. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel
open private trialLpReindex from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCarrier
open private trialAnnularSpinAppend from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularExtension

private def trialLpValueReindex {X E G : Type*} [MeasurableSpace X] (μ : Measure X)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (e : E ≃ₗᵢ[ℂ] G) : Lp E 2 μ ≃ₗᵢ[ℂ] Lp G 2 μ where
  toLinearMap := (e.toLinearIsometry.toContinuousLinearMap.compLpL 2 μ).toLinearMap
  invFun := e.symm.toLinearIsometry.toContinuousLinearMap.compLpL 2 μ
  left_inv v := by
    apply Lp.ext
    let f := e.toLinearIsometry.toContinuousLinearMap
    let g := e.symm.toLinearIsometry.toContinuousLinearMap
    filter_upwards [g.coeFn_compLpL (f.compLpL 2 μ v), f.coeFn_compLpL v] with z hz hz'
    exact hz.trans (congrArg g hz' |>.trans (e.symm_apply_apply (v z)))
  right_inv v := by
    apply Lp.ext
    let f := e.toLinearIsometry.toContinuousLinearMap
    let g := e.symm.toLinearIsometry.toContinuousLinearMap
    filter_upwards [f.coeFn_compLpL (g.compLpL 2 μ v), g.coeFn_compLpL v] with z hz hz'
    exact hz.trans (congrArg f hz' |>.trans (e.apply_symm_apply (v z)))
  norm_map' v := by
    let f := e.toLinearIsometry.toContinuousLinearMap
    change ‖f.compLpL 2 μ v‖ = ‖v‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (f.coeFn_compLpL v)]
    exact congrArg ENNReal.toReal
      (eLpNorm_congr_norm_ae (f.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v))
        (Lp.aestronglyMeasurable v) (Eventually.of_forall fun z => e.norm_map (v z)))

variable {S : Type*} [MeasurableSpace S] (τ : Measure S) [SFinite τ]

/-- The physical spectator measure after adding the unchanged active
momenta and spins to the original spectator labels. -/
def trialChangedLegSpectators (s : ℕ) : Measure ((S × Shell s) × Spins s) :=
  (τ.prod volume).prod count

instance (s : ℕ) : SFinite (trialChangedLegSpectators τ s) := by
  unfold trialChangedLegSpectators
  infer_instance

private def changedLegAppend (s j : ℕ) :
    (S × (Shell s × Shell j)) ≃ᵐ S × Shell (s+j) :=
  (MeasurableEquiv.refl S).prodCongr (trialAnnularAppend s j)

private theorem changedLegAppend_preserving (s j : ℕ) :
    MeasurePreserving (changedLegAppend (S := S) s j)
      (τ.prod ((volume : Measure (Shell s)).prod (volume : Measure (Shell j))))
      (τ.prod (volume : Measure (Shell (s+j)))) := by
  apply (MeasurePreserving.id τ).prod
  convert fin_append_volume_preserving (V := Space3) s j using 1
  funext z
  exact trialAnnularAppend_apply s j z

private def changedLegChart (s j : ℕ) :
    (((S × Shell s) × Spins s) × Shell j) ≃ᵐ (S × (Shell s × Shell j)) × Spins s :=
  MeasurableEquiv.prodAssoc.trans
    (((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm).trans
      (MeasurableEquiv.prodAssoc.symm.trans
        (MeasurableEquiv.prodAssoc.prodCongr (MeasurableEquiv.refl _))))

private theorem changedLegChart_preserving (s j : ℕ) :
    MeasurePreserving (changedLegChart (S := S) s j)
      ((trialChangedLegSpectators τ s).prod (volume : Measure (Shell j)))
      ((τ.prod ((volume : Measure (Shell s)).prod (volume : Measure (Shell j)))).prod
        (count : Measure (Spins s))) := by
  let ν := τ.prod (volume : Measure (Shell s))
  let κ := (count : Measure (Spins s))
  let μ := (volume : Measure (Shell j))
  exact ((measurePreserving_prodAssoc τ (volume : Measure (Shell s)) μ).prod
      (MeasurePreserving.id κ)).comp
    (((measurePreserving_prodAssoc ν μ κ).symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id ν).prod (measurePreserving_swap (μ := κ) (ν := μ))).comp
        (measurePreserving_prodAssoc ν κ μ)))

private def changedLegSpinEquiv (s j : ℕ) :
    EuclideanSpace ℂ (Spins (s+j)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Spins j × Spins s) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    ((Equiv.prodComm (Spins j) (Spins s)).trans (trialAnnularSpinAppend s j)).symm

/-- Separate the unchanged active legs, retaining their labels in the
spectator measure before applying the changed-leg row. -/
def trialChangedLegCarrier (s j : ℕ) :
    TrialActiveSpinL2 τ (s+j) ≃ₗᵢ[ℂ] TrialActiveSpinL2 (trialChangedLegSpectators τ s) j :=
  ((trialLpReindex (changedLegAppend s j) (changedLegAppend_preserving τ s j)).trans
    ((trialLpValueReindex _ (changedLegSpinEquiv s j)).trans (trialSpinFlattenEquiv _))).trans
      (trialLpReindex (changedLegChart s j) (changedLegChart_preserving τ s j))

theorem trialChangedLegCarrier_ae_eq (s j : ℕ) (v : TrialActiveSpinL2 τ (s+j)) :
    ∀ᵐ z : ((S × Shell s) × Spins s) × Shell j
      ∂(trialChangedLegSpectators τ s).prod (volume : Measure (Shell j)),
      ∀ i : Spins j, trialChangedLegCarrier τ s j v z i =
        v (z.1.1.1, Fin.append z.1.1.2 z.2) (Fin.append z.1.2 i) := by
  let a := changedLegAppend (S := S) s j
  let ha := changedLegAppend_preserving τ s j
  let μ := τ.prod ((volume : Measure (Shell s)).prod (volume : Measure (Shell j)))
  let b := changedLegChart (S := S) s j
  let hb := changedLegChart_preserving τ s j
  let e := changedLegSpinEquiv s j
  let va := Lp.compMeasurePreserving a ha v
  let vb := e.toLinearIsometry.toContinuousLinearMap.compLpL 2 μ va
  let vc := trialSpinFlattenEquiv μ vb
  have hflat := hb.quasiMeasurePreserving.ae (trialSpinFlattenEquiv_ae_eq μ vb)
  have hp := (quasiMeasurePreserving_fst (μ := μ) (ν := (count : Measure (Spins s)))).comp
    hb.quasiMeasurePreserving
  filter_upwards [Lp.coeFn_compMeasurePreserving vc hb, hflat,
    hp.ae (e.toLinearIsometry.toContinuousLinearMap.coeFn_compLpL va),
    hp.ae (Lp.coeFn_compMeasurePreserving v ha)] with z hz hf he hv i
  change (Lp.compMeasurePreserving b hb vc) z i = _
  rw [hz, Function.comp_apply]
  change vc (b z) = _ at hf
  rw [hf]
  change vb (b z).1 (i,(b z).2) = _
  change vb (b z).1 = e (va (b z).1) at he
  change va (b z).1 = v (a (b z).1) at hv
  rw [he, hv]
  change (changedLegSpinEquiv s j (v (a (b z).1))) (i,(b z).2) = _
  rw [changedLegSpinEquiv, LinearIsometryEquiv.piLpCongrLeft_apply]
  change v (z.1.1.1, trialAnnularAppend s j (z.1.1.2,z.2)) (Fin.append z.1.2 i) = _
  rw [trialAnnularAppend_apply]

end QG.Scalar.Scattering
