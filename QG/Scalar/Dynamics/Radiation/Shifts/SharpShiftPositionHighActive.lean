import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionHighSlots
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionActive

/-! Both active ends of the literal staged pair and scalar transfers
already lie above the high-leg floor of the conversion gate. -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Set ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Boson.Removal
open QG.Scalar.Integration.RegisteredSpeciesConversion
open QG.Scalar.Integration.RegisteredSplitting

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open ScalarConversion
open private positionHighRegion positionHighRegion_measurable from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionNormHigh
open private incident_read modeScalar_adjoint_read from QG.Scalar.Integration.Splitting.RegisteredScalarMotion
open private pairSourceRegion_measurable pairTargetRegion_measurable
  from QG.Scalar.Integration.Splitting.RegisteredSpeciesConversion
open private conversion_mode_cuts from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionActive

private abbrev HighMode (n : ℕ) := Lp ℂ 2 (dm n)

/-- Read only the high active modes of the literal conversion. -/
def positionHighModeCut (c : Constants) (j d : ℕ) : HighMode d →L[ℂ] HighMode d :=
  hardModeCut (positionHighSlots_measurable (positionHighRegion_measurable c j)
    (Function.Embedding.refl (Fin d)))

theorem position_high_pair_active (D : ℕ → HighMode 1 →L[ℂ] HighMode 2)
    (c : Constants) (a : ℝ) (j : ℕ) :
    (∀ u, stagePairTransfer D c a (r j) (positionHighModeCut c j 1 u) =
      stagePairTransfer D c a (r j) u) ∧
    (∀ u, positionHighModeCut c j 2 (stagePairTransfer D c a (r j) u) =
      stagePairTransfer D c a (r j) u) := by
  have hSource (k : ℕ) : pairSourceRegion c a (r j) k ⊆
      positionHighSlots (positionHighRegion c j) (Function.Embedding.refl (Fin 1)) := by
    intro p hp i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact hp.2.2
  have hTarget (k : ℕ) : pairTargetRegion c a (r j) k ⊆
      positionHighSlots (positionHighRegion c j) (Function.Embedding.refl (Fin 2)) :=
    fun _ hp i => (hp i).2.2
  constructor
  · intro u
    simp only [stagePairTransfer, _root_.sum_apply, _root_.smul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hCut := (conversion_mode_cuts (pairSourceRegion_measurable c a (r j) k)
      (positionHighSlots_measurable (positionHighRegion_measurable c j) _) (hSource k) u).1
    simp only [pairDyad, comp_apply, pairSourceCut, positionHighModeCut, hCut]
  · intro u
    simp only [stagePairTransfer, _root_.sum_apply, _root_.smul_apply, _root_.map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ContinuousLinearMap.map_smul_of_tower]
    exact congrArg ((stageWeight (r j) k) • ·)
      ((conversion_mode_cuts (pairTargetRegion_measurable c a (r j) k)
        (positionHighSlots_measurable (positionHighRegion_measurable c j) _) (hTarget k)
        (D k (pairSourceCut c a (r j) k u))).2)

private theorem position_high_scalar_source {c : Constants} {a : ℝ}
    (ha : 0 < a) (j k : ℕ) (u : HighMode 1) :
    stageDyad c ha (r j) k (shellOne (modeScalar 1 (positionHighModeCut c j 1 u))) =
      stageDyad c ha (r j) k (shellOne (modeScalar 1 u)) := by
  let u' := positionHighModeCut c j 1 u
  let η := shellOne (modeScalar 1 u)
  let η' := shellOne (modeScalar 1 u')
  have hU := (Measure.ae_ae_of_ae_prod
    (hardModeCut_ae (positionHighSlots_measurable (positionHighRegion_measurable c j)
      (Function.Embedding.refl (Fin 1))) u)).mono (fun k hk => ae_count_iff.mp hk (scalarSpin 1))
  let e := MeasurableEquiv.funUnique (Fin 1) Space3
  have hU' := ((volume_preserving_funUnique (Fin 1) Space3).symm e).quasiMeasurePreserving.ae hU
  have hSrc : stageSource c a (r j) k η' = stageSource c a (r j) k η := by
    apply Lp.ext
    filter_upwards [stageSource_ae c a (r j) k η', stageSource_ae c a (r j) k η,
      incident_read u', incident_read u, hU'] with p hp hp' hη' hη hCut
    rw [hp, hp']
    by_cases hb : p ∈ stageBand c a (r j) k
    · let R := positionHighSlots (positionHighRegion c j) (Function.Embedding.refl (Fin 1))
      have hHigh : ((fun _ => p), scalarSpin 1) ∈ R := fun _ => hb.2
      change u' ((fun _ => p), scalarSpin 1) = R.indicator u ((fun _ => p), scalarSpin 1) at hCut
      rw [indicator_of_mem hHigh] at hCut
      rw [indicator_of_mem hb, indicator_of_mem hb, hη', hη, hCut]
    · rw [indicator_of_notMem hb, indicator_of_notMem hb]
  change stageDyad c ha (r j) k η' = stageDyad c ha (r j) k η
  unfold stageDyad
  exact congrArg ((ScalarConversion.isometry ha k).toContinuousLinearMap) (Subtype.ext hSrc)

private theorem position_high_scalar_target {c : Constants} {a : ℝ}
    (ha : 0 < a) (j : ℕ) (u : HighMode 1) :
    positionHighModeCut c j 3 (stageModeTransfer c ha (r j) u) = stageModeTransfer c ha (r j) u := by
  let η := shellOne (modeScalar 1 u)
  let ξ := stageTransfer c ha (r j) η
  let V := positionHighRegion c j
  have hξ : ∀ᵐ k : Shell 3 ∂volume, ξ k ≠ 0 → ∀ i, k i ∈ V := by
    have hξsum : ξ = ∑ i ∈ stageLabels (r j), (stageWeight (r j) i) • stageDyad c ha (r j) i η := by
      simp only [ξ, stageTransfer, _root_.sum_apply, _root_.smul_apply]
    have hSum := Lp.coeFn_fun_finsetSum (stageLabels (r j))
      (fun i => stageWeight (r j) i • stageDyad c ha (r j) i η)
    have hTerms := ae_all_iff.mpr fun i => Lp.coeFn_smul (stageWeight (r j) i) (stageDyad c ha (r j) i η)
    have hSup := ae_all_iff.mpr fun i => stageDyad_support c ha (r j) i η
    rw [← hξsum] at hSum
    filter_upwards [hSum,hTerms,hSup] with k hsum hterms hsup hk i
    by_contra hno
    apply hk
    rw [hsum]
    refine Finset.sum_eq_zero fun l _ => ?_
    have hzero : stageDyad c ha (r j) l η k = 0 := by
      by_contra hn
      exact hno ((hsup l hn).2 i).2
    rw [hterms l, Pi.smul_apply, hzero, smul_zero]
  apply Lp.ext
  have hAll := (Measure.quasiMeasurePreserving_fst (ν := (Measure.count : Measure (Spins 3)))).ae
    ((modeScalar_adjoint_read 3 ξ).and hξ)
  let R := positionHighSlots V (Function.Embedding.refl (Fin 3))
  filter_upwards [hardModeCut_ae (positionHighSlots_measurable (positionHighRegion_measurable c j)
    (Function.Embedding.refl (Fin 3))) (stageModeTransfer c ha (r j) u), hAll] with p hp hq
  change hardModeCut (positionHighSlots_measurable (positionHighRegion_measurable c j)
    (Function.Embedding.refl (Fin 3))) (stageModeTransfer c ha (r j) u) p = _
  rw [hp]
  change R.indicator (stageModeTransfer c ha (r j) u) p = _
  by_cases hpR : p ∈ R
  · rw [indicator_of_mem hpR]
  · rw [indicator_of_notMem hpR]
    have hz : ξ p.1 = 0 := by by_contra hn; exact hpR (hq.2 hn)
    change 0 = (modeScalar 3).adjoint ξ p
    rw [hq.1 p.2, hz]
    split_ifs <;> rfl

theorem position_high_scalar_active {c : Constants} {a : ℝ} (ha : 0 < a) (j : ℕ) :
    (∀ u, stageModeTransfer c ha (r j) (positionHighModeCut c j 1 u) =
      stageModeTransfer c ha (r j) u) ∧
    (∀ u, positionHighModeCut c j 3 (stageModeTransfer c ha (r j) u) =
      stageModeTransfer c ha (r j) u) := by
  refine ⟨?_, position_high_scalar_target ha j⟩
  intro u
  simp only [stageModeTransfer, comp_apply, stageTransfer, _root_.sum_apply, _root_.smul_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  exact congrArg (fun w : ThreeScalarL2 => stageWeight (r j) k • w)
    (position_high_scalar_source ha j k u)

end QG.Scalar.Dynamics.Radiation
