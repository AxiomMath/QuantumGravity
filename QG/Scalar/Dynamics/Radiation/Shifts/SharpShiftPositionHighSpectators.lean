import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionHighActive

/-! The literal spectator isometries preserve the active norm and lift
the active support identities to the exact labelled Fock slots. -/

noncomputable section

open MeasureTheory Set ContinuousLinearMap
open scoped Classical
open QG.ScalarModel QG.Boson QG.Boson.Removal

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open ScalarConversion (spectatorFibres)
open private spectatorFibres_ae from QG.Scalar.Integration.Splitting.RegisteredSpeciesSpectators
open private spectatorChart spectatorChart_preserving from QG.Scalar.Fields.Occupation.ScalarConversionFock
open private positionHighRegion positionHighRegion_measurable from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionNormHigh

private abbrev HighMode (n : ℕ) := Lp ℂ 2 (dm n)

/-- The common fibre formula of pairSpectatorTransfer and stageSpectatorTransfer. -/
def positionSpectatorLift {i o : ℕ} (T : HighMode i →L[ℂ] HighMode o)
    (s : ℕ) : HighMode (i+s) →L[ℂ] HighMode (o+s) :=
  (spectatorFibres o s).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((T.compLpL 2 (dm s)).comp
      (spectatorFibres i s).toContinuousLinearEquiv.toContinuousLinearMap)

theorem position_spectator_lift_norm {i o : ℕ} (T : HighMode i →L[ℂ] HighMode o) (s : ℕ) :
    ‖positionSpectatorLift T s‖ ≤ ‖T‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro u
  change ‖(spectatorFibres o s).symm ((T.compLpL 2 (dm s)) (spectatorFibres i s u))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact ((T.compLpL 2 (dm s)).le_of_opNorm_le (T.norm_compLpL_le (p := 2) (μ := dm s)) _).trans_eq
    (by rw [LinearIsometryEquiv.norm_map])

private theorem position_spectator_read {i o : ℕ} (T : HighMode i →L[ℂ] HighMode o)
    (s : ℕ) (u : HighMode (i+s)) :
    ∀ᵐ x ∂dm s, spectatorFibres o s (positionSpectatorLift T s u) x =
      T (spectatorFibres i s u x) := by
  have h : spectatorFibres o s (positionSpectatorLift T s u) =
      (T.compLpL 2 (dm s)) (spectatorFibres i s u) := (spectatorFibres o s).apply_symm_apply _
  rw [h]
  exact T.coeFn_compLpL (spectatorFibres i s u)

private theorem position_spectator_cut_read (c : Constants) (j d s : ℕ)
    (u : HighMode (d+s)) :
    let A := positionHighSlots_measurable (positionHighRegion_measurable c j) (Fin.castAddEmb s)
    ∀ᵐ x ∂dm s, spectatorFibres d s (hardModeCut A u) x =
      positionHighModeCut c j d (spectatorFibres d s u x) := by
  intro A
  have hMask := hardModeCut_ae A u
  have hPull := Measure.ae_ae_of_ae_prod ((spectatorChart_preserving d s).quasiMeasurePreserving.ae hMask)
  filter_upwards [spectatorFibres_ae (hardModeCut A u), spectatorFibres_ae u, hPull] with x hx hu hj
  apply Lp.ext
  filter_upwards [hx, hu, hj, hardModeCut_ae (positionHighSlots_measurable
    (positionHighRegion_measurable c j) (Function.Embedding.refl (Fin d))) (spectatorFibres d s u x)]
    with y hy hy' hxy hCut
  have hChart : spectatorChart d s (x,y) = join y x := by
    change joinEquiv d s (y,x) = _
    rw [joinEquiv_apply]
  rw [hChart] at hxy
  let V := positionHighRegion c j
  let B := positionHighSlots V (Fin.castAddEmb s : Fin d ↪ Fin (d+s))
  let R := positionHighSlots V (Function.Embedding.refl (Fin d))
  change hardModeCut A u (join y x) = B.indicator u (join y x) at hxy
  change spectatorFibres d s (hardModeCut A u) x y =
    hardModeCut (positionHighSlots_measurable (positionHighRegion_measurable c j) _) (spectatorFibres d s u x) y
  rw [hy, hxy, hCut]
  have hMem : join y x ∈ B ↔ y ∈ R := by
    simp only [B, R, positionHighSlots, mem_ofPred_eq, join,
      Function.Embedding.refl_apply, Fin.castAddEmb_apply, Fin.append_left]
  by_cases hp : y ∈ R
  · rw [indicator_of_mem (hMem.mpr hp), indicator_of_mem hp, hy']
  · rw [indicator_of_notMem (mt hMem.mp hp), indicator_of_notMem hp]

theorem position_spectator_lift_active {i o : ℕ} (c : Constants) (j s : ℕ)
    (T : HighMode i →L[ℂ] HighMode o)
    (hIn : ∀ u, T (positionHighModeCut c j i u) = T u)
    (hOut : ∀ u, positionHighModeCut c j o (T u) = T u) :
    let A := positionHighSlots_measurable (positionHighRegion_measurable c j) (Fin.castAddEmb s)
    let B := positionHighSlots_measurable (positionHighRegion_measurable c j) (Fin.castAddEmb s)
    (∀ u, positionSpectatorLift T s (hardModeCut A u) = positionSpectatorLift T s u) ∧
    (∀ u, hardModeCut B (positionSpectatorLift T s u) = positionSpectatorLift T s u) := by
  intro A B
  constructor
  · intro u
    apply (spectatorFibres o s).injective
    apply Lp.ext
    filter_upwards [position_spectator_read T s (hardModeCut A u),
      position_spectator_read T s u, position_spectator_cut_read c j i s u]
      with x hx hu hcut
    rw [hx, hcut, hu, hIn]
  · intro u
    apply (spectatorFibres o s).injective
    apply Lp.ext
    filter_upwards [position_spectator_cut_read c j o s (positionSpectatorLift T s u),
      position_spectator_read T s u] with x hx hu
    rw [hx, hu, hOut]

end QG.Scalar.Dynamics.Radiation
