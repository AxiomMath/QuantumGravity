import QG.Scalar.Integration.Operations.RegisteredEnergyOrigin

/-! The measured blank and nonblank acquisition lists for the final
and stopped calibrations. Each list advances on its own readings.
Further calibration rows can be appended at the resulting prefix. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredEnergyOrigin

open ScalarModel Witness Boson
open QG.Scalar.Geometry (CalibrationFit RawCalibrationRow PriorRecipe calibrationData
  blankEnergyRow blankEnergyRow_value)

set_option autoImplicit false

variable {c : Constants}

/-- Deterministic values obtained from the free data alone. -/
def readings (c : Constants) : List Probe → List ℝ → List ℝ
  | [], _ => []
  | p :: ps, r =>
    let v := probability c (p r).val
    v :: readings c ps (r ++ [v])

def rows (c : Constants) (ps : List Probe) : List (RawCalibrationRow completedHilbert) :=
  blankEnergyRow (elementaryBoundary c) :: ps.map (row c)

private theorem orderedPrefix {m : Identification completedHilbert}
    (h : MapLaws (elementaryBoundary c) m) (ps : List Probe)
    (tail : List (CalibrationRow completedHilbert)) (r : List ℝ) :
    let l := (ps.map (fun p => (row c p).onRawStock m)) ++ tail
    orderedReadings l r = readings c ps r ++ orderedReadings tail (r ++ readings c ps r) ∧
      (orderedTests l r ↔ orderedTests tail (r ++ readings c ps r)) := by
  induction ps generalizing r with
  | nil => simp [readings]
  | cons p ps ih =>
    have ht : (row c p).row.target r = probability c (p r).val := rfl
    have ho : ((row c p).onRawStock m).target r = (row c p).row.target r := rfl
    have he : ((row c p).onRawStock m).tolerance = 0 := rfl
    simp only [List.map_cons, List.cons_append, orderedReadings, orderedTests,
      value h, ho, ht, he, sub_self, abs_zero, le_refl, true_and, readings, List.cons.injEq]
    simpa only [List.append_assoc, List.singleton_append, true_and] using
      ih (r ++ [probability c (p r).val])

/-- The blank is measured first. The exact later rows see its result
and the earlier nonblank values in their prescribed order. -/
theorem withTail {m : Identification completedHilbert}
    (h : MapLaws (elementaryBoundary c) m) (ps : List Probe)
    (tail : List (RawCalibrationRow completedHilbert)) :
    let l := ((rows c ps) ++ tail).map (RawCalibrationRow.onRawStock m)
    let t := tail.map (RawCalibrationRow.onRawStock m)
    let r := 1 :: readings c ps [1]
    orderedReadings l [] = r ++ orderedReadings t r ∧
      (orderedTests l [] ↔ orderedTests t r) := by
  let blank : RawCalibrationRow completedHilbert := blankEnergyRow (elementaryBoundary c)
  have h₀ : CalibrationRow.value (blank.onRawStock m) [] = 1 :=
    (blank.installed_value m []).symm.trans
      (blankEnergyRow_value (b := elementaryBoundary c) (m := m) h [])
  have ht : (blank.onRawStock m).target [] = 1 := rfl
  have he : (blank.onRawStock m).tolerance = 0 := rfl
  change
    let l := blank.onRawStock m :: ((ps.map (row c)) ++ tail).map (RawCalibrationRow.onRawStock m)
    let t := tail.map (RawCalibrationRow.onRawStock m)
    let r := 1 :: readings c ps [1]
    orderedReadings l [] = r ++ orderedReadings t r ∧
      (orderedTests l [] ↔ orderedTests t r)
  dsimp only
  rw [List.map_append, List.map_map]
  simp only [Function.comp_def, List.cons_append, orderedReadings, orderedTests, h₀, ht, he,
    sub_self, abs_zero, le_refl, true_and, List.nil_append, List.cons.injEq]
  simpa only [List.singleton_append] using
    orderedPrefix h ps (tail.map (RawCalibrationRow.onRawStock m)) [1]

def recipe (F : FactorFamily (elementaryBoundary c))
    (ps : CalibrationFit → List Probe) : PriorRecipe c :=
  calibrationData F (rows c (ps .final)) (rows c (ps .stopped))

theorem tested (F : FactorFamily (elementaryBoundary c)) (ps : CalibrationFit → List Probe)
    (side : CalibrationFit) :
    (recipe F ps).tests side ∧
      (recipe F ps).readings side = 1 :: readings c (ps side) [1] := by
  have hm : MapLaws (elementaryBoundary c) ((recipe F ps).identification side) := by
    cases side
    · exact F.finalLaws
    · exact F.stopLaws
  have hr : (recipe F ps).rows side = rows c (ps side) := by cases side <;> rfl
  obtain ⟨hv, ht⟩ := withTail hm (ps side) []
  simp only [List.append_nil, List.map_nil, orderedReadings, orderedTests, iff_true] at hv ht
  unfold Geometry.PriorRecipe.tests Geometry.PriorRecipe.readings Geometry.PriorRecipe.rawRows
  rw [hr]
  exact ⟨ht, hv⟩

/-- The acquisition consists of a calibrated unit pulse followed by
an independently prepared pulse whose strength is the last reading. -/
def feedback (c : Constants) (z : Label) (hz : BoundedLabel c.hbar z) : List Probe :=
  [fun _ => ⟨z, hz.1⟩, fun r => ⟨r.getLastD 0 • z, (hz.smul _).1⟩]

theorem feedback_readings (z : Label) (hz : BoundedLabel c.hbar z)
    (hn : normAmp (amplitude c.hbar z) = 1) :
    readings c (feedback c z hz) [1] =
      [Real.exp (-1), Real.exp (-(Real.exp (-1) ^ 2))] := by
  have h : probability c z = Real.exp (-1) := by simp [probability, hn]
  have h' : probability c (Real.exp (-1) • z) = Real.exp (-(Real.exp (-1) ^ 2)) := by
    rw [probability, ← Fields.labelVector_norm, map_smul, norm_smul, Fields.labelVector_norm,
      hn, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
  simp [feedback, readings, h, h']

end QG.Scalar.Integration.RegisteredEnergyOrigin
