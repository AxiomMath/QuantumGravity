import QG.Canonical.BlackHoles.ResidualSlots
import QG.Scalar.BlackHoles.Records.Release.ReleasedLineUnitary
import QG.Scalar.BlackHoles.Binding.Occupation.SavedSectionRead
import QG.Scalar.BlackHoles.Binding.Occupation.ReachedAppliedAssembly
import QG.Scalar.BlackHoles.Microscopic.Clocks.ClockSpectral
import QG.Oscillator.Dynamics
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Construct the original joined rows by applying the physical insertion in
the unwound native clock coordinate. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Recognition
open QG.ScalarModel.BH hiding HighClock LineFibre bandProject
open QG.Canonical.BH (LineFibre bandProject)
open QG.Canonical.ClockEntry (originalJoined)
open QG.Canonical.ResidualSlots (InsertedLines bareOriginal unwind)
open scoped Classical ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Binding.ReservedLines

open private regular regular_memLp scaledLine_memLp speed_ne_zero
  from QG.Scalar.BlackHoles.Binding.Occupation.SavedSectionRead
open private bandProject_projection from QG.Scalar.BlackHoles.Binding.Occupation.ReachedAppliedAssembly
open private bounded_forward_add forward_zero from QG.Oscillator.Dynamics

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {reserve : Body.Reserve B.H}

private instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

private abbrev NativeLp (x : Realized c) := Lp x.H.E 2 (volume : Measure ℝ)

private theorem band_commutes_phase (j : ℕ) (t : ℝ) :
    Commute (bandProject B.clock.data j) (B.clock.data.C.bounded (forward 1 t)) := by
  let d := B.clock.data
  let E := d.C.P (Icc (r j / 2) (2 * r j))
  have hP := QG.Scalar.Microscopic.clockProjection_boundedCommutes d.C
    ⟨d.projected.2.1, d.projected.1⟩ d.form.2.2.1 (forwardBB 1 t)
  have hEcut (S : Set ℝ) (hS : MeasurableSet S) : Commute E (d.C.P S) := by
    change E * d.C.P S = d.C.P S * E
    rw [← d.C.inter _ _ measurableSet_Icc hS, ← d.C.inter _ _ hS measurableSet_Icc, inter_comm]
  have hE : IsStarProjection E := by
    refine ⟨?_, d.C.symm _ measurableSet_Icc⟩
    change d.C.P _ * d.C.P _ = E
    rw [← d.C.inter _ _ measurableSet_Icc measurableSet_Icc, inter_self]
  exact (QG.Scalar.Microscopic.clockProjection_boundedCommutes d.C hE hEcut (forwardBB 1 t)).mul_left hP

private theorem originalJoined_lineFibre (j : ℕ) {v : (B.clock.H j).E} {y : ℝ → x.H.E}
    (hy : LineFibre B.clock j v y) :
    LineFibre B.clock j (originalJoined B.clock j v) (fun q => bandProject B.clock.data j (y q)) := by
  let P := bandProject B.clock.data j
  let S := B.clock.join j
  change LineFibre B.clock j (S.left.pull P v) (fun q => P (y q))
  refine ⟨P.comp_memLp' hy.1, ?_⟩
  intro u a
  have hAdj : (S.left.pull P).adjoint = S.left.pull P.adjoint := by
    rw [QG.Witness.pullAdjoint]
  rw [← ContinuousLinearMap.adjoint_inner_left, hAdj, S.first, hy.2]
  apply integral_congr_ae
  exact ae_of_all _ fun q => by simp only [ContinuousLinearMap.adjoint_inner_left]

private theorem rewind_memLp {Y : ℝ → x.H.E} (hY : MemLp Y 2 volume) :
    MemLp (fun u => B.clock.data.C.bounded (forward 1 u) (Y u)) 2 volume := by
  have hNeg := Measure.measurePreserving_neg (volume : Measure ℝ)
  have h := (regular_memLp B (hY.comp_measurePreserving hNeg)).comp_measurePreserving hNeg
  simpa only [Function.comp_def, regular, neg_neg] using h

private def insertedProfile (T : Body.RegisterMap x reserve) (j k m : ℕ)
    (y : ℝ → x.H.E) (q : ℝ) : x.H.E :=
  let u := (clockSpeed B.clock.s j)⁻¹ * q
  B.clock.data.C.bounded (forward 1 u)
    (bandProject B.clock.data j (T.insert j k m (regular B u (y (clockSpeed B.clock.s j * u)))))

private theorem insertedProfile_memLp (T : Body.RegisterMap x reserve) (j k m : ℕ)
    {y : ℝ → x.H.E} (hy : MemLp y 2 volume) :
    MemLp (insertedProfile T j k m y) 2 volume := by
  have hY := regular_memLp B (scaledLine_memLp B (j := j) hy)
  have hInsert := (T.insert j k m).comp_memLp' hY
  have hBand := (bandProject B.clock.data j).comp_memLp' hInsert
  let Y (u : ℝ) : x.H.E := B.clock.data.C.bounded (forward 1 u)
    (bandProject B.clock.data j (T.insert j k m (regular B u (y (clockSpeed B.clock.s j * u)))))
  let scale (q : ℝ) : ℝ := (clockSpeed B.clock.s j)⁻¹ * q
  have hRewind : MemLp Y 2 volume := rewind_memLp (B := B) hBand
  have hScale : Measurable scale := measurable_const.mul measurable_id
  have hMap : MemLp Y 2 (Measure.map scale volume) := by
    change MemLp Y 2 (Measure.map (fun q : ℝ => (clockSpeed B.clock.s j)⁻¹ * q) volume)
    rw [Real.map_volume_mul_left (inv_ne_zero (speed_ne_zero B j))]
    exact hRewind.smul_measure ENNReal.ofReal_ne_top
  exact hMap.comp_of_map hScale.aemeasurable

private theorem insertedProfile_fixed (T : Body.RegisterMap x reserve) (j k m : ℕ)
    (y : ℝ → x.H.E) (q : ℝ) :
    bandProject B.clock.data j (insertedProfile T j k m y q) = insertedProfile T j k m y q := by
  let u := (clockSpeed B.clock.s j)⁻¹ * q
  let P := bandProject B.clock.data j
  let z := T.insert j k m (regular B u (y (clockSpeed B.clock.s j * u)))
  have hP : P (P z) = P z := DFunLike.congr_fun (bandProject_projection (B := B) j).isIdempotentElem.eq z
  change (P * B.clock.data.C.bounded (forward 1 u)) (P z) =
    B.clock.data.C.bounded (forward 1 u) (P z)
  rw [(band_commutes_phase (B := B) j u).eq, mul_apply_eq_comp, hP]

private theorem unwind_insertedProfile (T : Body.RegisterMap x reserve) (j k m : ℕ)
    (y : ℝ → x.H.E) (u : ℝ) :
    unwind (B := B) j (insertedProfile T j k m y) u =
      bandProject B.clock.data j (T.insert j k m (unwind (B := B) j y u)) := by
  unfold unwind insertedProfile
  simp only [inv_mul_cancel_left₀ (speed_ne_zero B j), regular, bounded_forward_add,
    neg_add_cancel, forward_zero, boundedOne]
  rw [LinearMapClass.map_smul_of_tower (T.insert j k m),
    LinearMapClass.map_smul_of_tower (bandProject B.clock.data j)]

/-- Physical insertion on the original joined block, with the phase undone
before insertion and restored afterward. -/
def insertedLines (T : Body.RegisterMap x reserve) :
    InsertedLines (B := B) T := by
  let U (j : ℕ) : Unitary (B.clock.H j) (.mk (NativeLp x)) := (QG.Scalar.Records.exists_releaseLineUnitary B.clock j).choose
  have hU (j : ℕ) := (QG.Scalar.Records.exists_releaseLineUnitary B.clock j).choose_spec
  let bare (R : ℝ) (i : Bool) (j : ℕ) : NativeLp x := U j (bareOriginal (B := B) R i j)
  have hBare (R : ℝ) (i : Bool) (j : ℕ) :
      LineFibre B.clock j (bareOriginal (B := B) R i j) (bare R i j) := by
    apply (hU j _ _ (Lp.memLp (bare R i j))).mpr
    exact Lp.ext (Lp.memLp (bare R i j)).coeFn_toLp.symm
  let row (R : ℝ) (i : Bool) (j k m : ℕ) := insertedProfile T j k m (bare R i j)
  have hRow (R : ℝ) (i : Bool) (j k m : ℕ) : MemLp (row R i j k m) 2 volume :=
    insertedProfile_memLp T j k m (Lp.memLp (bare R i j))
  let inserted (R : ℝ) (i : Bool) (j k m : ℕ) :=
    (U j).symm ((hRow R i j k m).toLp (row R i j k m))
  have hLine (R : ℝ) (i : Bool) (j k m : ℕ) :
      LineFibre B.clock j (inserted R i j k m) (row R i j k m) :=
    (hU j _ _ (hRow R i j k m)).mpr ((U j).apply_symm_apply _)
  refine ⟨1, zero_lt_one, fun R _ i j _ k _ m => inserted R i j k m, ?_, ?_⟩
  · intro R _ i j _ k _ m
    have hOriginal : LineFibre B.clock j
        (originalJoined B.clock j (inserted R i j k m)) (row R i j k m) := by
      simpa only [row, insertedProfile_fixed] using originalJoined_lineFibre j (hLine R i j k m)
    apply (U j).injective
    exact ((hU j _ _ (hRow R i j k m)).mp hOriginal).trans
      (((hU j _ _ (hRow R i j k m)).mp (hLine R i j k m)).symm)
  · intro R _ i j _ k _ m y z hy hz
    have hScale := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (speed_ne_zero B j)
    have hyEq := hScale.ae (lineFibre_unique B.clock j hy (hBare R i j))
    have hzEq := hScale.ae (lineFibre_unique B.clock j hz (hLine R i j k m))
    filter_upwards [hyEq, hzEq] with u hyu hzu
    change y (clockSpeed B.clock.s j * u) = bare R i j (clockSpeed B.clock.s j * u) at hyu
    change z (clockSpeed B.clock.s j * u) = row R i j k m (clockSpeed B.clock.s j * u) at hzu
    have he := unwind_insertedProfile T j k m (bare R i j) u
    unfold unwind at he ⊢
    simpa only [hyu, hzu, row] using he

end QG.Scalar.Binding.ReservedLines
