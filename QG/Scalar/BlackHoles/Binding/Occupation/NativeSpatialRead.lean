import QG.Scalar.BlackHoles.Binding.Occupation.NativeKeyRead
import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockReserveLine
import QG.Scalar.BlackHoles.Binding.Receipts.ReservedLines
import QG.Scalar.BlackHoles.Binding.Occupation.ReachedAuxiliaryBounds

/-! Recover the spatial norm on every actual analysis vector by sending
an unwound, unit-duration line through the installed original block. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Null QG.Recognition
open QG.ScalarModel.BH hiding LineFibre analyse analysed bandProject blockVector
open QG.Canonical.BH (LineFibre analyse analysed bandProject blockVector)
open QG.Canonical.ClockEntry (originalJoined)
open QG.Canonical.IncidentCalibration QG.Canonical.IncidentCalibration.TerminalDecoder
open QG.Canonical.ReleasedColumn (ReleaseIndex CompletedInput)
open QG.Scalar.Microscopic.ReleasedClockResolution
open QG.Scalar.Microscopic.ClockAnalysisDilation (Keys positiveAges positiveAges_measurable)

namespace QG.Scalar.Binding.NativeKeyRead

open private rewind_memLp from QG.Scalar.BlackHoles.Binding.Receipts.ReservedLines
open private bounded_forward_add forward_zero from QG.Oscillator.Dynamics
open private lp_norm_sq_integral from QG.Scalar.BlackHoles.Binding.Occupation.ReachedAuxiliaryBounds

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {j : ℕ} {hj : B.clock.s.floor ≤ j}

private theorem exists_original (B : QG.Canonical.BH.System w f J F) (j : ℕ)
    {y : ℝ → x.H.E} (hy : MemLp y 2 volume) :
    ∃ v : x.H.E, LineFibre B.clock j (blockVector B.clock j v) y := by
  let W := blockLineCoordinates B.clock j
  let z := W.symm (hy.toLp y)
  have hz : W z =ᵐ[(volume : Measure ℝ)] y := by
    rw [show W z = hy.toLp y from W.apply_symm_apply _]
    exact hy.coeFn_toLp
  refine ⟨(f.regular.trans f.particle) (B.clock.put j z), ?_⟩
  have hb : blockVector B.clock j ((f.regular.trans f.particle) (B.clock.put j z)) = z := by
    rw [blockVector, LinearIsometryEquiv.symm_apply_apply]
    exact DFunLike.congr_fun (B.clock.put j).adjoint_comp_self z
  rw [hb]
  refine ⟨hy, fun u t => ((blockLineCoordinates_lineFibre B.clock j z).2 u t).trans ?_⟩
  apply integral_congr_ae
  exact hz.mono fun p hp =>
    congrArg (fun q => (starRingEnd ℂ) (B.clock.line.Y t p) * ⟪u,q⟫_ℂ) hp

private theorem analysis_on_set (k : Keys B j) (v : x.H.E)
    (E : Set ℝ) (hE : MeasurableSet E) (hvol : (volume : Measure ℝ) E ≠ ⊤) :
    ∃ (z : x.H.E) (y : ℝ → x.H.E),
      LineFibre B.clock j (blockVector B.clock j z) y ∧
      analysed B.clock B.Y.Z j k.val.1 k.val.2 y =
        E.indicator (fun _ => analyse B.clock B.Y.Z j k.val.1 k.val.2 v) := by
  let s := clockSpeed B.clock.s j
  have hs : 0 < s := inv_pos.mpr (Real.rpow_pos_of_pos (pow_pos (by norm_num : 0 < (2 : ℝ)) j) _)
  let Y := E.indicator (fun _ => (Real.sqrt s)⁻¹ • v)
  have hY : MemLp Y 2 volume :=
    memLp_indicator_const 2 hE.nullMeasurableSet _ (.inr hvol)
  let Z (u : ℝ) := B.clock.data.C.bounded (forward 1 u) (Y u)
  let scale (t : ℝ) := s⁻¹ * t
  have hZ : MemLp Z 2 (Measure.map scale volume) := by
    change MemLp Z 2 (Measure.map (fun t : ℝ => s⁻¹ * t) volume)
    rw [Real.map_volume_mul_left (inv_ne_zero hs.ne')]
    exact (rewind_memLp (B := B) hY).smul_measure ENNReal.ofReal_ne_top
  have hm : Measurable scale := measurable_const.mul measurable_id
  obtain ⟨z, hz⟩ := exists_original B j (hZ.comp_of_map hm.aemeasurable)
  refine ⟨z, Z ∘ scale, hz, ?_⟩
  funext u
  change Real.sqrt s • analyse B.clock B.Y.Z j k.val.1 k.val.2
    (B.clock.data.C.bounded (forward 1 (-u)) (Z (s⁻¹ * (s * u)))) = _
  rw [inv_mul_cancel_left₀ hs.ne']
  unfold Z
  rw [bounded_forward_add, neg_add_cancel, forward_zero, boundedOne]
  by_cases hu : u ∈ E
  · rw [indicator_of_mem hu, show Y u = _ from indicator_of_mem hu _,
      LinearMapClass.map_smul_of_tower, smul_inv_smul₀ (Real.sqrt_pos.mpr hs).ne']
  · simp [Y, indicator_of_notMem hu]

private theorem constant_analysis (k : Keys B j) (v : x.H.E) :
    ∃ (z : x.H.E) (y : ℝ → x.H.E) (E : Set ℝ), MeasurableSet E ∧ lateAgeMeasure B j E = 1 ∧
      LineFibre B.clock j (blockVector B.clock j z) y ∧
      analysed B.clock B.Y.Z j k.val.1 k.val.2 y =
        E.indicator (fun _ => analyse B.clock B.Y.Z j k.val.1 k.val.2 v) := by
  let s := clockSpeed B.clock.s j
  have hs : 0 < s := inv_pos.mpr (Real.rpow_pos_of_pos (pow_pos (by norm_num : 0 < (2 : ℝ)) j) _)
  let d := 3 * Δ B.clock.s j / s
  let E := Ioo d (d + 1)
  have hE : MeasurableSet E := measurableSet_Ioo
  have hvol : (volume : Measure ℝ) E = 1 := by
    rw [show E = Ioo d (d + 1) from rfl, Real.volume_Ioo, add_sub_cancel_left, ENNReal.ofReal_one]
  have hE' : E ⊆ positiveAges B j := by
    intro u hu
    change 3 * Δ B.clock.s j < s * u
    rw [mul_comm s]
    exact (div_lt_iff₀ hs).mp hu.1
  obtain ⟨z, y, hz, hy⟩ := analysis_on_set k v E hE (by rw [hvol]; exact ENNReal.one_ne_top)
  refine ⟨z, y, E, hE, ?_, hz, hy⟩
  rw [lateAgeMeasure, Measure.restrict_apply hE, inter_eq_self_of_subset_left hE', hvol]

variable [SFinite (a.released.placement (r j)).labelMeasure]

/-- The spatial map is isometric on the actual range of this analysis,
including singular or zero keys, in the same fibre as the released chart. -/
theorem exists_spatial (S : OnInputs a) (hj : B.clock.s.floor ≤ j)
    (k : Keys B j) (v : x.H.E) :
    let w := analyse B.clock B.Y.Z j k.val.1 k.val.2 v
    ∃ g : NativeFibre a k,
      g =ᵐ[nativeFibreMeasure a k] a.released.spatial.full j k.val.1 k.val.2 w ∧ ‖g‖ = ‖w‖ := by
  intro w
  obtain ⟨z, y, E, hE, hm, hy, hwave⟩ := constant_analysis k v
  let f := nativeSection k (initialNativeRead a hj z).val
  have hsec := initial_spatial a hj z hy k
  rw [hwave] at hsec
  have hmem : ∃ u ∈ E, f u =ᵐ[nativeFibreMeasure a k] a.released.spatial.full j k.val.1 k.val.2 w := by
    by_contra! hn
    have hzero : lateAgeMeasure B j E = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hsec)
      intro u hu h
      rw [indicator_of_mem hu] at h
      exact hn u hu h
    rw [hm] at hzero
    exact one_ne_zero hzero
  obtain ⟨u, _, hu⟩ := hmem
  refine ⟨f u, hu, ?_⟩
  have he : ∀ᵐ t ∂lateAgeMeasure B j, f t = E.indicator (fun _ => f u) t := by
    filter_upwards [hsec] with t ht
    apply Lp.ext
    by_cases h : t ∈ E
    · rw [indicator_of_mem h] at ht ⊢
      exact ht.trans hu.symm
    · rw [indicator_of_notMem h, map_zero] at ht
      rw [indicator_of_notMem h]
      exact ht.trans (Lp.coeFn_zero (E := x.H.E) (μ := nativeFibreMeasure a k) (p := 2)).symm
  have hnorm : ‖f u‖ ^ 2 = ‖w‖ ^ 2 := by
    have hint {V : Type} [NormedAddCommGroup V] (q : V) :
        (∫ t, ‖E.indicator (fun _ => q) t‖ ^ 2 ∂lateAgeMeasure B j) = ‖q‖ ^ 2 := by
      have hfn : (fun t => ‖E.indicator (fun _ => q) t‖ ^ 2) =
          E.indicator (fun _ => ‖q‖ ^ 2) := by
        ext t
        by_cases h : t ∈ E <;> simp [h]
      rw [hfn, integral_indicator_const _ hE, measureReal_def, hm, ENNReal.toReal_one, one_smul]
    have h := initial_norm_sq S hj z hy k
    rw [hwave, hint] at h
    change ‖f‖ ^ 2 = ‖w‖ ^ 2 at h
    rw [← h, lp_norm_sq_integral f, ← hint (f u)]
    exact integral_congr_ae (he.mono fun t ht => congrArg (fun q => ‖q‖ ^ 2) ht.symm)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm

end QG.Scalar.Binding.NativeKeyRead
