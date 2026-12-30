import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockReserveLine

/-! The unused physical multiplicity reads into the original transverse added carrier after
the prescribed mate. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Null QG.Recognition
open QG.ScalarModel.BH hiding HighClock
open QG.Canonical.IncidentCalibration.TerminalDecoder (sectionMeasure)
open QG.Canonical.ReleasedColumn (ReleaseIndex)

namespace QG.Scalar.Microscopic.ReleasedClockResolution

open private mate_norm from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockResolution
open private mask maskValue_ae from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockAnalysisDilation
open private cut from QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {a : QG.Canonical.BH.Inputs B}
  {j : ℕ} {hj : B.clock.s.floor ≤ j}

private abbrev K (hj : B.clock.s.floor ≤ j) := B.clockEntry.reversal j hj
private abbrev Mate (x : Realized c) := QG.Scalar.Binding.RowMate.mateOp x.θ.boundary.symmetry
private abbrev A (a : QG.Canonical.BH.Inputs B) (hj : B.clock.s.floor ≤ j) :=
  (a.released.completed j hj).added

/-- The actual negative left leg at the entered dyad. -/
def unusedLeftFibre (B : QG.Canonical.BH.System w f J F) (hj : B.clock.s.floor ≤ j) :
    Submodule ℂ x.H.E := (1 - (K hj).negative).ker

theorem mem_unusedLeftFibre (v : x.H.E) :
    v ∈ unusedLeftFibre B hj ↔ (K hj).negative v = v := by
  change (1 - (K hj).negative) v = 0 ↔ _
  rw [sub_apply, one_apply_eq_self, sub_eq_zero, eq_comm]

/-- The original completed added transverse read, with its original fine-label placement
measure and the entire centre measure. -/
def addedTransverseFibre (a : QG.Canonical.BH.Inputs B) (hj : B.clock.s.floor ≤ j) :
    Submodule ℂ (Lp x.H.E 2 ((a.released.placement (r j)).labelMeasure.prod (volume : Measure Space3))) :=
  (A a hj).toLinearMap.range

private theorem leftMate (v : x.H.E) :
    Mate x ((K hj).negative v) = (K hj).positive (Mate x v) := by
  let G := B.clock.join j
  let y := B.clock.y j
  have hy : ‖y‖ = 1 := (B.clock.initial.2.2.2.2.2.2.2 j).1
  have h := (K hj).exchangeBack (G.pair v y)
  change QG.Canonical.ClockEntry.blockMate B.clock j
    (G.left.pull (K hj).negative (G.pair v y)) =
      G.left.pull (K hj).positive (QG.Canonical.ClockEntry.blockMate B.clock j (G.pair v y)) at h
  rw [Split.first, (K hj).product, (K hj).product, (K hj).seed, Split.first] at h
  apply ext_inner_left ℂ
  intro u
  have he := congrArg (fun z => ⟪G.pair u y,z⟫_ℂ) h
  rw [G.inner, G.inner] at he
  have hy' : ⟪y, B.clock.y j⟫_ℂ = 1 := by
    change ⟪y, y⟫_ℂ = 1
    rw [inner_self_eq_norm_sq_to_K, hy]
    norm_num
  change ⟪u, x.θ.boundary.symmetry.mate ((K hj).negative v)⟫_ℂ =
    ⟪u, (K hj).positive (x.θ.boundary.symmetry.mate v)⟫_ℂ
  simpa only [hy', mul_one] using he

private theorem added_absorbs_positive (v : x.H.E) :
    A a hj ((K hj).positive v) = A a hj v := by
  have hp : (K hj).positive ((K hj).positive v) = (K hj).positive v :=
    DFunLike.congr_fun (K hj).positiveProjection.2 v
  have hz : (K hj).positive ((K hj).positive v - v) = 0 := by
    rw [map_sub, hp, sub_self]
  have h : ‖A a hj ((K hj).positive v - v)‖ = 0 := by
    rw [(a.released.completed j hj).addedNorm, hz, norm_zero]
  exact sub_eq_zero.mp (by simpa only [map_sub] using norm_eq_zero.mp h)

private theorem mateLeftBack (v : x.H.E) :
    (K hj).negative (Mate x v) = Mate x ((K hj).positive v) := by
  have h := congrArg (Mate x) (leftMate (hj := hj) (Mate x v))
  have hi : ∀ u : x.H.E, Mate x (Mate x u) = u := x.θ.boundary.symmetry.involutive
  rwa [hi, hi] at h

private def negativeAddedMap : unusedLeftFibre B hj →ₛₗᵢ[starRingEnd ℂ] addedTransverseFibre a hj where
  toFun v := ⟨A a hj (Mate x v.val), Mate x v.val,rfl⟩
  map_add' u v := Subtype.ext (by
    change A a hj (Mate x (u.val + v.val)) = A a hj (Mate x u.val) + A a hj (Mate x v.val)
    rw [map_add, map_add])
  map_smul' z v := Subtype.ext (by
    change A a hj (Mate x (z • v.val)) = (starRingEnd ℂ z) • A a hj (Mate x v.val)
    rw [map_smulₛₗ, map_smul])
  norm_map' v := by
    have hv := (mem_unusedLeftFibre v.val).mp v.property
    change ‖A a hj (Mate x v.val)‖ = ‖v.val‖
    rw [(a.released.completed j hj).addedNorm, ← leftMate (hj := hj), hv]
    exact mate_norm _

private theorem negativeAddedMap_surjective :
    Function.Surjective (negativeAddedMap (a := a) (hj := hj)) := by
  rintro ⟨g,v,rfl⟩
  let p := (K hj).positive v
  have hp : (K hj).positive p = p := DFunLike.congr_fun (K hj).positiveProjection.2 v
  let z : unusedLeftFibre B hj := ⟨Mate x p, (mem_unusedLeftFibre _).mpr
    ((mateLeftBack (hj := hj) p).trans (congrArg (Mate x) hp))⟩
  refine ⟨z,Subtype.ext ?_⟩
  change A a hj (Mate x (Mate x p)) = A a hj v
  rw [show Mate x (Mate x p) = p from x.θ.boundary.symmetry.involutive p]
  exact added_absorbs_positive v

/-- The unused negative multiplicity is antiunitarily the original range of the added
transverse coefficient. No independent counting measure is imposed on its fine labels. -/
def unusedLeftToAdded : unusedLeftFibre B hj ≃ₛₗᵢ[starRingEnd ℂ] addedTransverseFibre a hj :=
  LinearIsometryEquiv.ofSurjective negativeAddedMap negativeAddedMap_surjective

theorem unusedLeftToAdded_apply (v : unusedLeftFibre B hj) :
    (unusedLeftToAdded (a := a) v).val = A a hj (Mate x v.val) := rfl

/-- The native fine-label key cell with the full original centre fibre. -/
def transverseCell (k : ClockAnalysisDilation.Keys B j) : Set (Front.Fine × Space3) :=
  Prod.fst ⁻¹' nativeFineCell k

theorem transverseCell_measurable (k : ClockAnalysisDilation.Keys B j) :
    MeasurableSet (transverseCell k) := measurable_fst (nativeFineCell_measurable k)

private theorem nativeLabel_mem_matched (p : Front.Fine × Space3) (u : ℝ) :
    nativeLabel (p.1,u,p.2) ∈ matchedKeys B j ↔
      p ∈ ⋃ k : ClockAnalysisDilation.Keys B j, transverseCell k := by
  simp only [matchedKeys, mem_iUnion]
  rfl

private theorem enteredSpeed_pos : 0 < clockSpeed B.clock.s j :=
  inv_pos.mpr (Real.rpow_pos_of_pos (pow_pos (by norm_num : 0 < (2 : ℝ)) j) _)

private theorem addedLine_test (v : x.H.E) :
    ∃ (g : LateRange a hj) (l h : ℝ), l < h ∧
      ∀ᵐ p ∂sectionMeasure a (r j), p.2.1 ∈ Ioo l h →
        g.val p = Real.sqrt (clockSpeed B.clock.s j) • A a hj v (p.1,p.2.2) := by
  let s := clockSpeed B.clock.s j
  let d := 3 * Δ B.clock.s j
  let E := Ioo (d + 1) (d + 2)
  let P := (K hj).positive
  let wave := fun t : ℝ => forward 1 (t / s) (r j) • P v
  let y := E.indicator wave
  have hs : 0 < s := enteredSpeed_pos (B := B) (j := j)
  have hWave : Continuous wave := by
    unfold wave forward
    fun_prop
  have hE : MeasurableSet E := measurableSet_Ioo
  have hfin : (volume : Measure ℝ) E ≠ ⊤ := by
    rw [show E = Ioo (d + 1) (d + 2) from rfl, Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hy : MemLp y 2 (volume : Measure ℝ) := by
    refine (memLp_indicator_const 2 hE.nullMeasurableSet (P v) (.inr hfin)).congr_norm
      (hWave.aestronglyMeasurable.indicator hE) (.of_forall fun t => ?_)
    by_cases ht : t ∈ E
    · simp [y, wave, indicator_of_mem ht, norm_smul, forwardNorm]
    · simp [y, indicator_of_notMem ht]
  let W := blockLineCoordinates B.clock j
  let z := W.symm (hy.toLp y)
  have hW : W z = hy.toLp y := W.apply_symm_apply _
  have hz : W z =ᵐ[(volume : Measure ℝ)] y := hW.symm ▸ hy.coeFn_toLp
  have hline : QG.Canonical.BH.LineFibre B.clock j z y := by
    refine ⟨hy, fun u t => ((blockLineCoordinates_lineFibre B.clock j z).2 u t).trans ?_⟩
    apply integral_congr_ae
    exact hz.mono fun p hp =>
      congrArg (fun q => (starRingEnd ℂ) (B.clock.line.Y t p) * ⟪u,q⟫_ℂ) hp
  have hProj : P (P v) = P v := DFunLike.congr_fun (K hj).positiveProjection.2 v
  have hPos : (K hj).positiveJoined z = z := by
    apply W.injective
    change blockLineCoordinates B.clock j ((B.clock.join j).left.pull P z) = W z
    rw [blockLineCoordinates_left]
    apply Lp.ext
    filter_upwards [P.coeFn_compLp' (W z), hz] with t hp ht
    rw [hp, ht]
    by_cases hmem : t ∈ E
    · simp only [y, wave, indicator_of_mem hmem, map_smul, hProj]
    · simp [y, indicator_of_notMem hmem]
  have hCut : cut (B := B) j z = z := by
    apply W.injective
    change blockLineCoordinates B.clock j
      ((B.clock.join j).right.pull (B.clock.line.X.P (Ioi d)) z) = W z
    rw [blockLineCoordinates_position _ _ measurableSet_Ioi]
    apply Lp.ext
    filter_upwards [maskValue_ae (W z) (measurableSet_Ioi (a := d)), hz] with t hp ht
    rw [show mask (measurableSet_Ioi (a := d)) (W z) t = _ from hp]
    by_cases hmem : t ∈ Ioi d
    · rw [indicator_of_mem hmem]
    · have hOutside : t ∉ E := fun he => hmem (show d < t from lt_trans (by linarith) he.1)
      rw [indicator_of_notMem hmem, ht]
      exact (indicator_of_notMem hOutside wave).symm
  let C := a.released.completed j hj
  let g : LateRange a hj := ⟨C.coefficient z, ⟨z, by
    change C.coefficient (cut (B := B) j z) = C.coefficient z
    rw [hCut]⟩⟩
  refine ⟨g, (d + 1) / s, (d + 2) / s, div_lt_div_of_pos_right (by linarith) hs, ?_⟩
  filter_upwards [C.addedLine z y (hPos.symm ▸ hline)] with p hp hu
  have hm : s * p.2.1 ∈ E := ⟨by
    rw [mul_comm]
    exact (div_lt_iff₀ hs).mp hu.1, by
    rw [mul_comm]
    exact (lt_div_iff₀ hs).mp hu.2⟩
  have hphase : forward 1 (-p.2.1) (r j) * forward 1 p.2.1 (r j) = 1 := by
    rw [forward, forward, ← Complex.exp_add]
    ring_nf
    simp
  have htime : s * p.2.1 / s = p.2.1 := by
    rw [mul_comm, mul_div_cancel_right₀ _ hs.ne']
  change C.coefficient ((K hj).positiveJoined z) p = Real.sqrt s •
    A a hj (forward 1 (-p.2.1) (r j) • E.indicator wave (s * p.2.1)) (p.1,p.2.2) at hp
  change C.coefficient z p = Real.sqrt s • A a hj v (p.1,p.2.2)
  rw [hPos, indicator_of_mem hm,
    show wave (s * p.2.1) = forward 1 (s * p.2.1 / s) (r j) • P v from rfl,
    htime, smul_smul, hphase, one_smul, added_absorbs_positive] at hp
  exact hp

/-- Weighted native key support already covers the full original added
transverse range. The test uses that same placement measure, and the
literal late cutoff gives a positive-measure interval of test ages. -/
theorem addedTransverse_covered [SFinite (a.released.placement (r j)).labelMeasure]
    (hKeys : NativeKeySupport a hj) :
    ∀ g ∈ addedTransverseFibre a hj,
      ∀ᵐ p ∂(a.released.placement (r j)).labelMeasure.prod (volume : Measure Space3),
        p ∉ ⋃ k : ClockAnalysisDilation.Keys B j, transverseCell k → g p = 0 := by
  rintro _ ⟨v,rfl⟩
  obtain ⟨g,l,h,hlh,hg⟩ := addedLine_test (a := a) (hj := hj) v
  let μ := (a.released.placement (r j)).labelMeasure
  let _ : SFinite μ := ‹SFinite (a.released.placement (r j)).labelMeasure›
  let ν : Measure ℝ := volume
  let ρ : Measure Space3 := volume
  have hm : MeasurePreserving (fun q : (Front.Fine × Space3) × ℝ => (q.1.1,q.2,q.1.2))
      ((μ.prod ρ).prod ν) (sectionMeasure a (r j)) :=
    ((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := ρ) (ν := ν))).comp
      (measurePreserving_prodAssoc μ ρ ν)
  have he := hm.quasiMeasurePreserving.ae hg
  have hk := hm.quasiMeasurePreserving.ae (nativeKeySupport_iff_ae.mp hKeys g)
  filter_upwards [Measure.ae_ae_of_ae_prod he, Measure.ae_ae_of_ae_prod hk] with p hp hpk hn
  by_contra hNonzero
  have hscalar : Real.sqrt (clockSpeed B.clock.s j) ≠ 0 :=
    (Real.sqrt_pos.mpr (enteredSpeed_pos (B := B) (j := j))).ne'
  have hh : ∀ᵐ u ∂ν, u ∉ Ioo l h := by
    filter_upwards [hp, hpk] with u hu huk him
    have hzero := huk (fun hm => hn ((nativeLabel_mem_matched p u).mp hm))
    have hx := (hu him).symm.trans hzero
    exact hNonzero ((smul_eq_zero.mp hx).resolve_left hscalar)
  have hil : ν (Ioo l h) = 0 := by
    have he := ae_iff.mp hh
    change ν {u | ¬ u ∉ Ioo l h} = 0 at he
    rw [show {u | ¬ u ∉ Ioo l h} = Ioo l h from Set.ext fun _ => not_not] at he
    exact he
  exact ((Real.volume_Ioo (a := l) (b := h)).trans_ne (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlh)).ne') hil

/-- Localization on the original added transverse range would give
key slices on exactly the native fine-label cells. The two properties
retain the full carrier and require that every literal key mask
reduces that range. -/
structure AddedTransverseKeySupport (a : QG.Canonical.BH.Inputs B)
    (hj : B.clock.s.floor ≤ j) : Prop where
  reduces : ∀ k : ClockAnalysisDilation.Keys B j, ∀ g ∈ addedTransverseFibre a hj,
    mask (transverseCell_measurable k) g ∈ addedTransverseFibre a hj
  covered : ∀ g ∈ addedTransverseFibre a hj,
    ∀ᵐ p ∂(a.released.placement (r j)).labelMeasure.prod (volume : Measure Space3),
      p ∉ ⋃ k : ClockAnalysisDilation.Keys B j, transverseCell k → g p = 0

/-- With weighted native support, stability under the original key
masks is the remaining condition on the added transverse range. -/
theorem addedTransverseKeySupport_of_reduces [SFinite (a.released.placement (r j)).labelMeasure]
    (hKeys : NativeKeySupport a hj)
    (hReduce : ∀ k : ClockAnalysisDilation.Keys B j, ∀ g ∈ addedTransverseFibre a hj,
      mask (transverseCell_measurable k) g ∈ addedTransverseFibre a hj) :
    AddedTransverseKeySupport a hj := ⟨hReduce, addedTransverse_covered hKeys⟩

end QG.Scalar.Microscopic.ReleasedClockResolution
