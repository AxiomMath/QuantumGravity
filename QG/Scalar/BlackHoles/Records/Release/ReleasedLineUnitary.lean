import QG.Scalar.BlackHoles.Records.Release.ReleasedTranslatedProfile
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Identify the installed joined position fibre with the vector-valued
whole-line Lebesgue space, using the actual native scalar coordinate. -/

noncomputable section

open MeasureTheory Set QG.Recognition QG.ScalarModel QG.ScalarModel.Null QG.Witness
open QG.ScalarModel.BH hiding HighClock LineFibre
open QG.Canonical.BH
open scoped Classical ComplexConjugate InnerProductSpace ENNReal

namespace QG.Scalar.Records

open private lineFibre_right_position from QG.Scalar.BlackHoles.Records.Release.ReleasedShiftTail
open private ofReal_norm_sq_L2 from QG.Scalar.BlackHoles.Records.Release.ReleasedArrivalComparison

private instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

variable {c : Constants} {x : Realized c} {f : Factors x} {J : ℝ}

private def scalarRow (L : Line) (a : L.H.E) : Lp ℂ 2 (volume : Measure ℝ) :=
  (L.inner a a).1.toLp (L.Y a)

private theorem scalarRow_ae (L : Line) (a : L.H.E) :
    scalarRow L a =ᵐ[volume] L.Y a := (L.inner a a).1.coeFn_toLp

private def vectorRow (L : Line) (u : x.H.E) (a : L.H.E) : Lp x.H.E 2 (volume : Measure ℝ) :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight u).compLp (scalarRow L a)

private theorem vectorRow_ae (L : Line) (u : x.H.E) (a : L.H.E) :
    vectorRow L u a =ᵐ[volume] fun q => L.Y a q • u := by
  filter_upwards [((ContinuousLinearMap.id ℂ ℂ).smulRight u).coeFn_compLp' (scalarRow L a),
    scalarRow_ae L a] with q hq ha
  change vectorRow L u a q = _ at hq
  rw [hq]
  change scalarRow L a q • u = _
  rw [ha]

private theorem vectorRow_inner (L : Line) (u : x.H.E) (a : L.H.E) (g : Lp x.H.E 2 (volume : Measure ℝ)) :
    ⟪vectorRow L u a, g⟫_ℂ = ∫ q, conj (L.Y a q) * ⟪u, g q⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [vectorRow_ae L u a] with q hq
  rw [hq, inner_smul_left]

/-- The installed joined clock is unitary to the whole Lebesgue line.
The characterization uses the exact `LineFibre` from the readout law. -/
theorem exists_releaseLineUnitary (clock : HighClock x f J) (j : ℕ) :
    ∃ U : Unitary (clock.H j) (.mk (Lp x.H.E 2 (volume : Measure ℝ))),
      ∀ (v : (clock.H j).E) (g : ℝ → x.H.E) (hg : MemLp g 2 volume),
        LineFibre clock j v g ↔ U v = hg.toLp g := by
  let L := clock.line
  let W := clock.join j
  let a (p : x.H.E × L.H.E) := W.pair p.1 p.2
  let b (p : x.H.E × L.H.E) := vectorRow L p.1 p.2
  have hGram : Matrix.gram ℂ b = Matrix.gram ℂ a := by
    ext p q
    rw [Matrix.gram_apply, Matrix.gram_apply, W.inner]
    change ⟪vectorRow L p.1 p.2, vectorRow L q.1 q.2⟫_ℂ = _
    rw [vectorRow_inner, (L.inner p.2 q.2).2, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [vectorRow_ae L q.1 q.2] with y hy
    rw [hy, inner_smul_right]
    ring
  let V := (Finsupp.linearCombination ℂ b).extendOfIsometry (pairTotal W)
    (QG.Registration.combination_norm hGram)
  have hV (u : x.H.E) (z : L.H.E) :
      V (W.pair u z) = vectorRow L u z := by
    have he := LinearMap.extendOfIsometry_eq (Finsupp.linearCombination ℂ b) (pairTotal W)
      (QG.Registration.combination_norm hGram) (Finsupp.single (u, z) 1)
    simpa only [Finsupp.linearCombination_single, one_smul] using he
  have hSurj : Function.Surjective V := by
    intro g
    apply Lp.induction (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (fun y => y ∈ Set.range V) _ _ V.isometry.isClosedEmbedding.isClosed_range g
    · intro u S hS hμ
      let y : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 hS hμ.ne 1
      obtain ⟨z, hz⟩ := L.complete y (Lp.memLp y)
      refine ⟨W.pair u z, ?_⟩
      rw [hV, Lp.simpleFunc.coe_indicatorConst]
      apply Lp.ext
      filter_upwards [vectorRow_ae L u z, hz,
        indicatorConstLp_coeFn (p := 2) (hs := hS) (hμs := hμ.ne) (c := (1 : ℂ)),
        indicatorConstLp_coeFn (p := 2) (hs := hS) (hμs := hμ.ne) (c := u)]
        with q hq hz hy hu
      change y q = _ at hy
      rw [hq, hz, hy, hu]
      by_cases h : q ∈ S <;> simp [h]
    · intro g₁ g₂ _ _ _ h₁ h₂
      obtain ⟨u₁, hu₁⟩ := h₁
      obtain ⟨u₂, hu₂⟩ := h₂
      exact ⟨u₁ + u₂, by rw [map_add, hu₁, hu₂]⟩
  let U := LinearIsometryEquiv.ofSurjective V hSurj
  refine ⟨U, fun v g hg => ?_⟩
  have hTest (u : x.H.E) (z : L.H.E) :
      ⟪V (W.pair u z), hg.toLp g⟫_ℂ = ∫ q, conj (L.Y z q) * ⟪u, g q⟫_ℂ := by
    rw [hV, vectorRow_inner]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with q hq
    rw [hq]
  constructor
  · intro hv
    change V v = hg.toLp g
    have he : v = U.symm (hg.toLp g) := by
      apply eqByTotal (pairTotal W)
      rintro ⟨u, z⟩
      change ⟪W.pair u z, v⟫_ℂ = ⟪W.pair u z, U.symm (hg.toLp g)⟫_ℂ
      rw [hv.2]
      rw [← U.inner_map_map (W.pair u z) (U.symm (hg.toLp g)), U.apply_symm_apply]
      exact (hTest u z).symm
    exact (congrArg U he).trans (U.apply_symm_apply _)
  · intro h
    refine ⟨hg, fun u z => ?_⟩
    rw [← U.inner_map_map, h]
    exact hTest u z


/-- The loss of the positive projection is exactly the squared mass
at or below the cutoff in the uncut Lebesgue profile. -/
theorem release_positive_projection_error {w : Field x} {F : Barrier}
    (B : QG.Canonical.BH.System w f J F) (j : ℕ)
    (cut : ℝ) {v : (B.clock.H j).E} {g : ℝ → x.H.E}
    (hg : LineFibre B.clock j v g) :
    ENNReal.ofReal (‖(B.clock.join j).right.pull (B.clock.line.X.P (Ioi cut)) v - v‖ ^ 2) =
      ∫⁻ q in Iic cut, ENNReal.ofReal (‖g q‖ ^ 2) := by
  let clock := B.clock
  let P := (clock.join j).right.pull (clock.line.X.P (Ioi cut))
  obtain ⟨U, hU⟩ := exists_releaseLineUnitary clock j
  have hCut : LineFibre clock j (P v) ((Ioi cut).indicator g) :=
    lineFibre_right_position j hg measurableSet_Ioi
  have hUv := (hU v g hg.1).mp hg
  have hUP := (hU (P v) _ hCut.1).mp hCut
  change ENNReal.ofReal (‖P v - v‖ ^ 2) = _
  rw [← U.norm_map (P v - v), map_sub, hUP, hUv, ofReal_norm_sq_L2,
    ← lintegral_indicator measurableSet_Iic]
  apply lintegral_congr_ae
  filter_upwards [hCut.1.coeFn_toLp, hg.1.coeFn_toLp,
    Lp.coeFn_sub (hCut.1.toLp ((Ioi cut).indicator g)) (hg.1.toLp g)] with q hq hp hsub
  rw [hsub, Pi.sub_apply, hq, hp]
  by_cases h : q ≤ cut
  · rw [indicator_of_mem (show q ∈ Iic cut from h),
      indicator_of_notMem (show q ∉ Ioi cut from not_lt.mpr h), zero_sub, norm_neg]
  · rw [indicator_of_notMem (show q ∉ Iic cut from h),
      indicator_of_mem (show q ∈ Ioi cut from lt_of_not_ge h), sub_self, norm_zero]
    norm_num

/-- The native positive projection is a contraction on joined columns. -/
theorem release_positive_projection_norm_le (clock : HighClock x f J) (j : ℕ) (cut : ℝ) :
    ‖(clock.join j).right.pull (clock.line.X.P (Ioi cut))‖ ≤ 1 := by
  refine (QG.Witness.pullNorm (clock.join j).right.toOperation _).trans ?_
  rw [← boundedInd clock.line.X measurableSet_Ioi]
  refine boundedNorm _ (indBB measurableSet_Ioi) zero_le_one ?_
  intro q
  by_cases hq : q ∈ Ioi cut <;> simp [ind, hq]

end QG.Scalar.Records
