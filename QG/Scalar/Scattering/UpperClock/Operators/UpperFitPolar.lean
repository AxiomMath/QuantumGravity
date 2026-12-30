import QG.Scalar.Scattering.UpperClock.Operators.UpperFitSpectral
import QG.Canonical.CellFrame
import QG.Spectral.Continuous

/-! The good-overlap partial isometry in a fitted upper cell and the two
defect bounds before the radial reserve is used to complete it. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Classical

namespace QG.Canonical.UpperClock
open ScalarModel Recognition QG.Scalar.Scattering
open private boundedSub bbSub from QG.Spectral.Continuous

variable {H : Hilbert}

private theorem overlap_selfAdjoint (X Z : Op H) (hX : CellFrame.IsProjection X)
    (hZ : CellFrame.IsProjection Z) : IsSelfAdjoint (X * Z * X) := by
  change star (X * Z * X) = X * Z * X
  rw [star_mul, star_mul, hX.1.star_eq, hZ.1.star_eq, mul_assoc]

private def overlapResolution (X Z : Op H) (hX : CellFrame.IsProjection X)
    (hZ : CellFrame.IsProjection Z) : Spectral H (spectrum ℂ (X * Z * X)) :=
  (exists_fitOverlap_spectral _ (overlap_selfAdjoint X Z hX hZ)).choose

private theorem overlapResolution_coordinate (X Z : Op H) (hX : CellFrame.IsProjection X)
    (hZ : CellFrame.IsProjection Z) :
    (overlapResolution X Z hX hZ).bounded Subtype.val = X * Z * X :=
  (exists_fitOverlap_spectral _ (overlap_selfAdjoint X Z hX hZ)).choose_spec

private theorem overlap_real {T : Op H} (hT : IsSelfAdjoint T) (z : spectrum ℂ T) :
    ((z.val.re : ℝ) : ℂ) = z.val := hT.spectrumRestricts.rightInvOn z.property

private abbrev overlapEvent {T : Op H} (a : ℝ) : Set (spectrum ℂ T) :=
  {z | a ≤ z.val.re}

private theorem overlapEvent_measurable (T : Op H) (a : ℝ) :
    MeasurableSet (overlapEvent (T := T) a) :=
  measurableSet_le measurable_const (Complex.measurable_re.comp measurable_subtype_coe)

private def overlapInverseRoot {T : Op H} (a : ℝ) (z : spectrum ℂ T) : ℂ :=
  if z ∈ overlapEvent a then ((Real.sqrt z.val.re)⁻¹ : ℝ) else 0

private theorem overlapInverseRoot_bb {T : Op H} {a : ℝ} (ha : 0 < a) :
    IsBoundedBorel (overlapInverseRoot (T := T) a) := by
  refine ⟨Measurable.ite (overlapEvent_measurable T a) (Complex.measurable_ofReal.comp
    ((Real.continuous_sqrt.measurable.comp (Complex.measurable_re.comp measurable_subtype_coe)).inv))
    measurable_const, (Real.sqrt a)⁻¹, fun z => ?_⟩
  by_cases hz : z ∈ overlapEvent a
  · rw [overlapInverseRoot, ite_eq_left hz, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_anti₀ (Real.sqrt_pos_of_pos ha) (Real.sqrt_le_sqrt hz)
  · rw [overlapInverseRoot, ite_eq_right hz, norm_zero]
    positivity

/-- The retained initial projection of the prescribed upper cell polar. -/
def goodOverlap (X Z : Op H) (hX : CellFrame.IsProjection X)
    (hZ : CellFrame.IsProjection Z) (a : ℝ) : Op H :=
  (overlapResolution X Z hX hZ).P (overlapEvent a)

/-- The cell partial isometry on the high-overlap input space. -/
def fittedPartial (X Z : Op H) (hX : CellFrame.IsProjection X)
    (hZ : CellFrame.IsProjection Z) (a : ℝ) : Op H :=
  Z * X * (overlapResolution X Z hX hZ).bounded (overlapInverseRoot a)

theorem goodOverlap_projection (X Z : Op H) (hX : CellFrame.IsProjection X)
    (hZ : CellFrame.IsProjection Z) (a : ℝ) : CellFrame.IsProjection (goodOverlap X Z hX hZ a) := by
  let S := overlapResolution X Z hX hZ
  let E := overlapEvent (T := X*Z*X) a
  have hE := overlapEvent_measurable (X*Z*X) a
  exact ⟨S.symm E hE, (S.inter E E hE hE).symm.trans (congrArg S.P (inter_self E))⟩

private theorem bounded_overlapCoordinate (X Z : Op H) :
    IsBoundedBorel (Subtype.val : spectrum ℂ (X * Z * X) → ℂ) := by
  let : CompactSpace (spectrum ℂ (X*Z*X)) := isCompact_iff_compactSpace.mp
    (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℂ) (X*Z*X))
  let g : C(spectrum ℂ (X*Z*X), ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  exact ⟨measurable_subtype_coe, ‖g‖, ContinuousMap.norm_coe_le_norm g⟩

theorem fittedPartial_initial (X Z : Op H) (hX : CellFrame.IsProjection X)
    (hZ : CellFrame.IsProjection Z) {a : ℝ} (ha : 0 < a) :
    (fittedPartial X Z hX hZ a).adjoint * fittedPartial X Z hX hZ a =
      goodOverlap X Z hX hZ a := by
  let T := X * Z * X
  let S := overlapResolution X Z hX hZ
  let f := overlapInverseRoot (T := T) a
  let B := S.bounded f
  have hf := overlapInverseRoot_bb (T := T) ha
  have hu := bounded_overlapCoordinate X Z
  have hB : star B = B := by
    change B.adjoint = B
    rw [boundedAdj S hf]
    congr 1
    funext z
    change conj (overlapInverseRoot a z) = overlapInverseRoot a z
    by_cases h : z ∈ overlapEvent a
    · rw [overlapInverseRoot, ite_eq_left h, Complex.conj_ofReal]
    · rw [overlapInverseRoot, ite_eq_right h, map_zero]
  have hcomp : B * T * B = S.P (overlapEvent a) := by
    have hprod : f * (Subtype.val * f) = ind (overlapEvent a) := by
      funext z
      simp only [Pi.mul_apply]
      by_cases hz : z ∈ overlapEvent a
      · have hpos : 0 < z.val.re := ha.trans_le hz
        have hroot : Real.sqrt z.val.re ≠ 0 := (Real.sqrt_pos_of_pos hpos).ne'
        rw [show f z = ((Real.sqrt z.val.re)⁻¹ : ℝ) from ite_eq_left hz,
          ← overlap_real (overlap_selfAdjoint X Z hX hZ) z, ← Complex.ofReal_mul,
          ← Complex.ofReal_mul, ind, Set.indicator_of_mem hz]
        change (( (√z.val.re)⁻¹ * (z.val.re * (√z.val.re)⁻¹) : ℝ) : ℂ) = 1
        have hsq : √z.val.re * √z.val.re = z.val.re := Real.mul_self_sqrt hpos.le
        have he : (√z.val.re)⁻¹ * (z.val.re * (√z.val.re)⁻¹) = 1 := by
          calc
            _ = (√z.val.re)⁻¹ * ((√z.val.re * √z.val.re) * (√z.val.re)⁻¹) :=
              congrArg (fun t : ℝ => (√z.val.re)⁻¹ * (t * (√z.val.re)⁻¹)) hsq.symm
            _ = ((√z.val.re)⁻¹ * √z.val.re) * (√z.val.re * (√z.val.re)⁻¹) := by ring
            _ = _ := by simp [hroot]
        rw [he, Complex.ofReal_one]
      · simp [f, overlapInverseRoot, hz, ind]
    apply ContinuousLinearMap.ext
    intro v
    change S.bounded f (T (S.bounded f v)) = _
    have he : T (S.bounded f v) = S.bounded Subtype.val (S.bounded f v) :=
      DFunLike.congr_fun (overlapResolution_coordinate X Z hX hZ).symm _
    rw [he, boundedMul S hu hf, boundedMul S hf (bbMul hu hf), hprod,
      boundedInd S (overlapEvent_measurable T a)]
  change star (Z * X * B) * (Z * X * B) = _
  rw [star_mul, star_mul, hB, hX.1.star_eq, hZ.1.star_eq]
  calc
    _ = B * (X * (Z * Z) * X) * B := by simp only [mul_assoc]
    _ = B * T * B := by rw [hZ.2]
    _ = _ := hcomp

theorem fittedPartial_final_le (X Z : Op H) (hX : CellFrame.IsProjection X)
    (hZ : CellFrame.IsProjection Z) (a : ℝ) :
    Z * fittedPartial X Z hX hZ a = fittedPartial X Z hX hZ a := by
  simp only [fittedPartial, ← mul_assoc, hZ.2]

private def overlapDefect {T : Op H} (a : ℝ) (root : Bool) (z : spectrum ℂ T) : ℂ :=
  if z ∈ overlapEvent a then
    if root then ((Real.sqrt z.val.re * (1 + Real.sqrt z.val.re))⁻¹ : ℝ) else 0
  else (-(1 - z.val.re)⁻¹ : ℝ)

private theorem overlapDefect_bb {T : Op H} {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (root : Bool) :
    IsBoundedBorel (overlapDefect (T := T) a root) := by
  let s (z : spectrum ℂ T) := Real.sqrt z.val.re
  have hS : Measurable s := Real.continuous_sqrt.measurable.comp (Complex.measurable_re.comp measurable_subtype_coe)
  let C := max (Real.sqrt a)⁻¹ (1-a)⁻¹
  refine ⟨Measurable.ite (overlapEvent_measurable T a) ?_ (Complex.measurable_ofReal.comp
    ((measurable_const.sub (Complex.measurable_re.comp measurable_subtype_coe)).inv.neg)),
    C, fun z => ?_⟩
  · cases root
    · exact measurable_const
    · exact Complex.measurable_ofReal.comp ((hS.mul (hS.const_add 1)).inv)
  · by_cases hz : z ∈ overlapEvent a
    · have hs : 0 < Real.sqrt a := Real.sqrt_pos_of_pos ha.1
      have hs' := Real.sqrt_le_sqrt hz
      have h0 : 0 ≤ s z := Real.sqrt_nonneg _
      cases root
      · simp only [overlapDefect, hz, ite_true, Bool.false_eq_true, ite_false, norm_zero, C]
        exact (inv_nonneg.mpr hs.le).trans (le_max_left _ _)
      · rw [overlapDefect, ite_eq_left hz, ite_eq_left rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        apply le_trans _ (le_max_left _ _)
        apply inv_anti₀ hs (hs'.trans _)
        nlinarith [sq_nonneg (s z)]
    · have hz' : z.val.re < a := lt_of_not_ge hz
      rw [overlapDefect, ite_eq_right hz, Complex.norm_real, norm_neg,
        Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [ha.2]))]
      exact (inv_anti₀ (by linarith [ha.2]) (by linarith)).trans (le_max_right _ _)

private theorem overlapDefect_eq {T : Op H} (hT : IsSelfAdjoint T) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (root : Bool) :
    (if root then overlapInverseRoot (T := T) a else ind (overlapEvent a)) - 1 =
      overlapDefect a root * (1 - Subtype.val) := by
  funext z
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
  rw [← overlap_real hT z]
  by_cases hz : z ∈ overlapEvent a
  · have hpos := ha.1.trans_le hz
    have hs : 0 < Real.sqrt z.val.re := Real.sqrt_pos_of_pos hpos
    cases root
    · simp [overlapDefect, ind, hz]
    · simp only [overlapDefect, overlapInverseRoot, hz, ite_true]
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
        ← Complex.ofReal_mul]
      congr 1
      field_simp [hs.ne', (show 0 < 1 + Real.sqrt z.val.re by positivity).ne']
      nlinarith [Real.sq_sqrt hpos.le]
  · have hz' : z.val.re < a := lt_of_not_ge hz
    have hn : 1 - z.val.re ≠ 0 := (sub_pos.mpr (hz'.trans ha.2)).ne'
    have hne : 1 - (z.val.re : ℂ) ≠ 0 := by exact_mod_cast hn
    cases root <;> simp [overlapDefect, overlapInverseRoot, ind, hz, inv_mul_cancel₀ hne]

/-- The two cut and polar defects factor through the exact overlap defect
on the whole Hilbert space. The multiplier is bounded uniformly in the
vector, for each fixed cut in the open unit interval. -/
theorem fittedOverlap_defects (X Z : Op H) (hX : CellFrame.IsProjection X)
    (hZ : CellFrame.IsProjection Z) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    let S := overlapResolution X Z hX hZ
    let B := S.bounded (overlapInverseRoot a)
    ∃ C ≥ (0 : ℝ), ∀ v : H.E,
      ‖goodOverlap X Z hX hZ a v - v‖ ≤ C * ‖v - (X*Z*X) v‖ ∧
      ‖B v - v‖ ≤ C * ‖v - (X*Z*X) v‖ := by
  dsimp only
  let T := X*Z*X
  let S := overlapResolution X Z hX hZ
  let C₀ := S.bounded (overlapDefect a false)
  let C₁ := S.bounded (overlapDefect a true)
  refine ⟨max ‖C₀‖ ‖C₁‖, (norm_nonneg C₀).trans (le_max_left _ _), fun v => ?_⟩
  have h (root : Bool) :
      S.bounded (if root then overlapInverseRoot a else ind (overlapEvent a)) v - v =
        S.bounded (overlapDefect a root) (v - T v) := by
    have hf : IsBoundedBorel (if root then overlapInverseRoot (T := T) a else ind (overlapEvent a)) := by
      cases root
      · exact indBB (overlapEvent_measurable T a)
      · exact overlapInverseRoot_bb ha.1
    have hu := bounded_overlapCoordinate X Z
    have he : S.bounded Subtype.val v = T v :=
      DFunLike.congr_fun (overlapResolution_coordinate X Z hX hZ) _
    calc
      _ = S.bounded ((if root then overlapInverseRoot a else ind (overlapEvent a)) - 1) v := by
        rw [boundedSub S hf bbOne, boundedOne S v]
      _ = _ := by
        rw [overlapDefect_eq (overlap_selfAdjoint X Z hX hZ) ha,
          ← boundedMul S (overlapDefect_bb ha root) (bbSub bbOne hu),
          boundedSub S bbOne hu, boundedOne S v, he]
  have h0 := h false
  have h1 := h true
  have he : goodOverlap X Z hX hZ a v = S.bounded (ind (overlapEvent a)) v :=
    DFunLike.congr_fun (boundedInd S (overlapEvent_measurable T a)).symm v
  change ‖goodOverlap X Z hX hZ a v - v‖ ≤ _ ∧ ‖S.bounded (overlapInverseRoot a) v - v‖ ≤ _
  rw [he, show S.bounded (ind (overlapEvent a)) v - v = C₀ (v-T v) from h0,
    show S.bounded (overlapInverseRoot a) v - v = C₁ (v-T v) from h1]
  exact ⟨(C₀.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    (C₁.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

end QG.Canonical.UpperClock
