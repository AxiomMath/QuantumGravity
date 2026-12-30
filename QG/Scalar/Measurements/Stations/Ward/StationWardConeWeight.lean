import QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi

/-! Lightlike cutoffs for the equatorial energy estimates. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

open private seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi

set_option backward.isDefEq.respectTransparency false in
theorem stationWardConeWeight {a b d l : ℝ} (_hl : 0 < l)
    (hab : a + l < b) (hbd : b + l < d) :
    ∃ u v : ℝ × ℝ → ℝ, ContDiff ℝ 1 u ∧ ContDiff ℝ 1 v ∧
      (∀ p, u p ∈ Icc (0:ℝ) 1 ∧ v p ∈ Icc (0:ℝ) 1 ∧
        |radialSliceDeriv u p| ≤ angularSliceDeriv u p ∧
        |radialSliceDeriv v p| ≤ -angularSliceDeriv v p) ∧
      (∀ r ≤ a, u (0,r) = 1 ∧ v (0,r) = 0) ∧
      (∀ t ∈ Icc 0 l, u (t,b) = 0 ∧ v (t,b) = 1 ∧ v (t,d) = 0) := by
  have hInner : 0 < b - l - a := by linarith
  have hOuter : 0 < d - b - l := by linarith
  let fall (x : ℝ) := Real.smoothTransition ((b - l - x) / (b - l - a))
  let rise (x : ℝ) := Real.smoothTransition ((x - a) / (b - l - a))
  let rim (x : ℝ) := Real.smoothTransition ((d - x) / (d - b - l))
  let u (p : ℝ × ℝ) := fall (p.2 - p.1)
  let left (p : ℝ × ℝ) := rise (p.2 - p.1)
  let right (p : ℝ × ℝ) := rim (p.2 + p.1)
  let v (p : ℝ × ℝ) := left p * right p
  have hFall : ContDiff ℝ 1 fall :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hRise : ContDiff ℝ 1 rise :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hRim : ContDiff ℝ 1 rim :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hFallAnti : Antitone fall := fun _ _ h => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_left h _) hInner.le)
  have hRiseMono : Monotone rise := fun _ _ h => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right h _) hInner.le)
  have hRimAnti : Antitone rim := fun _ _ h => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_left h _) hOuter.le)
  have hDiff : ContDiff ℝ 1 (fun p : ℝ × ℝ => p.2 - p.1) := contDiff_snd.sub contDiff_fst
  have hu : ContDiff ℝ 1 u := hFall.comp hDiff
  have hLeft : ContDiff ℝ 1 left := hRise.comp hDiff
  have hRight : ContDiff ℝ 1 right := hRim.comp (contDiff_snd.add contDiff_fst)
  have hv : ContDiff ℝ 1 v := hLeft.mul hRight
  have hOutgoing (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (p : ℝ × ℝ) :
      angularSliceDeriv (fun q : ℝ × ℝ => f (q.2 - q.1)) p = -deriv f (p.2 - p.1) ∧
        radialSliceDeriv (fun q : ℝ × ℝ => f (q.2 - q.1)) p = deriv f (p.2 - p.1) := by
    have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ => f (q.2 - q.1)) p :=
      (hf.comp hDiff).differentiable_one p
    have hf' := (hf.differentiable_one (p.2 - p.1)).hasDerivAt
    constructor
    · apply (seedUpper_sliceU hd).unique
      simpa only [Function.comp_def, Pi.sub_apply, zero_sub, mul_neg, mul_one] using hf'.comp p.1
        ((hasDerivAt_const p.1 p.2).sub (hasDerivAt_id' p.1))
    · apply (seedUpper_sliceR hd).unique
      simpa only [Function.comp_def, Pi.sub_apply, sub_zero, mul_one] using hf'.comp p.2
        ((hasDerivAt_id' p.2).sub (hasDerivAt_const p.2 p.1))
  have hRightSlices (p : ℝ × ℝ) :
      angularSliceDeriv right p = deriv rim (p.2 + p.1) ∧
        radialSliceDeriv right p = deriv rim (p.2 + p.1) := by
    have hd : DifferentiableAt ℝ right p := hRight.differentiable_one p
    have hf' := (hRim.differentiable_one (p.2 + p.1)).hasDerivAt
    constructor
    · apply (seedUpper_sliceU hd).unique
      simpa only [Function.comp_def, Pi.add_apply, zero_add, mul_one] using hf'.comp p.1
        ((hasDerivAt_const p.1 p.2).add (hasDerivAt_id' p.1))
    · apply (seedUpper_sliceR hd).unique
      simpa only [Function.comp_def, Pi.add_apply, add_zero, mul_one] using hf'.comp p.2
        ((hasDerivAt_id' p.2).add (hasDerivAt_const p.2 p.1))
  refine ⟨u, v, hu, hv, ?_, ?_, ?_⟩
  · intro p
    have hRange (x : ℝ) : Real.smoothTransition x ∈ Icc (0:ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
    have hL : left p ∈ Icc (0:ℝ) 1 := hRange _
    have hR : right p ∈ Icc (0:ℝ) 1 := hRange _
    refine ⟨hRange _, ⟨mul_nonneg hL.1 hR.1, ?_⟩, ?_, ?_⟩
    · exact (mul_le_of_le_one_left hR.1 hL.2).trans hR.2
    · obtain ⟨ht, hx⟩ := hOutgoing fall hFall p
      change angularSliceDeriv u p = _ at ht
      change radialSliceDeriv u p = _ at hx
      rw [ht, hx, abs_of_nonpos hFallAnti.deriv_nonpos]
    · have hLd : DifferentiableAt ℝ left p := hLeft.differentiable_one p
      have hRd : DifferentiableAt ℝ right p := hRight.differentiable_one p
      have hVd : DifferentiableAt ℝ v p := hv.differentiable_one p
      have ht := (seedUpper_sliceU hVd).unique ((seedUpper_sliceU hLd).mul (seedUpper_sliceU hRd))
      have hx := (seedUpper_sliceR hVd).unique ((seedUpper_sliceR hLd).mul (seedUpper_sliceR hRd))
      obtain ⟨hlt, hlx⟩ := hOutgoing rise hRise p
      change angularSliceDeriv left p = _ at hlt
      change radialSliceDeriv left p = _ at hlx
      obtain ⟨hrt, hrx⟩ := hRightSlices p
      have hRise' : 0 ≤ deriv rise (p.2 - p.1) := hRiseMono.deriv_nonneg
      have hRim' : deriv rim (p.2 + p.1) ≤ 0 := hRimAnti.deriv_nonpos
      change angularSliceDeriv v p =
        angularSliceDeriv left p * right p + left p * angularSliceDeriv right p at ht
      change radialSliceDeriv v p =
        radialSliceDeriv left p * right p + left p * radialSliceDeriv right p at hx
      rw [ht, hx, hlt, hlx, hrt, hrx, abs_le]
      constructor <;> nlinarith only [mul_nonneg hRise' hR.1, mul_nonpos_of_nonneg_of_nonpos hL.1 hRim']
  · intro r hr
    constructor
    · change fall (r - 0) = 1
      apply Real.smoothTransition.one_of_one_le
      apply (le_div_iff₀ hInner).2
      linarith
    · change rise (r - 0) * rim (r + 0) = 0
      have hZero : rise (r - 0) = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hInner.le)
      rw [hZero, zero_mul]
  · intro t ht
    refine ⟨?_, ?_, ?_⟩
    · change fall (b - t) = 0
      exact Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith only [ht.2]) hInner.le)
    · change rise (b - t) * rim (b + t) = 1
      have hRiseOne : rise (b - t) = 1 := Real.smoothTransition.one_of_one_le
        ((le_div_iff₀ hInner).2 (by linarith only [ht.2]))
      have hRimOne : rim (b + t) = 1 := Real.smoothTransition.one_of_one_le
        ((le_div_iff₀ hOuter).2 (by linarith only [ht.2]))
      rw [hRiseOne, hRimOne, one_mul]
    · change rise (d - t) * rim (d + t) = 0
      have hZero : rim (d + t) = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith only [ht.1]) hOuter.le)
      rw [hZero, mul_zero]

end QG.Scalar.Measurements.Stations
