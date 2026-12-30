import QG.Scalar.Scattering.LateTime.Groups.LateSphereShift

/-! Cancellation for the discarded interval of a radial principal-value arm. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private late_sphere_step from QG.Scalar.Scattering.LateTime.Groups.LateSphereShift
open private clusterSphere_cis_norm clusterSphere_cis_continuous
  from QG.Scalar.Scattering.Clustering.ClusterSphere

private local instance : IsFiniteMeasure phaseTwo :=
  ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩

/-- The linear phase cancels on each translated sphere in the interior.
Only the two endpoint strips require the full amplitude bound. -/
theorem late_group_interval {δ h η D : ℝ} {e : ℝ → ℝ} {f : ℝ → ℂ}
    (hδ : δ ∈ Ioc (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) η) (hη : η ≤ 1)
    (hD : 0 ≤ D) (he : Measurable e) (hf : Measurable f)
    (hb : ∀ r ∈ Icc δ 1, ‖f r‖ ≤ D)
    (hd : ∀ r ∈ Icc δ 1, ∀ s ∈ Icc δ 1, |r-s| ≤ h → ‖f r - f s‖ ≤ D*η)
    (hm : ∀ r ∈ Icc δ 1, f r ≠ 0 → ∃ w : ℝ, 1 ≤ |w| * η ∧
      ∀ u : ℝ, |u| ≤ 1 → |e (r+h*u) - e r - w*u| ≤ η) :
    ‖∫ r in δ..1, cis (e r) * f r‖ ≤ 16*D*η := by
  have hη₀ : 0 ≤ η := hh.1.le.trans hh.2
  have hh₁ : h ≤ 1 := hh.2.trans hη
  have hDη : D*η ≤ 3*D*η := by nlinarith only [mul_nonneg hD hη₀]
  let T := Ioc δ 1
  let A := Icc (δ-h) (δ+h)
  let B := Icc (1-h) (1+h)
  let U := Icc (-1 : ℝ) 2
  let q (a : Angle) := ⟪axis 0,a.val⟫_ℝ
  let shift (a : Angle) := h * q a
  have haxis : ‖(axis 0 : Space3)‖ = 1 := by simp [axis]
  have hq (a : Angle) : |q a| ≤ 1 := by
    simpa only [q, haxis, mem_sphere_zero_iff_norm.mp a.property, one_mul] using
      abs_real_inner_le_norm (axis 0) a.val
  have hshift (a : Angle) : |shift a| ≤ h := by
    change |h * q a| ≤ h
    rw [abs_mul, abs_of_pos hh.1]
    exact mul_le_of_le_one_right hh.1.le (hq a)
  let H := T.indicator (fun r => cis (e r) * f r)
  let G (z : Angle × ℝ) := H (z.2 + shift z.1)
  have hHm : Measurable H :=
    ((clusterSphere_cis_continuous.measurable.comp he).mul hf).indicator measurableSet_Ioc
  have hGm : Measurable G :=
    hHm.comp (measurable_snd.add (measurable_const.mul
      (measurable_const.inner (measurable_subtype_coe.comp measurable_fst))))
  have hHnorm (r : ℝ) : ‖H r‖ ≤ D := by
    by_cases hr : r ∈ T
    · simpa only [H, indicator_of_mem hr, norm_mul, clusterSphere_cis_norm, one_mul] using
        hb r ⟨hr.1.le, hr.2⟩
    · simpa only [H, indicator_of_notMem hr, norm_zero] using hD
  have hGzero (a : Angle) (r : ℝ) (hr : r ∉ U) : G (a,r) = 0 := by
    have hnot : r + shift a ∉ T := by
      intro hr'
      obtain ⟨hlo, hhi⟩ := abs_le.mp (hshift a)
      have hrδ : δ < r + shift a := hr'.1
      have hr₁ : r + shift a ≤ 1 := hr'.2
      exact hr ⟨by linarith only [hrδ, hδ.1, hhi, hh₁],
        by linarith only [hr₁, hlo, hh₁]⟩
    exact indicator_of_notMem hnot _
  have hGI : Integrable G (phaseTwo.prod (volume : Measure ℝ)) := by
    have hOne : Integrable (fun _ : Angle => (1 : ℝ)) phaseTwo := integrable_const _
    have hU : Integrable (U.indicator (fun _ => D)) volume :=
      (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
    refine (hOne.mul_prod hU).mono' hGm.aestronglyMeasurable (.of_forall ?_)
    rintro ⟨a,r⟩
    by_cases hr : r ∈ U
    · simpa only [one_mul, indicator_of_mem hr] using hHnorm (r + shift a)
    · simp only [hGzero a r hr, norm_zero, indicator_of_notMem hr, mul_zero, le_refl]
  have hI (a : Angle) : (∫ r, G (a,r)) = ∫ r in δ..1, cis (e r) * f r := by
    rw [intervalIntegral.integral_of_le hδ.2, ← integral_indicator measurableSet_Ioc]
    exact integral_add_right_eq_self H (shift a)

  let C₀ := T.indicator (fun _ => 3*D*η)
  let C₁ := A.indicator (fun _ => D)
  let C₂ := B.indicator (fun _ => D)
  let P (r : ℝ) := C₀ r + C₁ r + C₂ r
  have hC₀ : Integrable C₀ volume :=
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  have hC₁ : Integrable C₁ volume :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hC₂ : Integrable C₂ volume :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hP : Integrable P volume := (hC₀.add hC₁).add hC₂
  have hC₀le (r : ℝ) : 0 ≤ C₀ r := indicator_nonneg (fun _ _ => by positivity) r
  have hC₁le (r : ℝ) : 0 ≤ C₁ r := indicator_nonneg (fun _ _ => hD) r
  have hC₂le (r : ℝ) : 0 ≤ C₂ r := indicator_nonneg (fun _ _ => hD) r
  have hP₀ (r : ℝ) : 0 ≤ P r := add_nonneg (add_nonneg (hC₀le r) (hC₁le r)) (hC₂le r)
  have hEndpoint {r : ℝ} (hr : r ∈ A ∨ r ∈ B) : D ≤ P r := by
    rcases hr with hr | hr
    · have hC₁r : C₁ r = D := indicator_of_mem hr _
      dsimp only [P]
      linarith only [hC₀le r, hC₁r, hC₂le r]
    · have hC₂r : C₂ r = D := indicator_of_mem hr _
      dsimp only [P]
      linarith only [hC₀le r, hC₁le r, hC₂r]
  have hInside {r : ℝ} (hr : r ∈ T) : 3*D*η ≤ P r := by
    have hC₀r : C₀ r = 3*D*η := indicator_of_mem hr _
    dsimp only [P]
    linarith only [hC₀r, hC₁le r, hC₂le r]

  have hModel (r : ℝ) : ∃ (v : Space3) (z : ℂ), ‖z‖ ≤ ‖v‖ * P r ∧
      ∀ a : Angle, ‖G (a,r) - cis ⟪v,a.val⟫_ℝ * z‖ ≤ P r := by
    by_cases hEnd : r ∈ A ∨ r ∈ B
    · exact ⟨0, 0, by simp, fun a => by
        simpa only [mul_zero, sub_zero] using (hHnorm (r+shift a)).trans (hEndpoint hEnd)⟩
    have hA : r ∉ A := fun hr => hEnd (.inl hr)
    have hB : r ∉ B := fun hr => hEnd (.inr hr)
    have hmem (a : Angle) : r + shift a ∈ T ↔ r ∈ T := by
      obtain ⟨hlo, hhi⟩ := abs_le.mp (hshift a)
      constructor
      · intro hr
        have hrδ : δ < r + shift a := hr.1
        have hr₁ : r + shift a ≤ 1 := hr.2
        exact ⟨lt_of_not_ge (fun hrδ' => hA ⟨by linarith only [hrδ, hhi],
          by linarith only [hrδ', hh.1]⟩),
          le_of_not_gt (fun hr₁' => hB ⟨by linarith only [hr₁', hh.1],
            by linarith only [hr₁, hlo]⟩)⟩
      · intro hr
        have hrδ : δ < r := hr.1
        have hr₁ : r ≤ 1 := hr.2
        have hleft : δ+h < r := lt_of_not_ge fun hr' => hA ⟨by linarith only [hrδ, hh.1], hr'⟩
        have hright : r < 1-h := lt_of_not_ge fun hr' => hB ⟨hr', by linarith only [hr₁, hh.1]⟩
        exact ⟨by linarith only [hleft, hlo], by linarith only [hright, hhi]⟩
    by_cases hr : r ∈ T
    · have hrI : r ∈ Icc δ 1 := ⟨hr.1.le, hr.2⟩
      have hloc (a : Angle) : r + shift a ∈ T := (hmem a).mpr hr
      have hdiff (a : Angle) : ‖f (r+shift a) - f r‖ ≤ D*η :=
        hd _ ⟨(hloc a).1.le, (hloc a).2⟩ r hrI
          (by simpa only [add_sub_cancel_left] using hshift a)
      by_cases hz : f r = 0
      · refine ⟨0, 0, by simp, fun a => ?_⟩
        have ha := hdiff a
        rw [hz, sub_zero] at ha
        simpa only [G, H, indicator_of_mem (hloc a), mul_zero, sub_zero, norm_mul,
          clusterSphere_cis_norm, one_mul] using ha.trans
            (hDη.trans (hInside hr))
      · obtain ⟨w, hw, hphase⟩ := hm r hrI hz
        have hv : ‖w • axis 0‖ = |w| := by rw [norm_smul, haxis, Real.norm_eq_abs, mul_one]
        refine ⟨w • axis 0, cis (e r) * f r, ?_, fun a => ?_⟩
        · rw [norm_mul, clusterSphere_cis_norm, one_mul, hv]
          refine (hb r hrI).trans ?_
          calc
            D = D * 1 := (mul_one D).symm
            _ ≤ D * (|w| * η) := mul_le_mul_of_nonneg_left hw hD
            _ = |w| * (D*η) := by ring
            _ ≤ |w| * P r := mul_le_mul_of_nonneg_left
              (hDη.trans (hInside hr))
              (abs_nonneg _)
        · have hlinear : |e (r+shift a) - e r - ⟪w • axis 0,a.val⟫_ℝ| ≤ 2*η := by
            rw [real_inner_smul_left]
            exact (hphase (q a) (hq a)).trans (by linarith only [hη₀])
          simpa only [G, H, indicator_of_mem (hloc a)] using
            (late_sphere_step hη₀ (hb r hrI) hlinear (hdiff a)).trans (hInside hr)
    · refine ⟨0, 0, by simp, fun a => ?_⟩
      have hnot : r + shift a ∉ T := fun hrs => hr ((hmem a).mp hrs)
      simpa only [G, H, indicator_of_notMem hnot, mul_zero, sub_zero, norm_zero] using hP₀ r

  have hArea (a : ℝ) : (volume : Measure ℝ).real (Icc (a-h) (a+h)) = 2*h := by
    rw [Real.volume_real_Icc_of_le (by linarith only [hh.1] : a-h ≤ a+h)]
    ring
  have hTotal : (∫ r, P r) = (1-δ)*(3*D*η) + 2*h*D + 2*h*D := by
    change (∫ r, (C₀ + C₁) r + C₂ r) = _
    rw [integral_add (hC₀.add hC₁) hC₂]
    change (∫ r, C₀ r + C₁ r) + (∫ r, C₂ r) = _
    rw [integral_add hC₀ hC₁]
    simp only [C₀, C₁, C₂, T, A, B, integral_indicator measurableSet_Ioc,
      integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le hδ.2, hArea]
  refine (late_sphere_cancel (X := ℝ) hGI hI hP (.of_forall hModel)).trans ?_
  rw [hTotal]
  have hmain := mul_le_mul_of_nonneg_right (show 1-δ ≤ 1 by linarith only [hδ.1])
    (show 0 ≤ 3*D*η by positivity)
  have hedge := mul_le_mul_of_nonneg_right (show 2*h ≤ 2*η by linarith only [hh.2]) hD
  nlinarith only [hmain, hedge, mul_nonneg hD hη₀]

end QG.Scalar.Scattering
