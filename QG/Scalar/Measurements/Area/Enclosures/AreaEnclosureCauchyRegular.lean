import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCauchyProfile
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! Joint angular and offset regularity of the literal compact Cauchy profile. -/

noncomputable section

open Filter Function MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Boson.Labels
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace QG.Scalar.Laboratory

set_option maxHeartbeats 800000

open private enclosureSliceTest_support transform1_normalized_fourier
  from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCauchyProfile
open private enclosurePlaneChart_apply enclosurePlaneChart_inner
  from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosurePlaneSlice

private theorem planeProfile_support_closed (n : Angle) (b : ℝ) {a : ℝ} {f : Function3}
    (hf : tsupport f ⊆ closedBall (0 : Space3) a) :
    tsupport (enclosurePlaneProfile n b f) ⊆ Icc (b-a) (b+a) := by
  refine closure_minimal (fun s hs => ?_) isClosed_Icc
  by_contra hn
  have hDist : a < |s-b| := by
    rw [← not_le, abs_le]
    exact fun h => hn ⟨by linarith [h.1], by linarith [h.2]⟩
  apply hs
  unfold enclosurePlaneProfile
  have hZero (y : enclosurePlane n) : f ((s-b) • n.val + (y : Space3)) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hy
    have hNorm := mem_closedBall_zero_iff.mp (hf hy)
    have hNormal : ⟪n.val, (s-b) • n.val + (y : Space3)⟫_ℝ = s-b := by
      simpa [enclosurePlaneChart_apply] using enclosurePlaneChart_inner n b 1 s y
    have hCS := abs_real_inner_le_norm n.val ((s-b) • n.val + (y : Space3))
    rw [hNormal, mem_sphere_zero_iff_norm.mp n.property, one_mul] at hCS
    exact hDist.not_ge (hCS.trans hNorm)
  simp [hZero]

/-- The joint direction family has the very same closed offset band for
every component, with no loss at either support endpoint. -/
theorem areaEnclosureCauchyProfile_support_closed {a b : ℝ} (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a))
    (n : Angle) (i : Component) :
    tsupport (areaEnclosureCauchyProfile b z n i) ⊆ Icc (b-a) (b+a) := by
  let q := enclosurePlaneProfile n b (sliceComponent i z.1)
  let f := enclosurePlaneProfile n b (sliceComponent i z.2)
  have hq := planeProfile_support_closed n b (enclosureSliceTest_support hQ i)
  have hf := planeProfile_support_closed n b (enclosureSliceTest_support hP i)
  have he : areaEnclosureCauchyProfile b z n i = (2 : ℝ)⁻¹ • (f - deriv q) := by
    ext1 s
    change (f s-deriv q s)/2 = 2⁻¹ * (f s-deriv q s)
    ring
  rw [he]
  exact (tsupport_smul_subset_right (fun _ : ℝ => (2 : ℝ)⁻¹) (f - deriv q)).trans
    ((tsupport_sub (f := f) (g := deriv q)).trans (union_subset hf (tsupport_deriv_subset.trans hq)))

private theorem tipCauchyFrequency_continuous (b : ℝ) (z : Label) (i : Component) :
    Continuous (fun q : Angle × ℝ => areaEnclosureTipCauchyFrequency b z q.2 q.1 i) := by
  have hFourier (u : Slice) : Continuous (fun q : Angle × ℝ => fourierSlice u (q.2 • q.1.val) i) := by
    simp only [fourierSlice_component]
    exact (transformSchwartz (sliceComponent i u)).continuous.comp
      (continuous_snd.smul (continuous_subtype_val.comp continuous_fst))
  unfold areaEnclosureTipCauchyFrequency
  fun_prop

private def tipDecay (p : ℝ) : ℝ := ((1 + ‖p‖) ^ (2 : ℕ))⁻¹

private theorem tipDecay_integrable : Integrable tipDecay := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
  convert h using 1
  funext p
  simp [tipDecay]

private theorem slice_moment_bound (z : Slice) (i : Component) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ) (n : Angle),
      ‖p‖^m * ‖fourierSlice z (p • n.val) i‖ ≤ C * tipDecay p := by
  let F := transformSchwartz (sliceComponent i z)
  let S (k : ℕ) := SchwartzMap.seminorm ℝ k 0 F
  refine ⟨S m + 2 * S (m+1) + S (m+2), by positivity, fun p n => ?_⟩
  have he : ‖p • n.val‖ = ‖p‖ := by
    rw [norm_smul, mem_sphere_zero_iff_norm.mp n.property, mul_one]
  have h (k : ℕ) : ‖p‖^k * ‖F (p • n.val)‖ ≤ S k := by
    have hh := SchwartzMap.norm_pow_mul_le_seminorm ℝ F k (p • n.val)
    rwa [he] at hh
  rw [fourierSlice_component]
  change ‖p‖^m * ‖F (p • n.val)‖ ≤ _
  rw [tipDecay, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ = ‖p‖^m * ‖F (p • n.val)‖ + 2 * (‖p‖^(m+1) * ‖F (p • n.val)‖) +
        ‖p‖^(m+2) * ‖F (p • n.val)‖ := by simp only [pow_add]; ring
    _ ≤ _ := by linarith [h m, h (m+1), h (m+2)]

private theorem tipFrequency_moment_bound (b : ℝ) (z : Label) (i : Component) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ) (n : Angle),
      ‖p‖^m * ‖areaEnclosureTipCauchyFrequency b z p n i‖ ≤ C * tipDecay p := by
  obtain ⟨C₁, hC₁, hP⟩ := slice_moment_bound z.2 i m
  obtain ⟨C₂, hC₂, hQ⟩ := slice_moment_bound z.1 i (m+1)
  refine ⟨C₁+C₂, add_nonneg hC₁ hC₂, fun p n => ?_⟩
  let Q := fourierSlice z.1 (p • n.val) i
  let P := fourierSlice z.2 (p • n.val) i
  let e := Complex.exp (-Complex.I * (b*p : ℝ))
  have he : ‖e‖ = 1 := by simp [e, Complex.norm_exp, Complex.mul_re]
  have hZ : ‖areaEnclosureTipCauchyFrequency b z p n i‖ ≤ ‖P‖ + ‖p‖ * ‖Q‖ := by
    change ‖(1/2 : ℂ) * e * (P - Complex.I * (p : ℂ) * Q)‖ ≤ _
    have hhalf : ‖(1/2 : ℂ)‖ ≤ 1 := by norm_num [norm_div]
    calc
      _ = ‖(1/2 : ℂ)‖ * ‖(P - Complex.I * (p : ℂ) * Q)‖ := by
        rw [norm_mul, norm_mul, he, mul_one]
      _ ≤ ‖P - Complex.I * (p : ℂ) * Q‖ := mul_le_of_le_one_left (norm_nonneg _) hhalf
      _ ≤ _ := by simpa only [Complex.norm_mul, Complex.norm_I, Complex.norm_real, one_mul]
        using norm_sub_le P (Complex.I * (p : ℂ) * Q)
  calc
    _ ≤ ‖p‖^m * (‖P‖ + ‖p‖ * ‖Q‖) := mul_le_mul_of_nonneg_left hZ (by positivity)
    _ = ‖p‖^m * ‖P‖ + ‖p‖^(m+1) * ‖Q‖ := by rw [pow_succ]; ring
    _ ≤ _ := by rw [add_mul]; exact add_le_add (hP p n) (hQ p n)

private def tipMathlibFrequency (b : ℝ) (z : Label) (i : Component) (n : Angle) (ξ : ℝ) : ℂ :=
  (Real.sqrt (2*Real.pi) : ℂ) * areaEnclosureTipCauchyFrequency b z ((2*Real.pi)*ξ) n i

private theorem tipMathlibFrequency_continuous (b : ℝ) (z : Label) (i : Component) :
    Continuous (fun q : Angle × ℝ => tipMathlibFrequency b z i q.1 q.2) :=
  continuous_const.mul ((tipCauchyFrequency_continuous b z i).comp
    (continuous_fst.prodMk (continuous_const.mul continuous_snd)))

private theorem tipMathlibFrequency_dom (b : ℝ) (z : Label) (i : Component) (m : ℕ) :
    ∃ B : ℝ → ℝ, Continuous B ∧ Integrable B ∧ ∀ ξ n,
      ‖ξ‖^m * ‖tipMathlibFrequency b z i n ξ‖ ≤ B ξ := by
  obtain ⟨C, _, hC⟩ := tipFrequency_moment_bound b z i m
  let c := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  let D := Real.sqrt c * (c⁻¹)^m
  refine ⟨fun ξ => (D*C) * tipDecay (c*ξ), ?_,
    (tipDecay_integrable.comp_mul_left' hc.ne').const_mul _, fun ξ n => ?_⟩
  · have ht : Continuous (fun ξ : ℝ => (1 + ‖c*ξ‖) ^ (2 : ℕ)) := by fun_prop
    exact continuous_const.mul (ht.inv₀ fun _ => by positivity)
  have he : (c⁻¹)^m * ‖c*ξ‖^m = ‖ξ‖^m := by
    rw [norm_mul, Real.norm_of_nonneg hc.le, ← mul_pow, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  calc
    _ = D * (‖c*ξ‖^m * ‖areaEnclosureTipCauchyFrequency b z (c*ξ) n i‖) := by
      change ‖ξ‖^m * ‖(Real.sqrt c : ℂ) * areaEnclosureTipCauchyFrequency b z (c*ξ) n i‖ = _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← he]
      simp only [D]
      ring
    _ ≤ _ := by
      change D * _ ≤ (D*C) * tipDecay (c*ξ)
      rw [mul_assoc D C]
      exact mul_le_mul_of_nonneg_left (hC (c*ξ) n) (by dsimp [D]; positivity)

private theorem tipMathlibFrequency_eq {a b : ℝ} (hab : a < b) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a))
    (n : Angle) (i : Component) :
    tipMathlibFrequency b z i n =
      𝓕 (fun s => (areaEnclosureCauchyProfile b z n i s : ℂ)) := by
  obtain ⟨hSmooth, hSupp, hRead⟩ := areaEnclosureCauchyProfile_law hab z hQ hP n i
  have hC : HasCompactSupport (areaEnclosureCauchyProfile b z n i) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (hSupp.trans Ioo_subset_Icc_self)
  have hi := hSmooth.continuous.integrable_of_hasCompactSupport (μ := volume) hC
  have hc : (2*Real.pi : ℝ) ≠ 0 := by positivity
  have hS : (Real.sqrt (2*Real.pi) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  funext ξ
  rw [tipMathlibFrequency, ← hRead, transform1_normalized_fourier hi,
    mul_div_cancel₀ _ hS, mul_div_cancel_left₀ _ hc]

private theorem tipMathlibFrequency_inverse {a b : ℝ} (hab : a < b) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a))
    (n : Angle) (i : Component) :
    𝓕⁻ (tipMathlibFrequency b z i n) =
      fun s => (areaEnclosureCauchyProfile b z n i s : ℂ) := by
  obtain ⟨hSmooth, hSupp, _⟩ := areaEnclosureCauchyProfile_law hab z hQ hP n i
  have hC : HasCompactSupport (areaEnclosureCauchyProfile b z n i) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (hSupp.trans Ioo_subset_Icc_self)
  let g : ℝ → ℂ := Complex.ofRealCLM ∘ areaEnclosureCauchyProfile b z n i
  have hg : HasCompactSupport g := hC.comp_left rfl
  let G : 𝓢(ℝ, ℂ) := hg.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hSmooth)
  have he : tipMathlibFrequency b z i n = 𝓕 (G : ℝ → ℂ) :=
    tipMathlibFrequency_eq hab z hQ hP n i
  change 𝓕⁻ (tipMathlibFrequency b z i n) = (G : ℝ → ℂ)
  have hSchwartz : 𝓕⁻ (𝓕 G : 𝓢(ℝ, ℂ)) = G := FourierTransform.fourierInv_fourier_eq G
  have hInv := congrArg (fun F : 𝓢(ℝ, ℂ) => (F : ℝ → ℂ)) hSchwartz
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe] at hInv
  rw [he]
  exact hInv

end QG.Scalar.Laboratory
