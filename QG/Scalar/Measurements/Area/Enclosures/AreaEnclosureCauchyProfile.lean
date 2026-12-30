import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosurePlaneRegular
import QG.Scalar.Measurements.Area.Multipoles.DipoleProfileGram
import QG.ScalarModel.Canonical
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! The real compact Cauchy profile in the tip's original plane coordinates. -/

noncomputable section
open Function MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Boson.Labels
open scoped ContDiff FourierTransform

namespace QG.Scalar.Laboratory

private theorem transform1_normalized_fourier {g : ℝ → ℝ} (hg : Integrable g) (p : ℝ) :
    transform1 g p = (𝓕 (fun x => (g x : ℂ))) (p/(2*Real.pi)) / Real.sqrt (2*Real.pi) := by
  rw [transform1_of_integrable hg, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun r => by
    have hPhase : -2 * Real.pi * r * (p/(2*Real.pi)) = -p*r := by
      field_simp [Real.pi_ne_zero]
    simp only [hPhase, cis, smul_eq_mul, mul_comm Complex.I]

private theorem transform1_deriv_compact {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (p : ℝ) :
    transform1 (deriv g) p = Complex.I * (p : ℂ) * transform1 g p := by
  have hgi : Integrable g :=  hg.continuous.integrable_of_hasCompactSupport hgc
  have hdi : Integrable (deriv g) := (hg.continuous_deriv (by simp)).integrable_of_hasCompactSupport hgc.deriv
  let G : ℝ → ℂ := fun x => (g x : ℂ)
  have hDiff := hg.differentiable (by simp : ∞ ≠ 0)
  have hDer : deriv G = fun x => (↑(deriv g x : ℝ) : ℂ) := funext fun x =>
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hDiff x).hasDerivAt).deriv
  have hG : Differentiable ℝ G := Complex.ofRealCLM.differentiable.comp hDiff
  have hGint : Integrable G := Complex.ofRealCLM.integrable_comp hgi
  have hGderInt : Integrable (deriv G) := hDer ▸ Complex.ofRealCLM.integrable_comp hdi
  rw [transform1_normalized_fourier hdi, transform1_normalized_fourier hgi]
  rw [← hDer, Real.fourier_deriv hGint hG hGderInt]
  have hMultiplier : (2 : ℂ) * Real.pi * Complex.I * ((p/(2*Real.pi) : ℝ) : ℂ) =
      Complex.I * (p : ℂ) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  simp only [hMultiplier, smul_eq_mul, mul_div_assoc, G]

private theorem transform1_half_sub {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (p : ℝ) : transform1 (fun x => (f x-g x)/2) p =
      (1/2 : ℂ) * (transform1 f p-transform1 g p) := by
  have hi (u : ℝ → ℝ) (hu : Integrable u) :
      Integrable (fun x => cis (-p*x) * (u x : ℂ)) := by
    have hC : Continuous fun x : ℝ => cis (-p*x) := by
      unfold cis
      fun_prop
    refine hu.norm.mono' (hC.aestronglyMeasurable.mul
      (Complex.ofRealCLM.integrable_comp hu).aestronglyMeasurable) ?_
    exact ae_of_all _ fun x => by simp [cis, Complex.norm_exp]
  have hfg : Integrable (fun x => (f x-g x)/2) := (hf.sub hg).div_const 2
  rw [transform1_of_integrable hfg, transform1_of_integrable hf,
    transform1_of_integrable hg]
  have h : (fun x : ℝ => cis (-p*x) * ((↑((f x-g x)/2) : ℂ))) =
      fun x => (1/2 : ℂ) * (cis (-p*x) * (f x : ℂ) - cis (-p*x) * (g x : ℂ)) := by
    ext1 x
    push_cast
    ring
  rw [h, integral_const_mul, integral_sub (hi f hf) (hi g hg)]
  ring

private theorem enclosureSliceTest_support {z : Slice} {A : Set Space3}
    (hz : QG.ScalarModel.SliceSupport z A) (i : Component) :
    tsupport (sliceComponent i z) ⊆ A := by
  cases i with
  | inl ij => exact hz.2 ij.1 ij.2
  | inr u => exact hz.1

/-- The physical real profile of the two original Cauchy slots at the tip. -/
def areaEnclosureCauchyProfile (b : ℝ) (z : Label) (n : Angle) (i : Component) : ℝ → ℝ :=
  fun s => (enclosurePlaneProfile n b (sliceComponent i z.2) s -
    deriv (enclosurePlaneProfile n b (sliceComponent i z.1)) s) / 2

/-- Each original Cartesian component is smooth and vanishes near both
physical endpoints. The exact signed transform gives the tip half-density. -/
theorem areaEnclosureCauchyProfile_law {a b : ℝ} (hab : a < b) (z : Label)
    (hQ : QG.ScalarModel.SliceSupport z.1 (closedBall 0 a))
    (hP : QG.ScalarModel.SliceSupport z.2 (closedBall 0 a)) (n : Angle) (i : Component) :
    ContDiff ℝ ∞ (areaEnclosureCauchyProfile b z n i) ∧
    tsupport (areaEnclosureCauchyProfile b z n i) ⊆ Ioo 0 (2*b) ∧
    ∀ p, transform1 (areaEnclosureCauchyProfile b z n i) p =
      areaEnclosureTipCauchyFrequency b z p n i := by
  let Q := sliceComponent i z.1
  let P := sliceComponent i z.2
  let q := enclosurePlaneProfile n b Q
  let f := enclosurePlaneProfile n b P
  have hQs := enclosureSliceTest_support hQ i
  have hPs := enclosureSliceTest_support hP i
  have hq := enclosurePlaneProfile_smooth n b (Q.smooth ⊤) hQs
  have hf := enclosurePlaneProfile_smooth n b (P.smooth ⊤) hPs
  have hqs : tsupport q ⊆ Ioo 0 (2*b) := enclosurePlaneProfile_support n hab hQs
  have hfs : tsupport f ⊆ Ioo 0 (2*b) := enclosurePlaneProfile_support n hab hPs
  have hqc : HasCompactSupport q := isCompact_Icc.of_isClosed_subset isClosed_closure
    (hqs.trans Ioo_subset_Icc_self)
  have hfc : HasCompactSupport f := isCompact_Icc.of_isClosed_subset isClosed_closure
    (hfs.trans Ioo_subset_Icc_self)
  have hqd : ContDiff ℝ ∞ (deriv q) := hq.deriv'
  refine ⟨(hf.sub hqd).div_const 2, ?_, ?_⟩
  · have h := tsupport_sub (f := f) (g := deriv q)
    have he : areaEnclosureCauchyProfile b z n i = (2 : ℝ)⁻¹ • (f - deriv q) := by
      ext1 s
      change (f s-deriv q s)/2 = 2⁻¹ * (f s-deriv q s)
      ring
    rw [he]
    exact (tsupport_smul_subset_right (fun _ : ℝ => (2 : ℝ)⁻¹) (f - deriv q)).trans
      (h.trans (union_subset hfs (tsupport_deriv_subset.trans hqs)))
  · intro p
    change transform1 (fun s => (f s-deriv q s)/2) p = _
    rw [transform1_half_sub (hf.continuous.integrable_of_hasCompactSupport hfc)
      (hqd.continuous.integrable_of_hasCompactSupport hqc.deriv),
      transform1_deriv_compact hq hqc]
    rw [show transform1 f p = _ from enclosurePlaneProfile_fourierSlice n b p P.integrable,
      show transform1 q p = _ from enclosurePlaneProfile_fourierSlice n b p Q.integrable]
    have hRead (s : Slice) : transform (sliceComponent i s) (p • n.val) =
        fourierSlice s (p • n.val) i := by rw [fourierSlice_component, transformSchwartz_apply]
    simp only [Q, P, hRead, areaEnclosureTipCauchyFrequency]
    ring

/-- The Cartesian tensor part of a Schwartz Cauchy slot has no zero
Fourier mode. Continuity extends the transverse identity along each
coordinate axis to its origin. -/
theorem areaEnclosureTensor_fourier_zero (z : Slice) (i j : Axis) :
    fourierSlice z 0 (tt i j) = 0 := by
  let v (t : ℝ) := fourierSlice z (t • axis i) (tt i j)
  have hv : Continuous v := by
    simp only [v, fourierSlice_component]
    exact (transformSchwartz _).continuous.comp (continuous_id.smul continuous_const)
  have hNonzero : ({(0 : ℝ)}ᶜ : Set ℝ) ⊆ {t | v t = 0} := by
    intro t ht
    have h := (QG.Boson.fourierSlice_screen z (t • axis i)).2.2 j
    have ht' : t ≠ 0 := ht
    have hCoord (l : Axis) : ((t • axis i) l : ℂ) = if l = i then (t : ℂ) else 0 := by
      by_cases hl : l = i <;> simp [PiLp.smul_apply, axis, hl]
    change (∑ l : Axis, ((t • axis i) l : ℂ) * fourierSlice z (t • axis i) (tt l j)) = 0 at h
    simp only [hCoord, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr ht')
  have hClosure := closure_minimal hNonzero (isClosed_eq hv continuous_const)
  rw [closure_compl_singleton] at hClosure
  simpa [v] using hClosure (mem_univ (0 : ℝ))

/-- The tensor Cauchy profile has mean zero on the signed offset line. -/
theorem areaEnclosureCauchyProfile_tensorMean {a b : ℝ} (hab : a < b) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a))
    (n : Angle) (i j : Axis) : ∫ s, areaEnclosureCauchyProfile b z n (tt i j) s = 0 := by
  let g := areaEnclosureCauchyProfile b z n (tt i j)
  obtain ⟨hDiff,hSupp,hFourier⟩ := areaEnclosureCauchyProfile_law hab z hQ hP n (tt i j)
  have hC : HasCompactSupport g := isCompact_Icc.of_isClosed_subset isClosed_closure
    (hSupp.trans Ioo_subset_Icc_self)
  have hInt : Integrable g := hDiff.continuous.integrable_of_hasCompactSupport hC
  have h := hFourier 0
  change transform1 g 0 = _ at h
  rw [transform1_of_integrable hInt] at h
  simp only [neg_zero, zero_mul, cis, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    one_mul, areaEnclosureTipCauchyFrequency, zero_smul, sub_zero,
    areaEnclosureTensor_fourier_zero, mul_zero] at h
  rw [integral_complex_ofReal] at h
  exact Complex.ofReal_eq_zero.mp
    ((div_eq_zero_iff.mp h).resolve_right (Complex.ofReal_ne_zero.mpr (by positivity)))

end QG.Scalar.Laboratory
