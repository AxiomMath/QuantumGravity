import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchUnit
import QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTTLabel
import QG.Scalar.Measurements.NullFaces.Operators.FaceFlatFourierDuality

/-! The compact launch gives physical TT labels and a unit Fourier amplitude. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Boson.Labels QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff FourierTransform Matrix SchwartzMap Topology

open private launchWave_smooth from QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchForm
open private launchMassWave from QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchMass
open private complexify transformSchwartz_formula fourierFactor frequencyScale from QG.Boson.Labels.Fourier
open private faceFlatComplexFourier_parseval from QG.Scalar.Measurements.NullFaces.Operators.FaceFlatFourierDuality

set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem physical_launch_tensor (χ : ContDiffBump (0 : Space3))
    {u : Space3 → ℂ} (hu : ContDiff ℝ ∞ u) {H : Set Space3}
    (hH : IsClosed H) (hu₀ : ∀ x ∉ H, u x = 0)
    (hs : ∀ x ∈ H, χ.rOut < ‖x‖) (c : ℂ) :
    let F := fun i j x => c * grazingCartesianTensor χ i j u x
    (∀ i j, ContDiff ℝ ∞ (F i j)) ∧
    (∀ i j x, x ∉ H → F i j x = 0) ∧
    (∀ i j x, F i j x = F j i x) ∧
    (∀ x, ∑ i : Axis, F i i x = 0) ∧
    (∀ j x, ∑ i : Axis, grazingD i (F i j) x = 0) := by
  let F := fun i j x => c * grazingCartesianTensor χ i j u x
  have h₀ (i j : Axis) (x : Space3) (hx : x ∉ H) : F i j x = 0 := by
    simp only [F, grazingCartesianTensor_zero_off χ i j hH hu₀ x hx, mul_zero]
  refine ⟨fun i j => contDiff_const.mul (grazingCartesianTensor_smooth χ i j hu),
    h₀, ?_⟩
  have props (x : Space3) :
      (∀ i j, F i j x = F j i x) ∧ (∑ i : Axis, F i i x) = 0 ∧
      (∀ j, ∑ i : Axis, grazingD i (F i j) x = 0) := by
    by_cases hx : x ∈ H
    · have he (i j : Axis) : F i j =ᶠ[𝓝 x] fun y => c * grazingPolynomialTensor i j u y := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (hs x hx)] with y hy
        simp only [F, grazingCartesianTensor_eq_polynomial_on_annulus χ hu hy]
      have hd (i j : Axis) :
          grazingD i (F i j) x = c * grazingD i (grazingPolynomialTensor i j u) x := by
        rw [grazingD, (he i j).fderiv_eq]
        change grazingD i (fun y => c * grazingPolynomialTensor i j u y) x = _
        have hp : ContDiff ℝ ∞ (grazingPolynomialTensor i j u) := by
          unfold grazingPolynomialTensor
          fun_prop
        rw [grazingD_mul i contDiff_const hp, grazingD_const, mul_zero, add_zero]
      refine ⟨fun i j => ?_, ?_, fun j => ?_⟩
      · rw [(he i j).eq_of_nhds, (he j i).eq_of_nhds, grazingPolynomialTensor_symm i j]
      · simp_rw [fun i => (he i i).eq_of_nhds, ← Finset.mul_sum, grazingPolynomialTensor_trace hu, mul_zero]
      · simp_rw [hd, ← Finset.mul_sum, grazingPolynomialTensor_div hu, mul_zero]
    · have hz (i j : Axis) : F i j =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hH.isOpen_compl.mem_nhds hx] with y hy
        exact h₀ i j y hy
      refine ⟨fun i j => (hz i j).eq_of_nhds.trans (hz j i).eq_of_nhds.symm, ?_, fun j => ?_⟩
      · simp_rw [fun i => (hz i i).eq_of_nhds, Finset.sum_const_zero]
      · apply Finset.sum_eq_zero
        intro i _
        rw [grazingD, (hz i j).fderiv_eq, fderiv_const_apply, zero_apply]
  exact ⟨fun i j x => (props x).1 i j, fun x => (props x).2.1, fun j x => (props x).2.2 j⟩

private def physical_real_label (F : Axis → Axis → Space3 → ℂ)
    (hF : ∀ i j, ContDiff ℝ ∞ (F i j))
    (hK : ∀ i j, HasCompactSupport (F i j))
    (hs : ∀ i j x, F i j x = F j i x)
    (ht : ∀ x, ∑ i : Axis, F i i x = 0)
    (hd : ∀ j x, ∑ i : Axis, grazingD i (F i j) x = 0)
    (A : ℂ →L[ℝ] ℝ) : TT := by
  let T : TensorTest := fun i j => ((hK i j).comp_left (map_zero A)).toSchwartzMap
    (A.contDiff.comp (hF i j))
  refine ⟨T, Submodule.subset_span ⟨fun i j => ?_, fun x => ?_, fun j x => ?_⟩⟩
  · ext x
    change A (F i j x) = A (F j i x)
    rw [hs]
  · change (∑ i : Axis, A (F i i x)) = 0
    rw [← map_sum, ht, map_zero]
  · have hD (i : Axis) : partialD (T i j) i x = A (grazingD i (F i j) x) := by
      change fderiv ℝ (A ∘ F i j) x (axis i) = A (fderiv ℝ (F i j) x (axis i))
      rw [(A.hasFDerivAt.comp x ((hF i j).differentiable (by simp) x).hasFDerivAt).fderiv]
      rfl
    simp_rw [hD]
    rw [← map_sum, hd, map_zero]

private theorem physical_complex_fourier (U V : Test) (g : 𝓢(Space3, ℂ))
    (hg : ∀ x, g x = (U x : ℂ) + Complex.I * (V x : ℂ)) (k : Space3) :
    faceFlatComplexFourier g k = transform U k + Complex.I * transform V k := by
  have h : g = complexify U + Complex.I • complexify V := by
    ext x
    exact hg x
  rw [← transformSchwartz_apply, ← transformSchwartz_apply, transformSchwartz_formula,
    transformSchwartz_formula]
  change (fourierFactor : ℂ) * (𝓕 g) (frequencyScale⁻¹ • k) = _
  rw [h, FourierTransform.fourier_add, FourierTransform.fourier_smul]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem physical_weighted_memLp (f : 𝓢(Space3, ℂ)) (n : ℕ) :
    MemLp (fun k => (bracket k ^ n : ℝ) • f k) 2 volume := by
  let w (k : Space3) : ℂ := ((1 + ‖k‖ ^ 2) ^ n : ℝ)
  have hw : w.HasTemperateGrowth := by unfold w; fun_prop
  let F := SchwartzMap.smulLeftCLM ℂ w f
  refine (F.memLp 2 volume).norm.mono' ?_ ?_
  · exact (((Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))).pow n).smul
      f.continuous).aestronglyMeasurable
  · apply ae_of_all
    intro k
    rw [show F k = w k • f k from SchwartzMap.smulLeftCLM_apply_apply hw f k,
      norm_smul, norm_smul]
    have h1 : 1 ≤ 1 + ‖k‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    have hB : bracket k ≤ 1 + ‖k‖ ^ 2 := Real.sqrt_le_self_iff.mpr (Or.inr h1)
    simp only [w, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ (1 + ‖k‖ ^ 2) ^ n), abs_of_nonneg (show 0 ≤ bracket k ^ n from
        pow_nonneg (Real.sqrt_nonneg _) n)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hB n) (norm_nonneg _)

private theorem physical_slice_weighted (S : Slice) (n : ℕ) :
    X n (fourierSlice S) := by
  refine ⟨fun a => ?_, Eventually.of_forall (fun k =>
    screen_smul ((bracket k ^ n : ℝ) : ℂ) (fourierSlice_screen S k))⟩
  simp_rw [xWeight, weightedAmp, Pi.smul_apply, fourierSlice_component]
  exact physical_weighted_memLp (transformSchwartz (sliceComponent a S)) n

private theorem physical_complex_parseval_sq (f : 𝓢(Space3, ℂ)) :
    (∫ k, ‖faceFlatComplexFourier f k‖^2) = ∫ x, ‖f x‖^2 := by
  have h := faceFlatComplexFourier_parseval f f
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

/-- The normalized compact launch gives two real, compactly supported TT
labels whose complex spectrum has unit amplitude norm. -/
theorem pilotGrazingLaunchPhysical (χ : ContDiffBump (0 : Space3)) (a : Space3 → ℂ)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (hs : ∀ x ∈ tsupport a, χ.rOut < ‖x‖)
    (b m : ℂ) (l : ℝ) (y p : Space3) :
    let f := fun (d : Axis × Axis) z => m * pilotGrazingLaunchTensor χ a b l y p d.1 d.2 z
    (∑ i, ∑ j, ∫ z, ‖f (i,j) z‖^2) = 1 →
    ∃ (U V : TT) (g : Axis × Axis → 𝓢(Space3, ℂ)) (z : Amp),
      (∀ i j x, g (i,j) x = f (i,j) x ∧
        (U.val i j x : ℂ) + Complex.I * (V.val i j x : ℂ) = f (i,j) x) ∧
      (∀ i j x, x ∉ tsupport a → U.val i j x = 0 ∧ V.val i j x = 0) ∧
      z = fourierSlice (U,0) + Complex.I • fourierSlice (V,0) ∧
      (∀ k, z k sc = 0 ∧ ∀ i j, z k (tt i j) = faceFlatComplexFourier (g (i,j)) k) ∧
      SmoothEnergy z ∧ Amplitude z ∧ normAmp z = 1 := by
  dsimp only
  intro hMass
  let u := fun x => a x * launchMassWave b l y p x
  let c := m * ((l⁻¹ : ℝ) : ℂ)^6
  let F := fun i j x => c * grazingCartesianTensor χ i j u x
  have hU : ContDiff ℝ ∞ u := ha.mul (launchWave_smooth _ l y p _)
  have hU₀ : ∀ x ∉ tsupport a, u x = 0 := fun x hx => by
    simp only [u, image_eq_zero_of_notMem_tsupport hx, zero_mul]
  obtain ⟨hF, h₀, hS, hT, hD⟩ :=
    physical_launch_tensor χ hU (isClosed_tsupport a) hU₀ hs c
  have hK (i j : Axis) : HasCompactSupport (F i j) := HasCompactSupport.intro hc (h₀ i j)
  have hEq (i j : Axis) (x : Space3) :
      F i j x = m * pilotGrazingLaunchTensor χ a b l y p i j x := mul_assoc _ _ _
  let U := physical_real_label F hF hK hS hT hD Complex.reCLM
  let V := physical_real_label F hF hK hS hT hD Complex.imCLM
  let g : Axis × Axis → 𝓢(Space3, ℂ) := fun d =>
    (hK d.1 d.2).toSchwartzMap (hF d.1 d.2)
  let z := fourierSlice (U,0) + Complex.I • fourierSlice (V,0)
  have hUV (i j : Axis) (x : Space3) :
      (U.val i j x : ℂ) + Complex.I * (V.val i j x : ℂ) = F i j x := by
    change ((F i j x).re : ℂ) + Complex.I * ((F i j x).im : ℂ) = _
    simpa only [mul_comm Complex.I] using Complex.re_add_im (F i j x)
  have hg (i j : Axis) (x : Space3) : g (i,j) x = F i j x := rfl
  have hz₀ (k : Space3) : z k sc = 0 := by
    change transform 0 k + Complex.I * transform 0 k = 0
    simp [transform]
  have hz (i j : Axis) (k : Space3) : z k (tt i j) = faceFlatComplexFourier (g (i,j)) k := by
    exact (physical_complex_fourier (U.val i j) (V.val i j) (g (i,j))
      (fun x => (hg i j x).trans (hUV i j x).symm) k).symm
  have hSmooth : SmoothEnergy z := fun n => by
    change Amplitude (xWeight n z)
    have he : xWeight n z = xWeight n (fourierSlice (U,0)) +
        Complex.I • xWeight n (fourierSlice (V,0)) := by
      funext k d
      simp only [z, xWeight, weightedAmp, Pi.smul_apply, Pi.add_apply, Complex.real_smul,
        smul_eq_mul]
      ring
    rw [he]
    exact amplitude_add (physical_slice_weighted (U,0) n)
      (amplitude_smul Complex.I (physical_slice_weighted (V,0) n))
  have hAmp : Amplitude z := by
    have h : xWeight 0 z = z := by funext k; simp [xWeight, weightedAmp]
    simpa only [X, h] using hSmooth 0
  have hNorm : (pairAmp z z).re = 1 := by
    have he (i j : Axis) : (∫ k, ‖z k (tt i j)‖^2) =
        ∫ x, ‖m * pilotGrazingLaunchTensor χ a b l y p i j x‖^2 := by
      simp_rw [hz, physical_complex_parseval_sq, hg, hEq]
    change RCLike.re (∫ k, ∑ d, conj (z k d) * z k d) = 1
    rw [← integral_re (amplitude_integrable hAmp hAmp)]
    simp only [map_sum, Complex.conj_mul', ← Complex.ofReal_pow, RCLike.re_to_complex,
      Complex.ofReal_re]
    rw [integral_finsetSum _ (fun d _ => (hAmp.1 d).integrable_norm_pow (by decide))]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique]
    change (∑ i, ∑ j, ∫ k, ‖z k (tt i j)‖^2) + (∫ k, ‖z k sc‖^2) = 1
    simp_rw [he, hz₀, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), integral_zero, add_zero]
    exact hMass
  exact ⟨U, V, g, z, fun i j x => ⟨(hg i j x).trans (hEq i j x), (hUV i j x).trans (hEq i j x)⟩,
    fun i j x hx => by
      change (F i j x).re = 0 ∧ (F i j x).im = 0
      have hzero : F i j x = 0 := h₀ i j x hx
      rw [hzero, Complex.zero_re, Complex.zero_im]
      exact ⟨rfl, rfl⟩,
    rfl, fun k => ⟨hz₀ k, fun i j => hz i j k⟩, hSmooth, hAmp,
    by rw [normAmp, hNorm, Real.sqrt_one]⟩

end QG.Scalar.Measurements.Stations
