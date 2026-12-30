import QG.Canonical.BlackHoles.MassClock
import QG.Scalar.Fields.Reconstruction.ReadingBasis
import QG.Scalar.Fields.Operators.LabelDual
import QG.Scalar.Geometry.Flow.AmplitudeEvolution

/-! Integrating a direction-uniform fitted motion comparison in physical amplitude. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Geometry
open ScalarModel ScalarModel.BH Boson QG.Canonical.BH
open QG.Scalar.Fields (screenSpace screen_valid screen_rep)
open private annularSpace amp_zero_of_annular_tests from QG.Scalar.Fields.Reconstruction.ReadingBasis
open private toAmp_sub_eq from QG.Scalar.Geometry.Flow.AmplitudeEvolution

private theorem physical_mem_screenSpace {f : Amp} (hf : Amplitude f) :
    ampLp f ∈ screenSpace := by
  change ∀ᵐ k ∂volume, Screen k (frameRep (ampLp f) k)
  filter_upwards [frameRep_ampLp hf, hf.2] with k he hs
  rwa [he]

private theorem annular_dense_screen :
    Dense (annularSpace.comap screenSpace.subtype : Set screenSpace) := by
  let V := annularSpace.comap screenSpace.subtype
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  apply (Submodule.topologicalClosure_eq_top_iff (K := V)).2
  apply (Submodule.eq_bot_iff _).2
  intro v hv
  have hPair (g : Amp) (hg : Annular g) : (pairAmp g (frameRep v)).re = 0 := by
    let u : screenSpace := ⟨ampLp g, physical_mem_screenSpace hg.1⟩
    have hu : u ∈ V := ⟨g, hg, rfl⟩
    have he := (Submodule.mem_orthogonal _ _).mp hv u hu
    change (⟪ampLp g, (v : RealFrameAmbient)⟫_ℂ).re = 0 at he
    rw [← ampLp_inner hg.1 (screen_valid v), screen_rep]
    exact he
  apply Subtype.ext
  rw [← screen_rep v]
  exact (ampLp_congr (screen_valid v) zero_amplitude
    (amp_zero_of_annular_tests (screen_valid v) hPair)).trans ampLp_zero

/-- The imaginary pairings against the smooth annular directions bound the
Lebesgue L² amplitude norm with the same constant. -/
theorem normAmp_le_of_annular_im_bound {f : Amp} (hf : Amplitude f) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ v, Annular v → |(pairAmp f v).im| ≤ M * normAmp v) :
    normAmp f ≤ M := by
  let u := ampLp f
  let w : screenSpace := ⟨ampLp (Complex.I • f),
    physical_mem_screenSpace (amplitude_smul _ hf)⟩
  let S : Set screenSpace := {v | |(⟪u, (v : RealFrameAmbient)⟫_ℂ).im| ≤ M * ‖v‖}
  have hl : Continuous fun v : screenSpace => |(⟪u, (v : RealFrameAmbient)⟫_ℂ).im| :=
    (Complex.continuous_im.comp (continuous_const.inner continuous_subtype_val)).abs
  have hS : IsClosed S := isClosed_le hl (continuous_const.mul continuous_norm)
  have hsub : (annularSpace.comap screenSpace.subtype : Set screenSpace) ⊆ S := by
    rintro v ⟨g, hg, hgv⟩
    change |(⟪u, (v : RealFrameAmbient)⟫_ℂ).im| ≤ M * ‖(v : RealFrameAmbient)‖
    change ampLp g = (v : RealFrameAmbient) at hgv
    rw [← hgv, ampLp_inner hf hg.1, ampLp_norm hg.1]
    exact h g hg
  have hw : w ∈ S := closure_minimal hsub hS (annular_dense_screen w)
  change |(⟪u, ampLp (Complex.I • f)⟫_ℂ).im| ≤ M * ‖ampLp (Complex.I • f)‖ at hw
  rw [ampLp_smul _ hf, inner_smul_right, inner_self_eq_norm_sq_to_K] at hw
  simp only [norm_smul, Complex.norm_I, one_mul, RCLike.ofReal_eq_complex_ofReal,
    Complex.I_mul_im] at hw
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at hw
  change |‖u‖ ^ 2| ≤ M * ‖u‖ at hw
  rw [abs_of_nonneg (sq_nonneg _)] at hw
  rw [← ampLp_norm hf]
  change ‖u‖ ≤ M
  by_contra! hlt
  exact (not_lt_of_ge hw) (by nlinarith only [mul_pos (sub_pos.mpr hlt) (hM.trans_lt hlt)])

/-- On a time interval, a single bound for the derivatives of the
annular readings of a physical difference controls its full L² increment. -/
theorem amplitude_increment_le_of_annular_derivative {B : ℝ} {f : ℝ → Amp} {η : ℝ}
    (hη : 0 ≤ η) (hf : ∀ t ∈ Icc 0 B, Amplitude (f t))
    (hD : ∀ t ∈ Icc 0 B, ∀ v, Annular v → ∃ d : ℝ,
      HasDerivAt (fun u => 2 * (pairAmp (f u) v).im) d t ∧ |d| ≤ η * normAmp v)
    {t : ℝ} (ht : t ∈ Icc 0 B) :
    normAmp (f t - f 0) ≤ η * t / 2 := by
  have h0 : (0 : ℝ) ∈ Icc 0 B := ⟨le_rfl, ht.1.trans ht.2⟩
  have hft := hf t ht
  have hf0 := hf 0 h0
  apply normAmp_le_of_annular_im_bound (amplitude_sub hft hf0) (div_nonneg (mul_nonneg hη ht.1) (by norm_num))
  intro v hv
  let read (u : ℝ) := 2 * (pairAmp (f u) v).im
  have hder (u : ℝ) (hu : u ∈ Icc 0 B) :
      HasDerivAt read (deriv read u) u ∧ |deriv read u| ≤ η * normAmp v := by
    obtain ⟨d, hd, hbound⟩ := hD u hu v hv
    change HasDerivAt read d u at hd
    rw [hd.deriv]
    exact ⟨hd, hbound⟩
  have hread := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun u hu => (hder u hu).1.hasDerivWithinAt)
    (fun u hu => by
      rw [Real.norm_eq_abs]
      exact (hder u (Ico_subset_Icc_self hu)).2) t ht
  have hsub : (pairAmp (f t - f 0) v).im =
      (pairAmp (f t) v).im - (pairAmp (f 0) v).im := by
    rw [← ampLp_inner (amplitude_sub hft hf0) hv.1, ampLp_sub hft hf0,
      inner_sub_left, Complex.sub_im, ampLp_inner hft hv.1, ampLp_inner hf0 hv.1]
  change ‖2 * (pairAmp (f t) v).im - 2 * (pairAmp (f 0) v).im‖ ≤
    (η * normAmp v) * (t - 0) at hread
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    sub_zero, ← hsub] at hread
  linarith only [hread]

/-- On the actual activation slab, a direction-uniform bound for the
difference reading yields the physical amplitude error from the common
launch datum. The fitted symbol and the schedule stay those of P. -/
theorem fittedPath_amplitude_le_of_annular_derivative {J : ℝ} {a : QG.Canonical.BH.Pair J} {s : Schedule}
    (P : FittedPath s a) (i : Bool) {η : ℝ → ℝ}
    (hD : ∀ᶠ R in atTop, 0 ≤ η R ∧
      ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ v, Annular v → ∃ d : ℝ,
        HasDerivAt (fun u => 2 * (pairAmp (toAmp units
          (P.z i R u - QG.Canonical.ClockMargins.referencePath a i u)) v).im) d t ∧
        |d| ≤ η R * normAmp v) :
    ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      normAmp (toAmp units (P.z i R t - QG.Canonical.ClockMargins.referencePath a i t)) ≤
        η R * t / 2 := by
  filter_upwards [P.follows i, hD] with R hm ⟨hη, hd⟩ t ht
  let f (u : ℝ) := toAmp units (P.z i R u - QG.Canonical.ClockMargins.referencePath a i u)
  have hvalid (u : ℝ) (hu : u ∈ Icc 0 (2 * activation s R / R)) : Amplitude (f u) := by
    dsimp only [f]
    rw [toAmp_sub_eq]
    exact amplitude_sub (hm _ hu).2.1
      (((a.ref i).evolution.lift _).2.2.1)
  have hzero : f 0 = 0 := by
    simp only [f, QG.Canonical.ClockMargins.referencePath, add_zero, P.start]
    change toAmp units
      ((a.ref i).evolution.y ((a.ref i).evolution.launch 8) -
        (a.ref i).evolution.y ((a.ref i).evolution.launch 8)) = 0
    rw [toAmp_sub_eq, sub_self]
  have h := amplitude_increment_le_of_annular_derivative hη hvalid hd ht
  simpa only [hzero, sub_zero] using h

/-- The original subpower activation converts a rapidly small bound for
all annular reading derivatives into a rapid amplitude estimate on the
full fitted slab. -/
theorem fittedPath_amplitude_rapid_of_annular_derivative {J : ℝ}
    {a : QG.Canonical.BH.Pair J} {s : Schedule} (P : FittedPath s a) (i : Bool)
    (hActivation : subpower atTop id (activation s) 1)
    (hD : ∀ n : ℕ, ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      ∀ v, Annular v → ∃ d : ℝ,
        HasDerivAt (fun u => 2 * (pairAmp (toAmp units
          (P.z i R u - QG.Canonical.ClockMargins.referencePath a i u)) v).im) d t ∧
        |d| ≤ (R ^ n)⁻¹ * normAmp v) (n : ℕ) :
    ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      normAmp (toAmp units (P.z i R t - QG.Canonical.ClockMargins.referencePath a i t)) ≤
        (R ^ n)⁻¹ := by
  have h := fittedPath_amplitude_le_of_annular_derivative P i (η := fun R => (R ^ (n + 1))⁻¹)
    (by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hD (n+1)] with R hR hd
      exact ⟨by positivity, hd⟩)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hActivation 1 zero_lt_one, h]
    with R hR hA hE t ht
  have hA' : activation s R ≤ R ^ (2 : ℕ) := by
    have hA'' : |activation s R| ≤ R ^ (2 : ℝ) := by
      change |activation s R| ≤ R ^ (1 + 1 : ℝ) at hA
      rwa [show (1 + 1 : ℝ) = 2 by norm_num] at hA
    exact (le_abs_self _).trans (hA''.trans_eq (Real.rpow_natCast R 2))
  have ht' : t ≤ 2 * R := by
    refine ht.2.trans ?_
    calc
      _ ≤ 2 * R ^ (2 : ℕ) / R :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA' (by norm_num)) hR.le
      _ = _ := by field_simp
  refine (hE t ht).trans ?_
  calc
    _ ≤ (R ^ (n+1))⁻¹ * (2 * R) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht' (by positivity)) (by norm_num)
    _ = _ := by
      rw [pow_succ]
      field_simp

end QG.Scalar.Geometry
