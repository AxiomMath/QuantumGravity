import QG.Scalar.Geometry.Radial.Mesh.RadialNativeScalarError

/-! Quantitative projection of the installed fixed annular radial probes. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry QG.Scalar.Laboratory
open private retainedIndex from QG.Scalar.Geometry.Radial.Mesh.RadialMeshRetainedWindows
open private translate_displacement_zero from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private installed_window_coefficients from QG.Scalar.Geometry.Radial.Mesh.RadialMeshInstalledMoment

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 80000

local instance scheduledProbeFiniteSolid : IsFiniteMeasure solid :=
  inferInstanceAs (IsFiniteMeasure (volume : Measure Space3).toSphere)

local instance scheduledProbePeriod : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩

private theorem scheduledTube_probe_euler {p : Amp} (hp : Annular p) (hradial : radialScalar p) :
    ∃ (F : ℝ → ℂ) (C : ℝ), 0 ≤ C ∧
      (∀ u > 0, ContDiffAt ℝ 1 F u ∧ ‖F u‖ ≤ C ∧ ‖u • deriv F u‖ ≤ C) ∧
      (∀ᵐ k ∂(volume : Measure Space3), p k sc =
        ((Real.sqrt (2 * Real.log 2))⁻¹ * (Real.sqrt ‖k‖)⁻¹) • F (1 * ‖k‖)) := by
  obtain ⟨lo, hi, hlo, _, hSupp⟩ := hp.2.2
  let e : Space3 := axis 0
  have he : ‖e‖ = 1 := by simp [e, axis]
  let F (u : ℝ) := (Real.sqrt (2 * Real.log 2) * Real.sqrt u) • p (u • e) sc
  have hNorm (u : ℝ) (hu : 0 ≤ u) : ‖u • e‖ = u := by
    rw [norm_smul, Real.norm_of_nonneg hu, he, mul_one]
  have hSmooth (u : ℝ) (hu : 0 < u) : ContDiffAt ℝ 1 F u := by
    have hS : ContDiffAt ℝ 1 (fun v : ℝ => Real.sqrt v) u :=
      (contDiffAt_id (x := u)).sqrt hu.ne'
    have hV : ContDiff ℝ 1 (fun v : ℝ => v • e) := contDiff_id.smul contDiff_const
    exact (contDiffAt_const.mul hS).smul ((hp.2.1 sc 1).comp hV).contDiffAt
  have hVan (u : ℝ) (hu : 0 < u) (hout : u ∉ Icc lo hi) : F u = 0 := by
    dsimp only [F]
    rw [hSupp _ (by rw [hNorm u hu.le]; exact hout)]
    exact smul_zero _
  have hDerivativeVan (u : ℝ) (hu : 0 < u) (hout : u ∉ Icc lo hi) : deriv F u = 0 := by
    have hEq : F =ᶠ[𝓝 u] fun _ => (0 : ℂ) := by
      filter_upwards [Ioi_mem_nhds hu, isClosed_Icc.isOpen_compl.mem_nhds hout] with v hv hv'
      exact hVan v hv hv'
    exact hEq.deriv_eq.trans (deriv_const _ _)
  let G (u : ℝ) := max ‖F u‖ ‖u • deriv F u‖
  have hCont : ContinuousOn G (Icc lo hi) := by
    intro u hu
    have hS := hSmooth u (hlo.trans_le hu.1)
    have hD : ContinuousAt (deriv F) u := (hS.derivWithin (m := 0) (by norm_num)).continuousAt
    have hN : ContinuousAt (fun v => ‖v • deriv F v‖) u :=
      (continuousAt_id.smul hD).norm
    have hG : ContinuousAt G u := hS.continuousAt.norm.max hN
    exact hG.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hCont).bddAbove
  refine ⟨F, max C 0, le_max_right _ _, ?_, ?_⟩
  · intro u hu
    refine ⟨hSmooth u hu, ?_⟩
    have hG : G u ≤ max C 0 := by
      by_cases h : u ∈ Icc lo hi
      · exact (hC (mem_image_of_mem _ h)).trans (le_max_left _ _)
      · dsimp only [G]
        rw [hVan u hu h, hDerivativeVan u hu h, smul_zero, norm_zero, max_self]
        exact le_max_right _ _
    exact ⟨(le_max_left _ _).trans hG, (le_max_right _ _).trans hG⟩
  · filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    have hr : 0 < ‖k‖ := norm_pos_iff.mpr hk
    have hq : 0 < 2 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
    rw [one_mul]
    dsimp only [F]
    rw [smul_smul, hradial (‖k‖ • e) k (hNorm ‖k‖ hr.le)]
    have hCoeff : (Real.sqrt (2 * Real.log 2))⁻¹ * (Real.sqrt ‖k‖)⁻¹ *
        (Real.sqrt (2 * Real.log 2) * Real.sqrt ‖k‖) = 1 := by
      field_simp [(Real.sqrt_pos.mpr hq).ne', (Real.sqrt_pos.mpr hr).ne']
    rw [hCoeff, one_smul]

/-- The constants for reproducing a radial probe on the physical mesh
are fixed before selection. Only the explicit support endpoints and the
positive depth enter the application to an installed mesh. -/
theorem regularHeatScheduledTube_probe_native_mesh_price {p : Amp}
    (hp : Annular p) (hradial : radialScalar p) :
    ∃ C ≥ (0 : ℝ), ∃ lo hi : ℝ, 0 < lo ∧
      ∀ (s : Schedule) j, hi ≤ s.band j → lo⁻¹ ≤ r j → 1 ≤ s.m j →
        lpNorm (fun k => nativeRadialPhysicalProject s j p k sc - p k sc) 2 volume ≤
          C / s.band j ^ (31 : ℕ) := by
  obtain ⟨F, B, hB, hF, hNative⟩ := scheduledTube_probe_euler hp hradial
  obtain ⟨D, hD, hχ⟩ := logMeshWindow_deriv_bound
  obtain ⟨lo, hi, hlo, _, hSupp⟩ := hp.2.2
  let V := ‖(memLp_const (p := 2) (1 : ℂ) (μ := radialMeshMeasure 2)).toLp
    (fun _ => (1 : ℂ))‖
  let Q := (2 / (2 * Real.pi)) ^ 2 * (D + 3 * Real.log 2) ^ 2 + 16
  let C := Real.sqrt (Q * (B * V) ^ 2 * 8)
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  refine ⟨C, Real.sqrt_nonneg _, lo, hi, hlo, ?_⟩
  intro s j hHigh hR hm
  let b := s.band j
  have hb : 0 < b := (s.slow s.band (by simp)).2.2 j
  have hLow : (r j ^ s.m j)⁻¹ ≤ lo := by
    apply inv_le_of_inv_le₀ hlo
    exact hR.trans ((pow_one (r j)).symm.trans_le (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hm))
  let W := nativeRadialMeshWindows s j
  let : Fact (0 < W.period) := ⟨W.period_pos⟩
  let coeff (i : Fin W.count) (q : RadialMeshIndex) :=
    (logAngularOrder Prod.fst (fun q : RadialMeshIndex => q.2.1) q : ℝ)^2 *
      ‖radialMeshCoefficient W.period (W.left i) (fun k => W.window i k • p k sc) q‖ ^ 2
  have hLocal (i : Fin W.count) : Summable (coeff i) ∧
      ∑' q, coeff i q ≤ Q * (B * V) ^ 2 * nativeRadialMeshWindowRadius s j i ^ 2 := by
    obtain ⟨m, hLeft, hWindow, _⟩ := nativeRadialMeshWindow_unwrap s j i
    have hm : m = (retainedIndex s j i).val := by
      have hL : W.left i = ((retainedIndex s j i).val : ℝ) / 2 - 1 := rfl
      rw [hL] at hLeft
      exact_mod_cast (show (m : ℝ) = ((retainedIndex s j i).val : ℝ) by linarith)
    subst m
    obtain ⟨hP, hS, hBound⟩ := radialMeshPlacedWindow_firstMoment
      (by norm_num : (0 : ℝ) < 1) hB hD hF hχ (retainedIndex s j i).val (0 : Space3) le_rfl (by simp)
    have hEq (q : RadialMeshIndex) := installed_window_coefficients i _ hLeft hWindow hp.1 0 1 F hNative hP q
    have hCoeffs : coeff i = fun q =>
        (logAngularOrder Prod.fst (fun q : RadialMeshIndex => q.2.1) q : ℝ)^2 *
          ‖(radialMeshProductBasis 2).repr (hP.toLp _) q‖ ^ 2 := by
      funext q
      simpa only [coeff, translate_displacement_zero] using congrArg
        (fun u : ℂ => (logAngularOrder Prod.fst (fun q : RadialMeshIndex => q.2.1) q : ℝ)^2 * ‖u‖ ^ 2)
        (hEq q)
    rw [hCoeffs]
    refine ⟨hS, hBound.trans ?_⟩
    simp only [one_pow, mul_one]
    dsimp only [Q, V, nativeRadialMeshWindowRadius]
    exact le_of_eq (by ring)
  have hMoment : (∑ i, ∑' q, coeff i q) ≤ Q * (B * V) ^ 2 * 8 * b ^ 2 := by
    calc
      _ ≤ ∑ i, Q * (B * V) ^ 2 * nativeRadialMeshWindowRadius s j i ^ 2 :=
        Finset.sum_le_sum fun i _ => (hLocal i).2
      _ = (Q * (B * V) ^ 2) * ∑ i, nativeRadialMeshWindowRadius s j i ^ 2 := by rw [Finset.mul_sum]
      _ ≤ (Q * (B * V) ^ 2) * (8 * b ^ 2) :=
        mul_le_mul_of_nonneg_left (nativeRadialMeshWindowRadius_sum_sq s j) (by positivity)
      _ = _ := by ring
  have hZeroLow : ({k : Space3 | ‖k‖ < (r j ^ s.m j)⁻¹}.indicator (fun k => p k sc)) = 0 := by
    funext k
    by_cases hk : k ∈ {u : Space3 | ‖u‖ < (r j ^ s.m j)⁻¹}
    · rw [indicator_of_mem hk, hSupp k (fun h => (show ‖k‖ < (r j ^ s.m j)⁻¹ from hk).not_ge (hLow.trans h.1))]
      rfl
    · simpa only [Pi.zero_apply] using indicator_of_notMem hk (fun u => p u sc)
  have hZeroHigh : ({k : Space3 | b < ‖k‖}.indicator (fun k => p k sc)) = 0 := by
    funext k
    by_cases hk : k ∈ {u : Space3 | b < ‖u‖}
    · rw [indicator_of_mem hk, hSupp k (fun h => (show b < ‖k‖ from hk).not_ge (h.2.trans hHigh))]
      rfl
    · simpa only [Pi.zero_apply] using indicator_of_notMem hk (fun u => p u sc)
  have hErr := nativeRadialPhysicalProject_scalar_error_le p hp.1 hb (fun i => (hLocal i).1)
  dsimp only at hErr
  rw [hZeroLow, hZeroHigh, lpNorm_zero, zero_add, zero_add] at hErr
  refine hErr.trans ?_
  change Real.sqrt (∑ i, ∑' q, coeff i q) / b ^ (32 : ℕ) ≤ C / b ^ (31 : ℕ)
  calc
    _ ≤ (C * b) / b ^ (32 : ℕ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      simpa only [C, Real.sqrt_mul (by positivity : 0 ≤ Q * (B * V) ^ 2 * 8), Real.sqrt_sq hb.le]
        using Real.sqrt_le_sqrt hMoment
    _ = _ := by
      rw [show (32 : ℕ) = 31 + 1 by rfl, pow_succ]
      field_simp

/-- A fixed annular radial probe is reproduced by the actual physical
mesh in scalar Fourier Lebesgue L² at order thirty-one in the bandwidth.
The infrared and ultraviolet windows eventually contain its entire support. -/
theorem regularHeatScheduledTube_probe_native_mesh_rate (s : Schedule) {p : Amp}
    (hp : Annular p) (hradial : radialScalar p) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ j in atTop,
      lpNorm (fun k => nativeRadialPhysicalProject s j p k sc - p k sc) 2 volume ≤
        C / s.band j ^ (31 : ℕ) := by
  obtain ⟨C, hC, lo, hi, _, hPrice⟩ := regularHeatScheduledTube_probe_native_mesh_price hp hradial
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  refine ⟨C, hC, ?_⟩
  filter_upwards [(s.slow s.band (by simp)).1.eventually_ge_atTop hi,
    hr.eventually_ge_atTop lo⁻¹, (s.slow (fun j => (s.m j : ℝ)) (by simp)).1.eventually_ge_atTop 1]
      with j hHigh hR hM
  exact hPrice s j hHigh hR (by exact_mod_cast hM)

end QG.Scalar.Fields
