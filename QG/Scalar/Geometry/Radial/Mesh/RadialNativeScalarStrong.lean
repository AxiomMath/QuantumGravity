import QG.Scalar.Geometry.Radial.Mesh.RadialNativeScalarError
import QG.Scalar.Geometry.Radial.Mesh.RadialFittedAmplitude

/-! Strong scalar convergence of the native Stage action in Fourier Lebesgue measure. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Geometry
open ScalarModel ScalarModel.BH Boson QG.Canonical.BH.FractionSymbol
open private momentumMeshWindow momentumMeshWindow_measurable momentumMeshWindow_supported
  radialMeshLog_mono retainedAt retainedIndex retainedIndex_sum
  from QG.Scalar.Geometry.Radial.Mesh.RadialMeshRetainedWindows
open private projected_scalar_error_of_windows from QG.Scalar.Geometry.Radial.Mesh.RadialNativeScalarError
open private annular_dense_screen physical_mem_screenSpace from QG.Scalar.Geometry.Radial.Mesh.RadialFittedAmplitude
open private amplitude_sum scalar_part_sub normAmp_scalar_part_le
  from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 2048

local instance radialNativeScalarStrongSolid : IsFiniteMeasure solid :=
  inferInstanceAs (IsFiniteMeasure (volume : Measure Space3).toSphere)

local instance radialNativeScalarStrongExponent : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩

private theorem momentumMeshWindow_abs_le_one (m : ℤ) (k : Space3) :
    |momentumMeshWindow m k| ≤ 1 := by
  by_cases hk : k = 0
  · simp [momentumMeshWindow, hk]
  have h := logMeshWindow_squares_le_one (radialMeshLog ‖k‖) {m}
  rw [Finset.sum_singleton, ← sq_abs] at h
  simp only [momentumMeshWindow, ite_eq_right hk]
  nlinarith [abs_nonneg (logMeshWindow m (radialMeshLog ‖k‖))]

private theorem momentumMeshWindow_memLp (m : ℤ) {f : Space3 → ℂ}
    (hf : MemLp f 2 volume) : MemLp (fun k => momentumMeshWindow m k • f k) 2 volume := by
  refine hf.of_le_mul (c := 1) ((momentumMeshWindow_measurable m).aestronglyMeasurable.smul
    hf.aestronglyMeasurable) (.of_forall fun k => ?_)
  change ‖momentumMeshWindow m k • f k‖ ≤ 1 * ‖f k‖
  rw [norm_smul, Real.norm_eq_abs, one_mul]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (momentumMeshWindow_abs_le_one m k) (norm_nonneg (f k))

private theorem local_reconstruction_error_sq_tendsto {a : ℝ} {f : Space3 → ℂ}
    (hf : MemLp f 2 volume) (hBand : ∀ᵐ k ∂volume, k ∉ radialMeshBand a 2 → f k = 0) :
    Tendsto (fun N => lpNorm (fun k => f k -
      radialMeshLocalReconstruction 2 a (radialMeshCutoff N) f k) 2 volume ^ 2) atTop (𝓝 0) := by
  let c (q : RadialMeshIndex) := ‖radialMeshCoefficient 2 a f q‖ ^ 2
  have hSum : Summable c := by
    simpa only [c, radialMeshModeLp_inner hf] using
      (radialMeshModeLp_orthonormal (T := 2) (a := a)).inner_products_summable (x := hf.toLp f)
  have hCut : Tendsto radialMeshCutoff atTop atTop := by
    apply tendsto_atTop.mpr
    intro F
    let q (i : RadialMeshIndex) := logAngularOrder Prod.fst
      (fun i : RadialMeshIndex => i.2.1) i
    filter_upwards [eventually_ge_atTop (F.sup q)] with N hN i hi
    exact (radialMesh_mem_cutoff N i).2 ((Finset.le_sup hi : q i ≤ F.sup q).trans hN)
  have hPartial : Tendsto (fun N => ∑ q ∈ radialMeshCutoff N, c q) atTop (𝓝 (∑' q, c q)) :=
    hSum.hasSum.comp hCut
  have hConst : Tendsto (fun _ : ℕ => ∑' q, c q) atTop (𝓝 (∑' q, c q)) := tendsto_const_nhds
  have hDiff := hConst.sub hPartial
  rw [sub_self] at hDiff
  apply hDiff.congr
  intro N
  let K := radialMeshCutoff N
  rw [radialMeshLocal_parseval hf hBand K]
  change (∑' q, c q) - ∑ q ∈ K, c q = ∑' q, if q ∈ K then 0 else c q
  rw [← hSum.sum_add_tsum_subtype_compl K, add_sub_cancel_left]
  change (∑' q : ↥((↑K : Set RadialMeshIndex)ᶜ), c q) = _
  rw [tsum_subtype]
  apply tsum_congr
  intro q
  by_cases hq : q ∈ K <;> simp [hq]

private theorem scalar_annular_native_error_tendsto (s : Schedule) {z : Amp}
    (hz : Amplitude z) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hAnn : ∀ k, ‖k‖ ∉ Icc a b → z k sc = 0) :
    Tendsto (fun j =>
      lpNorm (fun k => nativeRadialPhysicalProject s j z k sc - z k sc) 2 volume) atTop (𝓝 0) := by
  let F := logMeshRetained (radialMeshLog a) (radialMeshLog b)
  let N (j : ℕ) := ⌈s.band j ^ (32 : ℕ)⌉₊
  let g (m : ℤ) (k : Space3) := momentumMeshWindow m k • z k sc
  let u (j : ℕ) (m : ℤ) :=
    radialMeshLocalReconstruction 2 ((m : ℝ) / 2 - 1) (radialMeshCutoff (N j)) (g m)
  let e (j : ℕ) (m : ℤ) := lpNorm (fun k => g m k - u j m k) 2 volume ^ 2
  have hg (m : ℤ) : MemLp (g m) 2 volume := momentumMeshWindow_memLp m (hz.1 sc)
  have hN : Tendsto N atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [(s.slow s.band (by simp)).1.eventually_ge_atTop (max (n : ℝ) 1)] with j hj
    have hn : (n : ℝ) ≤ s.band j ^ (32 : ℕ) :=
      (le_max_left _ _).trans (hj.trans (le_self_pow₀ ((le_max_right _ _).trans hj) (by decide)))
    have hh := hn.trans (Nat.le_ceil _)
    exact_mod_cast hh
  have he (m : ℤ) : Tendsto (fun j => e j m) atTop (𝓝 0) :=
    (local_reconstruction_error_sq_tendsto (hg m) (.of_forall fun k hk => by
      simp only [g, momentumMeshWindow_supported _ _ hk, zero_smul])).comp hN
  have hFinite : Tendsto (fun j => Real.sqrt (∑ m ∈ F, e j m)) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum F (fun m _ => he m)).sqrt
  have hzero (m : ℤ) (hm : m ∉ F) (k : Space3) : g m k = 0 := by
    by_cases hk : ‖k‖ ∈ Icc a b
    · have hnorm := ha.trans_le hk.1
      have hl := radialMeshLog_mono ha hnorm hk.1
      have hu := radialMeshLog_mono hnorm (ha.trans_le hab) hk.2
      have hk0 := norm_pos_iff.mp hnorm
      have hsep : 3 / 8 ≤ |radialMeshLog ‖k‖ - (m : ℝ) / 2| := by
        dsimp [F, logMeshRetained] at hm
        rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, not_and_or] at hm
        obtain h | h := hm
        · rw [abs_of_nonneg (by linarith)]
          linarith
        · rw [abs_of_nonpos (by linarith)]
          linarith
      simp only [g, momentumMeshWindow, ite_eq_right hk0, logMeshWindow_zero hsep, zero_smul]
    · simp only [g, hAnn _ hk, smul_zero]
  have hBound (j : ℕ) : ∑ m ∈ retainedAt s j, e j m ≤ ∑ m ∈ F, e j m := by
    have hOutside (m : ℤ) (hm : m ∉ F) : e j m = 0 := by
      have h0 : g m = 0 := funext (hzero m hm)
      simp [e, u, h0, radialMeshLocalReconstruction, radialMeshCoefficient]
    calc
      _ = ∑ m ∈ retainedAt s j ∩ F, e j m := by
        symm
        apply Finset.sum_subset Finset.inter_subset_left
        intro m hm hm'
        exact hOutside m (fun h => hm' (Finset.mem_inter.mpr ⟨hm, h⟩))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => sq_nonneg _)
  refine squeeze_zero' (.of_forall fun _ => lpNorm_nonneg) ?_ hFinite
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [(s.slow s.band (by simp)).1.eventually_ge_atTop b,
    hr.eventually_ge_atTop a⁻¹, (s.slow (fun j => (s.m j : ℝ)) (by simp)).1.eventually_ge_atTop 1]
      with j hb hrj hm
  have hm₁ : 1 ≤ s.m j := by exact_mod_cast hm
  have hR : 1 ≤ r j := one_le_pow₀ (by norm_num)
  have hLow : (r j ^ s.m j)⁻¹ ≤ a := by
    apply inv_le_of_inv_le₀ (by positivity)
    exact hrj.trans ((pow_one (r j)).symm.trans_le (pow_le_pow_right₀ hR hm₁))
  let W := nativeRadialMeshWindows s j
  let projected (k : Space3) := nativeRadialPhysicalProject s j z k sc
  have hP : projected =ᵐ[volume] fun k => ∑ i, W.window i k • u j (retainedIndex s j i).val k :=
    .of_forall fun k => by
      have he := congr_fun (nativeRadialMeshCoordinate_project_eq_screen
        (nativeRadialMeshSpeciesCoordinates s j) hz k) sc
      rw [radialMeshFibreProjection_scalar] at he
      exact he
  have htail : (fun k => (1 - ∑ i, W.window i k ^ 2) • z k sc) = 0 := by
    funext k
    by_cases hk : ‖k‖ ∈ Icc a b
    · rw [W.plateau k (hLow.trans hk.1) (hk.2.trans hb), sub_self, zero_smul, Pi.zero_apply]
    · rw [hAnn k hk, smul_zero, Pi.zero_apply]
  have hLocal (i : Fin W.count) :
      MemLp (fun k => W.window i k • z k sc - u j (retainedIndex s j i).val k) 2 volume :=
    (hg _).sub (radialMeshLocalReconstruction_memLp _ _)
  have hErr := projected_scalar_error_of_windows projected z W.window
    (fun i => u j (retainedIndex s j i).val) W.contraction hP hLocal (htail.symm ▸ MemLp.zero)
  rw [htail, lpNorm_zero, zero_add] at hErr
  refine hErr.trans (Real.sqrt_le_sqrt ?_)
  change ∑ i : Fin (retainedAt s j).card, e j (retainedIndex s j i).val ≤ _
  rw [retainedIndex_sum s j (e j)]
  exact hBound j

private theorem native_project_amplitude (s : Schedule) (j : ℕ) (z : Amp) :
    Amplitude (nativeRadialPhysicalProject s j z) := by
  unfold nativeRadialPhysicalProject meshProject
  exact amplitude_sum _ Finset.univ fun i _ =>
    amplitude_smul _ ((nativeRadialMeshSpeciesCoordinates s j).modes.valid i)

private theorem native_project_sub (s : Schedule) (j : ℕ) {z w : Amp}
    (hz : Amplitude z) (hw : Amplitude w) :
    nativeRadialPhysicalProject s j (z - w) =
      nativeRadialPhysicalProject s j z - nativeRadialPhysicalProject s j w := by
  let C := nativeRadialMeshSpeciesCoordinates s j
  have hPair (i : Fin C.modes.d) : pairAmp (C.modes.b i) (z - w) =
      pairAmp (C.modes.b i) z - pairAmp (C.modes.b i) w := by
    rw [← ampLp_inner (C.modes.valid i) (amplitude_sub hz hw), ampLp_sub hz hw, inner_sub_right,
      ampLp_inner (C.modes.valid i) hz, ampLp_inner (C.modes.valid i) hw]
  change meshProject C.modes (radialMeshGram C.coordinate) (z - w) = _
  change meshProject C.modes (radialMeshGram C.coordinate) (z - w) =
    meshProject C.modes (radialMeshGram C.coordinate) z -
      meshProject C.modes (radialMeshGram C.coordinate) w
  simp only [meshProject, Matrix.mulVec, dotProduct, hPair, mul_sub, Finset.sum_sub_distrib, sub_smul]

private theorem approximate_physical_by_annular {z : Amp} (hz : Amplitude z) {ε : ℝ}
    (hε : 0 < ε) : ∃ g, Annular g ∧ normAmp (z - g) < ε := by
  let x : QG.Scalar.Fields.screenSpace := ⟨ampLp z, physical_mem_screenSpace hz⟩
  obtain ⟨v, hv, hd⟩ := Metric.mem_closure_iff.mp (annular_dense_screen x) ε hε
  obtain ⟨g, hg, hgv⟩ : ∃ g, Annular g ∧ ampLp g = (v : RealFrameAmbient) := hv
  refine ⟨g, hg, ?_⟩
  rw [← ampLp_norm (amplitude_sub hz hg.1), ampLp_sub hz hg.1, hgv]
  change dist (ampLp z) (v : RealFrameAmbient) < ε at hd
  simpa only [dist_eq_norm] using hd

/-- Along the original schedule the exact native matrix converges
strongly on the scalar part of every physical Fourier L² amplitude. -/
theorem nativeRadialPhysicalProject_scalar_strong (s : Schedule) {z : Amp} (hz : Amplitude z) :
    Tendsto (fun j => normAmp (scalar (nativeRadialPhysicalProject s j z) - scalar z)) atTop (𝓝 0) := by
  let E (j : ℕ) (u : Amp) := scalar (nativeRadialPhysicalProject s j u) - scalar u
  have hE (j : ℕ) {u : Amp} (hu : Amplitude u) : Amplitude (E j u) :=
    amplitude_sub (amplitude_scalar_part (native_project_amplitude s j u)) (amplitude_scalar_part hu)
  have hErr (j : ℕ) {u : Amp} (hu : Amplitude u) : normAmp (E j u) ≤ 2 * normAmp u := by
    dsimp only [E]
    rw [← scalar_part_sub]
    refine (normAmp_scalar_part_le (amplitude_sub (native_project_amplitude s j u) hu)).trans ?_
    have h := norm_sub_le (ampLp (nativeRadialPhysicalProject s j u)) (ampLp u)
    rw [← ampLp_sub (native_project_amplitude s j u) hu,
      ampLp_norm (amplitude_sub (native_project_amplitude s j u) hu),
      ampLp_norm (native_project_amplitude s j u), ampLp_norm hu] at h
    have hP := nativeRadialMeshCoordinate_normControl (nativeRadialMeshSpeciesCoordinates s j) hu
    change normAmp (nativeRadialPhysicalProject s j u) ≤ normAmp u at hP
    linarith only [h, hP]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g, hg, hNear⟩ := approximate_physical_by_annular hz (show 0 < ε / 4 by positivity)
  obtain ⟨hgAmp, _, a, b, ha, hab, hs⟩ := hg
  have hconv := scalar_annular_native_error_tendsto s hgAmp ha hab.le
    (fun k hk => congrFun (hs k hk) sc)
  filter_upwards [hconv.eventually (Iio_mem_nhds (show 0 < ε / 2 by positivity))]
    with j hj
  have hG : normAmp (E j g) < ε / 2 := by
    dsimp only [E]
    rw [← scalar_part_sub, normAmp_scalar_eq_lpNorm
      (amplitude_sub (native_project_amplitude s j g) hgAmp)]
    exact hj
  have hRel : E j z - E j g = E j (z - g) := by
    simp only [E, native_project_sub s j hz hgAmp, scalar_part_sub]
    abel
  have hSum := norm_add_le (ampLp (E j z - E j g)) (ampLp (E j g))
  rw [← ampLp_add (amplitude_sub (hE j hz) (hE j hgAmp)) (hE j hgAmp), sub_add_cancel,
    ampLp_norm (hE j hz), ampLp_norm (hE j hgAmp), hRel,
    ampLp_norm (hE j (amplitude_sub hz hgAmp))] at hSum
  have hDiff := hErr j (amplitude_sub hz hgAmp)
  change dist (normAmp (E j z)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ normAmp (E j z) from Real.sqrt_nonneg _)]
  linarith only [hSum, hDiff, hG, hNear]

/-- A common stage family that realizes the native scalar matrix on a tail
inherits strong scalar convergence without a separate convergence premise. -/
theorem stage_scalar_strong_of_native_action {s : Schedule} (S : ∀ j, Stage s j)
    {j₀ : ℕ} (hProject : ∀ j ≥ j₀, ∀ z, Amplitude z →
      scalar ((S j).project z) = scalar (nativeRadialPhysicalProject s j z))
    {z : Amp} (hz : Amplitude z) :
    Tendsto (fun j => normAmp (scalar ((S j).project z) - scalar z)) atTop (𝓝 0) := by
  apply (nativeRadialPhysicalProject_scalar_strong s hz).congr'
  filter_upwards [eventually_ge_atTop j₀] with j hj
  rw [hProject j hj z hz]

end QG.Scalar.Geometry
