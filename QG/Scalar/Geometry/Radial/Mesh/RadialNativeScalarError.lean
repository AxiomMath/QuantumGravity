import QG.Scalar.Geometry.Radial.Mesh.RadialCompactMeshMoment
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshInfraredBound

/-! Quantitative scalar Lebesgue L² error for the native operator. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace ENNReal Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Scalar.Laboratory QG.Canonical.BH
open QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (Schedule active r units)
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 950000

local instance radialNativeScalarErrorLocal1 : IsFiniteMeasure solid :=
  inferInstanceAs (IsFiniteMeasure (volume : Measure Space3).toSphere)

local instance radialNativeScalarErrorLocal2 : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩

private theorem projected_scalar_error_of_windows {ι : Type*} [Fintype ι]
    (projected : Space3 → ℂ) (z : Amp) (χ : ι → Space3 → ℝ) (u : ι → Space3 → ℂ)
    (hχ : ∀ k, ∑ i, χ i k ^ 2 ≤ 1)
    (hP : (fun k => projected k) =ᵐ[volume] fun k => ∑ i, χ i k • u i k)
    (hLocal : ∀ i, MemLp (fun k => χ i k • z k sc - u i k) 2 volume)
    (hTail : MemLp (fun k => (1 - ∑ i, χ i k ^ 2) • z k sc) 2 volume) :
    lpNorm (fun k => projected k - z k sc) 2 volume ≤
      lpNorm (fun k => (1 - ∑ i, χ i k ^ 2) • z k sc) 2 volume +
        Real.sqrt (∑ i, lpNorm (fun k => χ i k • z k sc - u i k) 2 volume ^ 2) := by
  let tail (k : Space3) := (1 - ∑ i, χ i k ^ 2) • z k sc
  let e (i : ι) (k : Space3) := χ i k • z k sc - u i k
  let localError (k : Space3) := ∑ i, χ i k • e i k
  have he : (fun k => projected k - z k sc) =ᵐ[volume] -(tail + localError) := by
    filter_upwards [hP] with k hk
    rw [hk]
    have hSum : (∑ i, (χ i k * χ i k) • z k sc) =
        (∑ i, χ i k ^ 2) • z k sc := by
      rw [Finset.sum_smul]
      simp only [pow_two]
    simp only [Pi.neg_apply, Pi.add_apply, tail, localError, e, smul_sub, smul_smul]
    rw [Finset.sum_sub_distrib, hSum, sub_smul, one_smul]
    abel
  rw [show lpNorm (fun k => projected k - z k sc) 2 volume =
      lpNorm (-(tail + localError)) 2 volume from congrArg ENNReal.toReal (eLpNorm_congr_ae he),
    lpNorm_neg]
  exact (lpNorm_add_le hTail (by norm_num)).trans
    (add_le_add le_rfl (lpNorm_squared_window_sum_le χ e hχ hLocal))


private theorem projected_scalar_logAngular_error {ι κ : Type*} [Fintype ι]
    (projected : Space3 → ℂ) (z : Amp) (χ : ι → Space3 → ℝ) (u : ι → Space3 → ℂ)
    (f : κ → ℤ) (ell : κ → ℕ) (c : ι → κ → ℂ) (N p : ℕ)
    (hχ : ∀ k, ∑ i, χ i k ^ 2 ≤ 1)
    (hP : (fun k => projected k) =ᵐ[volume] fun k => ∑ i, χ i k • u i k)
    (hLocal : ∀ i, MemLp (fun k => χ i k • z k sc - u i k) 2 volume)
    (hTail : MemLp (fun k => (1 - ∑ i, χ i k ^ 2) • z k sc) 2 volume)
    (hParseval : ∀ i, lpNorm (fun k => χ i k • z k sc - u i k) 2 volume ^ 2 =
      ∑' l, if N < logAngularOrder f ell l then ‖c i l‖ ^ 2 else 0)
    (hMom : ∀ i, Summable (fun l => (logAngularOrder f ell l : ℝ) ^ (2 * p) * ‖c i l‖ ^ 2)) :
    lpNorm (fun k => projected k - z k sc) 2 volume ≤
      lpNorm (fun k => (1 - ∑ i, χ i k ^ 2) • z k sc) 2 volume +
        Real.sqrt (∑ i, ∑' l, (logAngularOrder f ell l : ℝ) ^ (2 * p) * ‖c i l‖ ^ 2) /
          ((N : ℝ) + 1) ^ p := by
  refine (projected_scalar_error_of_windows projected z χ u hχ hP hLocal hTail).trans ?_
  apply add_le_add le_rfl
  have hSum : (∑ i, lpNorm (fun k => χ i k • z k sc - u i k) 2 volume ^ 2) ≤
      (∑ i, ∑' l, (logAngularOrder f ell l : ℝ) ^ (2 * p) * ‖c i l‖ ^ 2) /
        ((N : ℝ) + 1) ^ (2 * p) := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i _ =>
      (hParseval i).trans_le (logAngular_coefficient_tail_le f ell (c i) N p (hMom i))
  refine (Real.sqrt_le_sqrt hSum).trans_eq ?_
  rw [Real.sqrt_div (Finset.sum_nonneg (fun i _ => tsum_nonneg (fun _ => by positivity))),
    mul_comm 2 p, pow_mul, Real.sqrt_sq (by positivity)]


variable {s : Schedule} {j : ℕ}

/-- The native species-separated operator satisfies the scalar spectral
tail bound on every physical amplitude with finite local first moments. -/
theorem nativeRadialPhysicalProject_scalar_error_le (z : Amp) (hz : Amplitude z)
    (hb : 0 < s.band j)
    (hMoment : let W := nativeRadialMeshWindows s j
      letI : Fact (0 < W.period) := ⟨W.period_pos⟩
      ∀ i, Summable (fun q : RadialMeshIndex =>
        (logAngularOrder Prod.fst (fun q : RadialMeshIndex => q.2.1) q : ℝ)^2 *
          ‖radialMeshCoefficient W.period (W.left i) (fun k => W.window i k • z k sc) q‖ ^ 2)) :
    let W := nativeRadialMeshWindows s j
    letI : Fact (0 < W.period) := ⟨W.period_pos⟩
    lpNorm (fun k => nativeRadialPhysicalProject s j z k sc - z k sc) 2 volume ≤
      lpNorm ({k : Space3 | ‖k‖ < (r j ^ s.m j)⁻¹}.indicator (fun k => z k sc)) 2 volume +
      lpNorm ({k : Space3 | s.band j < ‖k‖}.indicator (fun k => z k sc)) 2 volume +
      Real.sqrt (∑ i, ∑' q : RadialMeshIndex,
        (logAngularOrder Prod.fst (fun q : RadialMeshIndex => q.2.1) q : ℝ)^2 *
          ‖radialMeshCoefficient W.period (W.left i) (fun k => W.window i k • z k sc) q‖ ^ 2) /
        s.band j ^ 32 := by
  let W := nativeRadialMeshWindows s j
  let : Fact (0 < W.period) := ⟨W.period_pos⟩
  let f (i : Fin W.count) (k : Space3) := W.window i k • z k sc
  let N := ⌈s.band j ^ (32 : ℕ)⌉₊
  let K := radialMeshCutoff N
  let c (i : Fin W.count) := radialMeshCoefficient W.period (W.left i) (f i)
  let reconstruction (i : Fin W.count) := radialMeshLocalReconstruction W.period (W.left i) K (f i)
  have hLp (i : Fin W.count) : MemLp (f i) 2 volume := by
    refine (hz.1 sc).of_le_mul (c := 1)
      ((W.measurable i).aestronglyMeasurable.smul (hz.1 sc).aestronglyMeasurable)
      (.of_forall fun k => ?_)
    change ‖W.window i k • z k sc‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (W.window_abs_le_one i k) (norm_nonneg _)
  have hP : (fun k => nativeRadialPhysicalProject s j z k sc) =ᵐ[volume]
      fun k => ∑ i, W.window i k • reconstruction i k := .of_forall fun k => by
    have he := congr_fun (nativeRadialMeshCoordinate_project_eq_screen
      (nativeRadialMeshSpeciesCoordinates s j) hz k) sc
    rw [radialMeshFibreProjection_scalar] at he
    exact he
  have hLocal (i : Fin W.count) : MemLp (fun k => f i k - reconstruction i k) 2 volume :=
    (hLp i).sub (memLp_finsetSum K fun q _ => by
      change MemLp (c i q • radialMeshLocalMode W.period (W.left i) q) 2 volume
      exact (radialMeshLocalMode_memLp q).const_smul _)
  have hParseval (i : Fin W.count) : lpNorm (fun k => f i k - reconstruction i k) 2 volume ^ 2 =
      ∑' q, if N < logAngularOrder Prod.fst (fun q : RadialMeshIndex => q.2.1) q then
        ‖c i q‖ ^ 2 else 0 := by
    change lpNorm (fun k => f i k - radialMeshLocalReconstruction W.period (W.left i) K (f i) k)
      2 volume ^ 2 = _
    rw [radialMeshLocal_parseval (hLp i) (.of_forall fun k hk => by simp [f, W.supported i k hk]) K]
    apply tsum_congr
    intro q
    simp only [K, radialMesh_mem_cutoff]
    by_cases h : logAngularOrder Prod.fst (fun q : RadialMeshIndex => q.2.1) q ≤ N
    · simp [h, Nat.not_lt.mpr h]
    · simp [h, Nat.lt_of_not_ge h, c]
  obtain ⟨hTail, hEdges⟩ := scalar_squared_window_omission_le_tails W.window
    (fun k => z k sc) (r j ^ s.m j)⁻¹ (s.band j) W.measurable (hz.1 sc) W.contraction W.plateau
  have hError := projected_scalar_logAngular_error _ z W.window reconstruction Prod.fst
    (fun q : RadialMeshIndex => q.2.1) c N 1 W.contraction hP hLocal hTail hParseval hMoment
  exact hError.trans (add_le_add hEdges (logAngular_resolution_error hb (Real.sqrt_nonneg _) 1))

end QG.Scalar.Geometry
