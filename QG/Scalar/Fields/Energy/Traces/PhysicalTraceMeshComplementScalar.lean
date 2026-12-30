import QG.Scalar.Geometry.Radial.Mesh.RadialNativeScalarError

/-! Fixed-order Parseval estimates for the original species-separated native mesh. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace ENNReal Topology

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.ScalarModel.BH QG.Scalar.Laboratory QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open private projected_scalar_logAngular_error from QG.Scalar.Geometry.Radial.Mesh.RadialNativeScalarError

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 950000

local instance physicalTraceComplementScalarSolid : IsFiniteMeasure solid :=
  inferInstanceAs (IsFiniteMeasure (volume : Measure Space3).toSphere)

local instance physicalTraceComplementScalarPeriod : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩

variable {s : Schedule} {j : ℕ}

/-- The native species-separated operator satisfies the scalar spectral
tail bound at any fixed order, with the exact installed Parseval coefficients. -/
theorem nativeRadialPhysicalProject_scalar_error_of_moment (order : ℕ) (z : Amp) (hz : Amplitude z)
    (hb : 0 < s.band j)
    (hMoment : let W := nativeRadialMeshWindows s j
      letI : Fact (0 < W.period) := ⟨W.period_pos⟩
      ∀ i, Summable (fun q : RadialMeshIndex =>
        (logAngularOrder Prod.fst (fun q : RadialMeshIndex => q.2.1) q : ℝ) ^ (2 * order) *
          ‖radialMeshCoefficient W.period (W.left i) (fun k => W.window i k • z k sc) q‖ ^ 2)) :
    let W := nativeRadialMeshWindows s j
    letI : Fact (0 < W.period) := ⟨W.period_pos⟩
    lpNorm (fun k => nativeRadialPhysicalProject s j z k sc - z k sc) 2 volume ≤
      lpNorm ({k : Space3 | ‖k‖ < (r j ^ s.m j)⁻¹}.indicator (fun k => z k sc)) 2 volume +
      lpNorm ({k : Space3 | s.band j < ‖k‖}.indicator (fun k => z k sc)) 2 volume +
      Real.sqrt (∑ i, ∑' q : RadialMeshIndex,
        (logAngularOrder Prod.fst (fun q : RadialMeshIndex => q.2.1) q : ℝ) ^ (2 * order) *
          ‖radialMeshCoefficient W.period (W.left i) (fun k => W.window i k • z k sc) q‖ ^ 2) /
        s.band j ^ (32 * order) := by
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
    (fun q : RadialMeshIndex => q.2.1) c N order W.contraction hP hLocal hTail hParseval hMoment
  exact hError.trans (add_le_add hEdges (logAngular_resolution_error hb (Real.sqrt_nonneg _) order))

end QG.Scalar.Geometry
