import QG.Scalar.Geometry.Radial.Mesh.RadialMeshRetainedWindows

/-! Norm and subspace bounds for the native scalar compression. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Geometry
open QG.ScalarModel

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

local instance : IsFiniteMeasure solid :=
  inferInstanceAs (IsFiniteMeasure (volume : Measure Space3).toSphere)

local instance : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

variable {T a : ℝ} [Fact (0 < T)]

/-- The local mode as an element of the scalar Fourier Hilbert space. -/
def radialMeshModeLp (T a : ℝ) [Fact (0 < T)] (i : RadialMeshIndex) :
    Lp ℂ 2 (volume : Measure Space3) :=
  (radialMeshLocalMode_memLp i).toLp (radialMeshLocalMode T a i)

theorem radialMeshModeLp_inner {f : Space3 → ℂ} (hf : MemLp f 2 volume)
    (i : RadialMeshIndex) :
    ⟪radialMeshModeLp T a i, hf.toLp f⟫_ℂ = radialMeshCoefficient T a f i := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(radialMeshLocalMode_memLp (T := T) (a := a) i).coeFn_toLp, hf.coeFn_toLp] with k hk hg
  rw [show radialMeshModeLp T a i k = radialMeshLocalMode T a i k from hk, hg, RCLike.inner_apply']

theorem radialMeshModeLp_orthonormal : Orthonormal ℂ (radialMeshModeLp T a) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [show radialMeshModeLp T a j =
      (radialMeshLocalMode_memLp j).toLp (radialMeshLocalMode T a j) from rfl,
    radialMeshModeLp_inner, radialMeshCoefficient_pull (radialMeshLocalMode_measurable _) _]
  have hLj := radialMeshPull_memLp (T := T) (a := a) (radialMeshLocalMode_measurable j)
    ((radialMeshLocalMode_memLp (T := T) (a := a) j).restrict _)
  have hC := radialMeshProduct_repr hLj i
  have hLp : hLj.toLp _ = radialMeshProductBasis T j := by
    rw [radialMeshProductBasis_apply]
    apply Lp.ext
    have hPull : radialMeshPull T a (radialMeshLocalMode T a j) =ᵐ[radialMeshMeasure T]
        radialMeshProductMode j := .of_forall (congrFun (radialMeshPull_localMode j))
    exact hLj.coeFn_toLp.trans (hPull.trans
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) _ _).symm)
  rw [← hC, hLp, HilbertBasis.repr_apply_apply]
  exact (orthonormal_iff_ite.mp (radialMeshProductBasis T).orthonormal) i j

theorem radialMeshLocalReconstruction_memLp (K : Finset RadialMeshIndex) (f : Space3 → ℂ) :
    MemLp (radialMeshLocalReconstruction T a K f) 2 volume := by
  refine memLp_finsetSum K fun i _ => ?_
  change MemLp (radialMeshCoefficient T a f i • radialMeshLocalMode T a i) 2 volume
  exact (radialMeshLocalMode_memLp i).const_smul _

/-- Local orthogonal truncation is an L² contraction in Fourier
Lebesgue measure. -/
theorem radialMeshLocalReconstruction_norm_le (K : Finset RadialMeshIndex)
    {f : Space3 → ℂ} (hf : MemLp f 2 volume) :
    lpNorm (radialMeshLocalReconstruction T a K f) 2 volume ≤ lpNorm f 2 volume := by
  let B := radialMeshModeLp T a
  let C (i : RadialMeshIndex) := radialMeshCoefficient T a f i
  let x := hf.toLp f
  let y := ∑ i ∈ K, C i • B i
  let R := radialMeshLocalReconstruction T a K f
  have hR := radialMeshLocalReconstruction_memLp (T := T) (a := a) K f
  have hEq : hR.toLp R = y := by
    apply Lp.ext
    refine hR.coeFn_toLp.trans ?_
    refine ((Lp.coeFn_finsetSum K (fun i => C i • B i)).trans ?_).symm
    have hs := eventuallyEq_sum (s := K) fun i _ => (Lp.coeFn_smul (C i) (B i)).trans
      ((radialMeshLocalMode_memLp i).coeFn_toLp.const_smul (C i))
    exact hs.trans (.of_forall fun k => by simp [C, radialMeshLocalReconstruction])
  have hN : lpNorm R 2 volume = ‖y‖ := by rw [← hEq, Lp.norm_toLp, toReal_eLpNorm]
  have hX : lpNorm f 2 volume = ‖x‖ := by rw [Lp.norm_toLp, toReal_eLpNorm]
  have ho : Orthonormal ℂ B := radialMeshModeLp_orthonormal
  have hC (i) : C i = ⟪B i, x⟫_ℂ := (radialMeshModeLp_inner hf i).symm
  rw [show lpNorm (radialMeshLocalReconstruction T a K f) 2 volume = _ from hN, hX]
  have hB := ho.sum_inner_products_le (s := K) x
  have hy : ‖y‖ ^ 2 = ∑ i ∈ K, ‖C i‖ ^ 2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), ho.inner_sum]
    change Complex.reCLM (∑ i ∈ K, conj (C i) * C i) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [Complex.mul_conj, mul_comm, Complex.sq_norm]
  simp_rw [← hC] at hB
  nlinarith [norm_nonneg y, norm_nonneg x]


open private lpNorm_two_sq_complex from QG.Scalar.Geometry.Radial.Mesh.RadialPlacedOverlap

variable {s : ScalarModel.BH.Schedule} {j : ℕ}

/-- The native scalar compression before identification with stage coordinates. -/
def radialMeshScalarOperator (W : RadialMeshWindows s j) (f : Space3 → ℂ) (k : Space3) : ℂ :=
  letI : Fact (0 < W.period) := ⟨W.period_pos⟩
  ∑ i, W.window i k • radialMeshLocalReconstruction W.period (W.left i)
    (radialMeshCutoff ⌈s.band j ^ (32 : ℕ)⌉₊) (fun p => W.window i p • f p) k

/-- The squared partition and orthogonal cutoffs give a contraction on
the whole scalar Fourier L² space at each stage. -/
theorem radialMeshScalarOperator_norm_le (W : RadialMeshWindows s j) {f : Space3 → ℂ}
    (hf : MemLp f 2 volume) : lpNorm (radialMeshScalarOperator W f) 2 volume ≤ lpNorm f 2 volume := by
  let : Fact (0 < W.period) := ⟨W.period_pos⟩
  let g (i : Fin W.count) (k : Space3) := W.window i k • f k
  let K := radialMeshCutoff ⌈s.band j ^ (32 : ℕ)⌉₊
  let u (i : Fin W.count) := radialMeshLocalReconstruction W.period (W.left i) K (g i)
  have hg (i) : MemLp (g i) 2 volume := by
    refine hf.of_le_mul (c := 1) ((W.measurable i).aestronglyMeasurable.smul hf.aestronglyMeasurable)
      (.of_forall fun k => ?_)
    change ‖W.window i k • f k‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (W.window_abs_le_one i k) (norm_nonneg _)
  have hu (i) : MemLp (u i) 2 volume := radialMeshLocalReconstruction_memLp _ _
  have hEnergy : (∑ i, lpNorm (g i) 2 volume ^ 2) ≤ lpNorm f 2 volume ^ 2 := by
    simp_rw [lpNorm_two_sq_complex (hg _).aestronglyMeasurable]
    rw [lpNorm_two_sq_complex hf.aestronglyMeasurable,
      ← integral_finsetSum _ (fun i _ => (hg i).integrable_norm_pow (by decide))]
    refine integral_mono (integrable_finsetSum _ (fun i _ => (hg i).integrable_norm_pow (by decide)))
      (hf.integrable_norm_pow (by decide)) (fun k => ?_)
    simp only [g, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right (W.contraction k) (sq_nonneg _)).trans_eq (one_mul _)
  calc
    _ ≤ Real.sqrt (∑ i, lpNorm (u i) 2 volume ^ 2) :=
      lpNorm_squared_window_sum_le W.window u W.contraction hu
    _ ≤ Real.sqrt (∑ i, lpNorm (g i) 2 volume ^ 2) := by
      apply Real.sqrt_le_sqrt (Finset.sum_le_sum (fun i _ => ?_))
      have h := radialMeshLocalReconstruction_norm_le (T := W.period) (a := W.left i) K (hg i)
      exact pow_le_pow_left₀ lpNorm_nonneg h _
    _ ≤ _ := (Real.sqrt_le_sqrt hEnergy).trans_eq (Real.sqrt_sq lpNorm_nonneg)

end QG.Scalar.Geometry
