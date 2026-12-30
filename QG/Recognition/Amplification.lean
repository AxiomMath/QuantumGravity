import QG.Recognition.Products

/-! Coordinate action on the fixed idle space and its strong limits. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {H K : Hilbert} {R ι : Type} {l : Filter ι}

theorem idleBound {v : Idle H R} {w : Idle K R} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j, ‖w j‖ ≤ c * ‖v j‖) : ‖w‖ ≤ c * ‖v‖ := by
  have he : ‖(c : ℂ) • v‖ = c * ‖v‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc]
  rw [← he]
  apply lp.norm_mono (by norm_num)
  intro j
  change ‖w j‖ ≤ ‖(c : ℂ) • v j‖
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc]
  exact h j

def amplify (R : Type) (T : Between H K) : Idle H R →L[ℂ] Idle K R :=
  let L : Idle H R →ₗ[ℂ] Idle K R := {
    toFun := fun v => ⟨fun j => T (v j),
      Memℓp.mono ((lp.memℓp v).norm.const_mul ‖T‖) (fun j => T.le_opNorm (v j))⟩
    map_add' := fun v w => lp.ext (funext fun j => map_add T (v j) (w j))
    map_smul' := fun a v => lp.ext (funext fun j => map_smul T a (v j)) }
  L.mkContinuous ‖T‖ fun v => idleBound (norm_nonneg T) fun j => T.le_opNorm (v j)

theorem amplifyApply (T : Between H K) (v : Idle H R) (j : R) :
    amplify R T v j = T (v j) := rfl

theorem amplifyBound (R : Type) (T : Between H K) : ‖amplify R T‖ ≤ ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v =>
    idleBound (norm_nonneg T) fun j => T.le_opNorm (v j)

theorem amplifyUnit (J : Unitary H K) (v : Idle H R) :
    ‖amplify R J.toLinearIsometry.toContinuousLinearMap v‖ = ‖v‖ := by
  have he (j : R) : ‖amplify R J.toLinearIsometry.toContinuousLinearMap v j‖ = ‖v j‖ :=
    J.norm_map (v j)
  exact le_antisymm (lp.norm_mono (by norm_num) fun j => (he j).le)
    (lp.norm_mono (by norm_num) fun j => (he j).ge)

theorem amplifyLimits {U : ι → Op H} {V : Op H} {M : ℝ} (hu : ∀ i, ‖U i‖ ≤ M)
    (h : ∀ v, Tendsto (fun i => U i v) l (𝓝 (V v))) (v : Idle H R) :
    Tendsto (fun i => amplify R (U i) v) l (𝓝 (amplify R V v)) := by
  have hl := seriesStrong (H := H) (x := fun j => v j) (idleSquare v).summable
    (l := l) (U := fun i => U i - V) (M := M + ‖V‖)
    (fun i => norm_sub_le_of_le (hu i) le_rfl) (fun x => by
      simpa only [sub_self, sub_apply] using (h x).sub (tendsto_const_nhds (x := V x)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply (show Tendsto (fun i => Real.sqrt (∑' j, ‖(U i - V) (v j)‖ ^ 2)) l (𝓝 0) by
    simpa using hl.sqrt).congr
  intro i
  change Real.sqrt (∑' j, ‖(amplify R (U i) v - amplify R V v) j‖ ^ 2) = _
  rw [(idleSquare _).tsum_eq, Real.sqrt_sq (norm_nonneg _)]

theorem pullDensity (J : Unitary H K) (σ : Density (Idle K R)) :
    ∃ ρ, Included J.toLinearIsometry ρ σ := by
  let T := J.symm.toLinearIsometry.toContinuousLinearMap
  let ρ : Density (Idle H R) := {
    vec := fun n => amplify R T (σ.vec n)
    trace_one := by simpa only [amplifyUnit, T] using σ.trace_one }
  refine ⟨ρ, fun i j B => tsum_congr fun n => ?_⟩
  change ⟪_, B _⟫_ℂ = ⟪J.symm (σ.vec n i), J.toLinearIsometry.toContinuousLinearMap.adjoint
    (B (J (J.symm (σ.vec n j))))⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right, J.apply_symm_apply]
  exact (congrArg (fun w => ⟪w, B (σ.vec n j)⟫_ℂ) (J.apply_symm_apply (σ.vec n i))).symm

theorem includedBlock {J : Unitary H K} {ρ : Density (Idle H R)} {σ : Density (Idle K R)}
    (h : Included J.toLinearIsometry ρ σ) (i j : R) (T : Op H) :
    block ρ i j T = block σ i j (carry J T) := by
  rw [h]
  refine tsum_congr fun n => ?_
  change ⟪_, T _⟫_ℂ = ⟪_, J.toLinearIsometry.toContinuousLinearMap.adjoint
    (carry J T (J (ρ.vec n j)))⟫_ℂ
  rw [carryAt]
  exact congrArg (fun v => ⟪ρ.vec n i, v⟫_ℂ) (adjointIso J.toLinearIsometry (T (ρ.vec n j))).symm

end QG.Recognition
