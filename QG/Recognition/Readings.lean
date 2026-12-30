import QG.ScalarModel.Recognition

/-! Normal readings of bounded operators in the trace presentation. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {V ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {l : Filter ι}
    {T : V →L[ℂ] V} {M : ℝ}

theorem diagonalBound (ht : ‖T‖ ≤ M) (v : V) : ‖⟪v, T v⟫_ℂ‖ ≤ M * ‖v‖ ^ 2 := by
  calc
    _ ≤ ‖v‖ * ‖T v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (M * ‖v‖) := mul_le_mul_of_nonneg_left
      ((T.le_opNorm v).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

theorem readSum (ρ : Density V) (T : V →L[ℂ] V) :
    HasSum (fun n => ⟪ρ.vec n, T (ρ.vec n)⟫_ℂ) (ρ.read T) :=
  (Summable.of_norm_bounded (ρ.trace_one.summable.mul_left ‖T‖)
    (fun n => diagonalBound (T := T) le_rfl (ρ.vec n))).hasSum

theorem readBound (ρ : Density V) (T : V →L[ℂ] V) : ‖ρ.read T‖ ≤ ‖T‖ := by
  simpa only [mul_one] using (readSum ρ T).norm_le_of_bounded (ρ.trace_one.mul_left ‖T‖)
    (fun n => diagonalBound le_rfl (ρ.vec n))

theorem readScale (ρ : Density V) (c : ℂ) (T : V →L[ℂ] V) : ρ.read (c • T) = c * ρ.read T := by
  simp only [Density.read, smul_apply, inner_smul_right, tsum_mul_left]

theorem readLimit (ρ : Density V) {U : ι → V →L[ℂ] V} (hu : ∀ i, ‖U i‖ ≤ M)
    (h : ∀ v, Tendsto (fun i => U i v) l (𝓝 (T v))) :
    Tendsto (fun i => ρ.read (U i)) l (𝓝 (ρ.read T)) :=
  tendsto_tsum_of_dominated_convergence (ρ.trace_one.summable.mul_left M)
    (fun n => tendsto_const_nhds.inner (𝕜 := ℂ) (h (ρ.vec n)))
    (Eventually.of_forall fun i n => diagonalBound (hu i) (ρ.vec n))

def unitReadings (ρ σ : Density V) : Set ℝ :=
  {r | ∃ T ∈ (Set.univ : Set (V →L[ℂ] V)), ‖T‖ ≤ 1 ∧ r = ‖ρ.read T - σ.read T‖}

theorem zeroReading (ρ σ : Density V) : (0 : ℝ) ∈ unitReadings ρ σ :=
  ⟨0, Set.mem_univ _, by simp, by simp [Density.read]⟩

theorem unitBound (ρ σ : Density V) : BddAbove (unitReadings ρ σ) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨T, _, ht, rfl⟩
  exact (norm_sub_le_of_le ((readBound ρ T).trans ht) ((readBound σ T).trans ht)).trans_eq
    (by norm_num)

theorem predualPos (ρ σ : Density V) : 0 ≤ predual ρ σ :=
  le_csSup (unitBound ρ σ) (zeroReading ρ σ)

theorem predualBound (ρ σ : Density V) (hm : 0 < M) (ht : ‖T‖ ≤ M) :
    ‖ρ.read T - σ.read T‖ ≤ M * predual ρ σ := by
  have h : ‖((M⁻¹ : ℝ) : ℂ) • T‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hm,
      mul_one]
    exact ht
  have he : ‖ρ.read (((M⁻¹ : ℝ) : ℂ) • T) - σ.read (((M⁻¹ : ℝ) : ℂ) • T)‖ ≤ predual ρ σ :=
    le_csSup (unitBound ρ σ) ⟨_, Set.mem_univ _, h, rfl⟩
  rwa [readScale, readScale, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hm] at he

theorem varyingReadLimit {ρ : ι → Density V} {σ : Density V}
    (hp : Tendsto (fun i => predual (ρ i) σ) l (𝓝 0)) {U : ι → V →L[ℂ] V}
    (hm : 0 < M) (hu : ∀ i, ‖U i‖ ≤ M) (h : ∀ v, Tendsto (fun i => U i v) l (𝓝 (T v))) :
    Tendsto (fun i => (ρ i).read (U i)) l (𝓝 (σ.read T)) := by
  have he : Tendsto (fun i => (ρ i).read (U i) - σ.read (U i)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun i => predualBound (ρ i) σ hm (hu i))
    simpa only [mul_zero] using hp.const_mul M
  simpa only [sub_add_cancel, zero_add] using he.add (readLimit σ hu h)

end QG.Recognition
