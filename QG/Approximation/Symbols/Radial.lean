import QG.Approximation.Symbols.Parameters

/-! Radial motion. Estimates use only the unit sphere, the compact transition annulus and
the common box, without truncating a shape. -/

noncomputable section
open Set Filter MeasureTheory NormedSpace
open scoped InnerProductSpace Topology
namespace QG.Approximation
open ScalarModel

theorem independent_frequencies :
    ∃ δ : ℕ → ℝ, LinearIndependent ℚ δ ∧ ∀ j, δ j ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨s, hs, he, hi⟩ := exists_linearIndependent ℚ (Ioo (0 : ℝ) 1)
  have hu : Infinite s := by
    refine ⟨fun h => ?_⟩
    have hsp : Countable (Submodule.span ℚ s) := by
      have hc : Countable (Submodule.span ℚ (range (Subtype.val : s → ℝ))) := inferInstance
      rwa [Subtype.range_coe] at hc
    rw [he] at hsp
    have hc : (Ioo (0 : ℝ) 1).Countable :=
      (countable_coe_iff.mp hsp).mono Submodule.subset_span
    have hz := hc.measure_zero volume
    norm_num [Real.volume_Ioo] at hz
  let e := Infinite.natEmbedding s
  exact ⟨Subtype.val ∘ e, hi.comp e e.injective, fun i => hs (e i).property⟩

def angularTerm (D : ShapeFlow) (θ : ShapeData) (n : Space3) (j : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(j : ℤ)-1) * θ (j+1) * Real.exp (D.freq j * ⟪n,D.pole⟫_ℝ ^ 2)

def speed (D : ShapeFlow) (θ : ShapeData) (n : Space3) : ℝ :=
  ∑' j, angularTerm D θ n j

theorem term_bound (D : ShapeFlow) {b : ℕ} (θ : Shape b) {n : Space3} (hn : ‖n‖ = 1) (j : ℕ) :
    ‖angularTerm D (parameter θ).val n j‖ ≤
      (1/2 : ℝ) ^ j * ((b : ℝ) * Real.exp 1 / 2) := by
  have hθ : |(θ (j+1)).val| ≤ b := abs_le.mpr (θ _).property
  have hp := abs_real_inner_le_norm n D.pole
  rw [hn, D.unit, one_mul] at hp
  have he : D.freq j * ⟪n,D.pole⟫_ℝ ^ 2 ≤ 1 :=
    (mul_le_of_le_one_left (sq_nonneg _) (D.range j).2.le).trans
      (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hp)
  rw [angularTerm, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (by positivity : 0 < (2 : ℝ) ^ (-(j : ℤ)-1)),
    zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_neg, zpow_natCast, ← inv_pow]
  calc
    _ ≤ (2:ℝ)⁻¹ ^ j / 2 * b * Real.exp 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hθ (by positivity))
        (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

theorem speed_bound (D : ShapeFlow) {b : ℕ} (θ : Shape b) {n : Space3} (hn : ‖n‖ = 1) :
    |speed D (parameter θ).val n| ≤ b * Real.exp 1 := by
  have hs := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_right
    ((b : ℝ) * Real.exp 1 / 2)
  have h := Summable.of_nonneg_of_le (fun j => norm_nonneg _) (term_bound D θ hn) hs
  rw [← Real.norm_eq_abs, speed]
  refine (norm_tsum_le_tsum_norm h).trans ((h.tsum_le_tsum (term_bound D θ hn) hs).trans ?_)
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  exact le_of_eq (by ring)

theorem continuous_speed (D : ShapeFlow) (b : ℕ) :
    Continuous fun z : Shape b × Metric.sphere (0 : Space3) 1 =>
      speed D (parameter z.1).val z.2.val := by
  refine continuous_tsum (f := fun j (z : Shape b × Metric.sphere (0 : Space3) 1) =>
    angularTerm D (parameter z.1).val z.2.val j)
    (fun j => ?_) ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
      (by norm_num)).mul_right ((b : ℝ) * Real.exp 1 / 2)) (fun j z => ?_)
  · simp only [angularTerm, parameter]
    fun_prop
  · exact term_bound _ _ (by simp) j

theorem cutoff_bound (D : ShapeFlow) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r, |D.cutoff r| ≤ C := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2)).exists_bound_of_continuousOn
    (D.smooth 1).continuous.continuousOn
  refine ⟨max 1 K, le_max_left _ _, fun r => ?_⟩
  rcases le_total r 1 with h|h
  · rw [D.edges.1 _ h, abs_zero]
    exact zero_le_one.trans (le_max_left _ _)
  rcases le_total 2 r with h'|h'
  · rw [D.edges.2 _ h', abs_one]
    exact le_max_left _ _
  rw [← Real.norm_eq_abs]
  exact (hK r ⟨h,h'⟩).trans (le_max_right _ _)

theorem inverse_radius_bound (D : ShapeFlow) {C : ℝ} (hC : 1 ≤ C)
    (hc : ∀ r, |D.cutoff r| ≤ C) {b : ℕ} (θ : Shape b) (k : Space3) :
    ‖k‖ ≤ Real.exp (C * (b * Real.exp 1) + b) * ‖D.change (parameter θ).val k‖ := by
  by_cases hk : k = 0
  · rw [hk, norm_zero]
    positivity
  let n := normalize k
  have hn := norm_normalize hk
  obtain ⟨u, h0, hd, h1⟩ :=
    D.radial (parameter θ).val (parameter θ).property n hn ‖k‖ (norm_nonneg _)
  rw [norm_smul_normalize] at h1
  let B := speed D (parameter θ).val n
  let K := C * (b * Real.exp 1)
  let v (t : ℝ) := u (1-t)
  let v' (t : ℝ) := v t * D.cutoff (v t) * B * (-1)
  have hv (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt v (v' t) t := by
    have ht' : 1-t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    exact (hd (1-t) ht').comp t ((hasDerivAt_id' t).const_sub 1)
  have hK (t : ℝ) : ‖v' t‖ ≤ K * ‖v t‖ + 0 := by
    unfold v'
    simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_one, mul_one, add_zero]
    calc
      _ ≤ |v t| * C * (b * Real.exp 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hc _) (abs_nonneg _))
          (speed_bound D θ hn) (abs_nonneg _) (mul_nonneg (abs_nonneg _) (by linarith))
      _ = _ := by unfold K; ring
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := v) (f' := v')
    (a := 0) (b := 1) (fun t ht => (hv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hv t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    le_rfl (fun t _ => hK t) 1 (right_mem_Icc.mpr zero_le_one)
  simp only [v, sub_self, h0, Real.norm_of_nonneg (norm_nonneg k), gronwallBound_ε0,
    sub_zero, mul_one] at hg
  refine hg.trans ?_
  rw [h1, norm_smul, hn, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_of_pos (Real.exp_pos _)]
  have hθ : -(b : ℝ) ≤ (parameter θ).val 0 := (θ 0).property.1
  calc
    _ ≤ |u 1| * Real.exp (K + b + (parameter θ).val 0) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (abs_nonneg _)
    _ = _ := by rw [Real.exp_add (K + _ )]; unfold K; ring

end QG.Approximation
