import QG.Scalar.Scattering.Radial.RadialClipSumPointwise
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The finite bilinear bound for the clipped count weights. -/

noncomputable section
open scoped BigOperators
namespace QG.Scalar.Scattering

open private radialClipBase radialClipMajorant radialClipDecay radialClip_pointwise
  from QG.Scalar.Scattering.Radial.RadialClipSumPointwise

private def radialClipRowBound : ℝ :=
  2 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹

private theorem radialClipRowBound_nonneg : 0 ≤ radialClipRowBound := by
  unfold radialClipRowBound
  exact mul_nonneg (by norm_num)
    (inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))))

private theorem radialClipDecay_nonneg (i j : ℕ) : 0 ≤ radialClipDecay i j :=
  (Real.exp_pos _).le

private theorem radialClipDecay_symm (i j : ℕ) : radialClipDecay i j = radialClipDecay j i := by
  unfold radialClipDecay
  rw [abs_sub_comm]

private theorem radialClipDecay_rows (s : Finset ℕ) (i : ℕ) :
    (∑ j ∈ s, radialClipDecay i j) ≤ radialClipRowBound := by
  let q := Real.exp (-(1 / 2 : ℝ))
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hgeom (u : Finset ℕ) : (∑ j ∈ u, q ^ j) ≤ (1 - q)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hq hq₁]
    exact (summable_geometric_of_lt_one hq hq₁).sum_le_tsum u (fun j _ => pow_nonneg hq j)
  have hleft : (∑ j ∈ s.filter (fun j => j ≤ i), radialClipDecay i j) ≤ (1 - q)⁻¹ := by
    calc
      _ = ∑ j ∈ s.filter (fun j => j ≤ i), q ^ (i - j) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hij := (Finset.mem_filter.mp hj).2
        have hij' : (j : ℝ) ≤ i := by exact_mod_cast hij
        rw [radialClipDecay, abs_of_nonneg (sub_nonneg.mpr hij')]
        dsimp only [q]
        rw [← Real.exp_nat_mul, Nat.cast_sub hij]
        congr 1
        ring
      _ = ∑ k ∈ (s.filter (fun j => j ≤ i)).image (fun j => i - j), q ^ k := by
        symm
        apply Finset.sum_image
        intro j hj k hk hjk
        have hji := (Finset.mem_filter.mp hj).2
        have hki := (Finset.mem_filter.mp hk).2
        change i - j = i - k at hjk
        omega
      _ ≤ _ := hgeom _
  have hright : (∑ j ∈ s.filter (fun j => ¬ j ≤ i), radialClipDecay i j) ≤ (1 - q)⁻¹ := by
    calc
      _ = ∑ j ∈ s.filter (fun j => ¬ j ≤ i), q ^ (j - i) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hij : i ≤ j := Nat.le_of_lt (Nat.lt_of_not_ge (Finset.mem_filter.mp hj).2)
        have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
        rw [radialClipDecay, abs_of_nonpos (sub_nonpos.mpr hij')]
        dsimp only [q]
        rw [← Real.exp_nat_mul, Nat.cast_sub hij]
        congr 1
        ring
      _ = ∑ k ∈ (s.filter (fun j => ¬ j ≤ i)).image (fun j => j - i), q ^ k := by
        symm
        apply Finset.sum_image
        intro j hj k hk hjk
        have hji := (Finset.mem_filter.mp hj).2
        have hki := (Finset.mem_filter.mp hk).2
        change j - i = k - i at hjk
        omega
      _ ≤ _ := hgeom _
  rw [← Finset.sum_filter_add_sum_filter_not s (fun j => j ≤ i) (radialClipDecay i)]
  simpa only [radialClipRowBound, q, two_mul] using add_le_add hleft hright

private theorem radialClipDecay_schur (s t : Finset ℕ) (A B : ℕ → ℝ) :
    (∑ i ∈ s, ∑ j ∈ t, radialClipDecay i j * A i * B j) ≤
      radialClipRowBound * Real.sqrt (∑ i ∈ s, (A i)^2) *
        Real.sqrt (∑ j ∈ t, (B j)^2) := by
  let f : ℕ × ℕ → ℝ := fun x => Real.sqrt (radialClipDecay x.1 x.2) * A x.1
  let g : ℕ × ℕ → ℝ := fun x => Real.sqrt (radialClipDecay x.1 x.2) * B x.2
  have hf : ∀ x, f x ^ 2 = radialClipDecay x.1 x.2 * A x.1 ^ 2 := by
    intro x
    dsimp only [f]
    rw [mul_pow, Real.sq_sqrt (radialClipDecay_nonneg _ _)]
  have hg : ∀ x, g x ^ 2 = radialClipDecay x.1 x.2 * B x.2 ^ 2 := by
    intro x
    dsimp only [g]
    rw [mul_pow, Real.sq_sqrt (radialClipDecay_nonneg _ _)]
  have hrow : (∑ x ∈ s ×ˢ t, f x ^ 2) ≤ radialClipRowBound * ∑ i ∈ s, A i ^ 2 := by
    simp only [hf, Finset.sum_product, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (radialClipDecay_rows t i) (sq_nonneg _)
  have hcol : (∑ x ∈ s ×ˢ t, g x ^ 2) ≤ radialClipRowBound * ∑ j ∈ t, B j ^ 2 := by
    simp only [hg, Finset.sum_product, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j _
    rw [← Finset.sum_mul]
    simp_rw [radialClipDecay_symm _ j]
    exact mul_le_mul_of_nonneg_right (radialClipDecay_rows s j) (sq_nonneg _)
  calc
    _ = ∑ x ∈ s ×ˢ t, f x * g x := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [f, g]
      calc
        _ = (Real.sqrt (radialClipDecay i j)) ^ 2 * A i * B j := by
          rw [Real.sq_sqrt (radialClipDecay_nonneg i j)]
        _ = _ := by ring
    _ ≤ Real.sqrt (∑ x ∈ s ×ˢ t, f x ^ 2) * Real.sqrt (∑ x ∈ s ×ˢ t, g x ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt (radialClipRowBound * ∑ i ∈ s, A i ^ 2) *
          Real.sqrt (radialClipRowBound * ∑ j ∈ t, B j ^ 2) :=
      mul_le_mul (Real.sqrt_le_sqrt hrow) (Real.sqrt_le_sqrt hcol)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = (Real.sqrt radialClipRowBound) ^ 2 * Real.sqrt (∑ i ∈ s, A i ^ 2) *
          Real.sqrt (∑ j ∈ t, B j ^ 2) := by
      rw [Real.sqrt_mul radialClipRowBound_nonneg, Real.sqrt_mul radialClipRowBound_nonneg]
      ring
    _ = _ := by rw [Real.sq_sqrt radialClipRowBound_nonneg]

/-- The finite bilinear bound is uniform in the lower and upper clipping levels. -/
theorem radialClip_sum_le (r : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (K L : ℕ) (s t : Finset ℕ) (a b : ℕ → ℝ), (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) →
    let w := fun i => ((1 + max K (min L i) : ℕ) : ℝ)^r
    (∑ i ∈ s, ∑ j ∈ t, |w j-w i| * ((1+max K i:ℕ):ℝ) * Real.exp (-|(i:ℝ)-j|)
        * a i * b j) ≤
      C * Real.sqrt (∑ i ∈ s, (w i*a i)^2) * Real.sqrt (∑ j ∈ t, (b j)^2) := by
  have hM : 0 ≤ radialClipMajorant r := by unfold radialClipMajorant; positivity
  refine ⟨radialClipMajorant r * radialClipRowBound, mul_nonneg hM radialClipRowBound_nonneg, ?_⟩
  intro K L s t a b ha hb w
  let A := fun i => w i * a i
  calc
    _ ≤ radialClipMajorant r * (∑ i ∈ s, ∑ j ∈ t, radialClipDecay i j * A i * b j) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (radialClip_pointwise r K L i j) (ha i)) (hb j)
      simpa only [A, w, radialClipBase, mul_assoc] using h
    _ ≤ radialClipMajorant r *
        (radialClipRowBound * Real.sqrt (∑ i ∈ s, A i ^ 2) * Real.sqrt (∑ j ∈ t, b j ^ 2)) :=
      mul_le_mul_of_nonneg_left (radialClipDecay_schur s t A b) hM
    _ = _ := by dsimp only [A]; ring

end QG.Scalar.Scattering
