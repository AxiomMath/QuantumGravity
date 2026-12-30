import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Density of sequence columns with coordinatewise control of the coefficients. -/

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace QG.Oscillator

private abbrev ColumnSpace := lp (fun _ : ℕ ⊕ ℕ => ℝ) 2

private def onLeft (f : ℕ → ℝ) (hf : Summable f) : ColumnSpace := by
  refine ⟨Sum.elim f (fun _ => 0), Memℓp.of_exponent_ge (q := 1) ?_ (by norm_num)⟩
  refine (memℓp_gen_iff (p := 1) (by simp)).mpr ?_
  let F : ℕ ⊕ ℕ → ℝ := fun i => ‖Sum.elim f (fun _ : ℕ => 0) i‖
  have hleft : Summable (F ∘ Sum.inl) := by
    change Summable (fun n => ‖f n‖)
    simpa only [Real.norm_eq_abs] using hf.abs
  have hright : HasSum (F ∘ Sum.inr) 0 := by
    change HasSum (fun _ : ℕ => ‖(0 : ℝ)‖) 0
    simpa only [norm_zero] using
      (hasSum_zero (β := ℕ) (α := ℝ))
  simpa only [ENNReal.toReal_one, Real.rpow_one, F] using (hleft.hasSum.sum hright).summable

@[simp] private theorem onLeft_inl (f : ℕ → ℝ) (hf : Summable f) (n : ℕ) :
    onLeft f hf (Sum.inl n) = f n := rfl

@[simp] private theorem onLeft_inr (f : ℕ → ℝ) (hf : Summable f) (n : ℕ) :
    onLeft f hf (Sum.inr n) = 0 := rfl

private theorem inner_onLeft (f : ℕ → ℝ) (hf : Summable f) (v : ColumnSpace) :
    ⟪onLeft f hf, v⟫ = ∑' n, v (Sum.inl n) * f n := by
  let F : ℕ ⊕ ℕ → ℝ := fun i => ⟪onLeft f hf i, v i⟫
  have hsum : Summable F := lp.summable_inner (onLeft f hf) v
  have hleft := hsum.comp_injective Sum.inl_injective
  have hright := hsum.comp_injective Sum.inr_injective
  rw [lp.inner_eq_tsum]
  change ∑' i, F i = _
  rw [hleft.tsum_sum hright]
  simp only [F, onLeft_inl, Real.inner_apply, onLeft_inr, zero_mul, tsum_zero, add_zero]
  exact tsum_congr fun n => mul_comm _ _

private def column (A : ℕ → ℕ → ℝ) (s : ℕ → ℝ)
    (ha : ∀ k, Summable (A k)) (k : ℕ) : ColumnSpace :=
  onLeft (A k) (ha k) + lp.single 2 (Sum.inr k) (s k)

@[simp] private theorem column_inl (A : ℕ → ℕ → ℝ) (s : ℕ → ℝ)
    (ha : ∀ k, Summable (A k)) (k n : ℕ) :
    column A s ha k (Sum.inl n) = A k n := by
  change onLeft (A k) (ha k) (Sum.inl n) +
    (lp.single (E := fun _ : ℕ ⊕ ℕ => ℝ) 2 (Sum.inr k) (s k)) (Sum.inl n) = _
  simp

@[simp] private theorem column_inr (A : ℕ → ℕ → ℝ) (s : ℕ → ℝ)
    (ha : ∀ k, Summable (A k)) (k n : ℕ) :
    column A s ha k (Sum.inr n) = if n = k then s k else 0 := by
  change onLeft (A k) (ha k) (Sum.inr n) +
    (lp.single (E := fun _ : ℕ ⊕ ℕ => ℝ) 2 (Sum.inr k) (s k)) (Sum.inr n) = _
  simp [Pi.single_apply]

private theorem combination_apply (v : ℕ → ColumnSpace)
    (c : ℕ →₀ ℝ) (i : ℕ ⊕ ℕ) :
    Finsupp.linearCombination ℝ v c i = ∑ k ∈ c.support, c k * v k i := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum, lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]

/-- A family of summable columns with no nonzero bounded annihilator at the prescribed coefficient
scales approximates each summable target, with uniform control in both coordinate blocks. -/
theorem dense_sequence_columns (A : ℕ → ℕ → ℝ) (s : ℕ → ℝ) (hs : ∀ k, 0 < s k)
    (ha : ∀ k, Summable (A k))
    (hu : ∀ (u : ℕ → ℝ), (∃ C : ℝ, ∀ n, |u n| ≤ C) →
      (∃ D : ℝ, ∀ k, |∑' n, u n * A k n| ≤ D * s k) → ∀ n, u n = 0)
    (g : ℕ → ℝ) (hg : Summable g) {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℕ →₀ ℝ, (∀ k, |c k| * s k ≤ ε) ∧
      ∀ n, |(∑ k ∈ c.support, c k * A k n) - g n| ≤ ε := by
  let V := Finsupp.linearCombination ℝ (column A s ha)
  have hnorm (v : ColumnSpace) (i : ℕ ⊕ ℕ) : |v i| ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num) v i
  have horth : V.rangeᗮ = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro v hv
    have heq (k : ℕ) : (∑' n, v (Sum.inl n) * A k n) + s k * v (Sum.inr k) = 0 := by
      have hcol : column A s ha k ∈ V.range :=
        ⟨Finsupp.single k 1, by simp [V]⟩
      have h := (V.range.mem_orthogonal v).mp hv _ hcol
      rwa [column, inner_add_left, inner_onLeft, lp.inner_single_left, Real.inner_apply] at h
    have hneg (k : ℕ) : (∑' n, v (Sum.inl n) * A k n) = -(s k * v (Sum.inr k)) :=
      eq_neg_of_add_eq_zero_left (heq k)
    have hleft (n : ℕ) : v (Sum.inl n) = 0 := by
      refine hu (fun n => v (Sum.inl n)) ⟨‖v‖, fun n => hnorm v (Sum.inl n)⟩ ⟨‖v‖, ?_⟩ n
      intro k
      change |∑' n, v (Sum.inl n) * A k n| ≤ _
      rw [hneg, abs_neg, abs_mul, abs_of_pos (hs k), mul_comm]
      exact mul_le_mul_of_nonneg_right (hnorm v (Sum.inr k)) (hs k).le
    have hright (k : ℕ) : v (Sum.inr k) = 0 := by
      have h := heq k
      simp only [hleft, zero_mul, tsum_zero, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_left (hs k).ne'
    rw [Submodule.mem_bot]
    apply lp.ext
    funext i
    cases i with
    | inl n => exact hleft n
    | inr k => exact hright k
  have hdense : DenseRange V := by
    intro x
    have htop := Submodule.topologicalClosure_eq_top_iff.mpr horth
    change x ∈ closure (V.range : Set ColumnSpace)
    rw [← Submodule.topologicalClosure_coe, htop]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Metric.denseRange_iff.mp hdense (onLeft g hg) ε he
  have hclose : ‖V c - onLeft g hg‖ < ε := by rwa [dist_comm, dist_eq_norm] at hc
  have hcLeft (n : ℕ) : V c (Sum.inl n) = ∑ k ∈ c.support, c k * A k n := by
    simpa only [column_inl] using combination_apply (column A s ha) c (Sum.inl n)
  have hcRight (n : ℕ) : V c (Sum.inr n) = c n * s n := by
    change Finsupp.linearCombination ℝ (column A s ha) c (Sum.inr n) = _
    rw [combination_apply]
    simp only [column_inr]
    rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · intro hn
      simp [Finsupp.notMem_support_iff.mp hn]
  refine ⟨c, ?_, ?_⟩
  · intro k
    have h := (hnorm (V c - onLeft g hg) (Sum.inr k)).trans hclose.le
    simpa only [lp.coeFn_sub, Pi.sub_apply, onLeft_inr, sub_zero, hcRight, abs_mul,
      abs_of_pos (hs k)] using h
  · intro n
    have h := (hnorm (V c - onLeft g hg) (Sum.inl n)).trans hclose.le
    simpa only [lp.coeFn_sub, Pi.sub_apply, onLeft_inl, hcLeft] using h

end QG.Oscillator
