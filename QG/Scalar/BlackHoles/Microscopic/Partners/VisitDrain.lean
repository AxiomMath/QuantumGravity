import QG.Scalar.BlackHoles.Microscopic.Partners.VisitHilbert

/-! Escape on a finite range of body levels. In the interaction picture
the zero-output block can be iterated while all forcing enters from
strictly higher body levels. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.Null
open scoped Topology

namespace QG.Scalar.Microscopic

variable {H : Hilbert}

private theorem tendsto_of_decaying_block (A : Op H)
    (hA : Tendsto (fun k : ℕ => ‖A ^ k‖) atTop (𝓝 0))
    (v e : ℕ → H.E) (he : Tendsto e atTop (𝓝 0))
    (M : ℝ) (hv : ∀ n, ‖v n‖ ≤ M)
    (hstep : ∀ n, v (n + 1) = A (v n) + e n) :
    Tendsto v atTop (𝓝 0) := by
  have herror (k : ℕ) :
      Tendsto (fun n : ℕ => v (n + k) - (A ^ k) (v n)) atTop (𝓝 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h (n : ℕ) : v (n + (k + 1)) - (A ^ (k + 1)) (v n) =
          A (v (n + k) - (A ^ k) (v n)) + e (n + k) := by
        rw [← Nat.add_assoc, hstep, pow_succ', mul_apply_eq_comp, map_sub]
        abel
      have hshift : Tendsto (fun n : ℕ => n + k) atTop atTop := by
        exact tendsto_atTop_mono (fun n => Nat.le_add_right n k) tendsto_id
      have hA₀ : Tendsto A (𝓝 0) (𝓝 0) := by
        simpa only [map_zero] using A.continuous.continuousAt (x := (0 : H.E)).tendsto
      simp_rw [h]
      simpa only [zero_add, Function.comp_apply] using (hA₀.comp ih).add (he.comp hshift)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := ((hA.mul_const M).eventually (gt_mem_nhds (show 0 * M < ε / 2 by linarith))).exists
  obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.mp (herror k)) (ε / 2) (by linarith)
  refine ⟨n₀ + k, fun n hn => ?_⟩
  let m := n - k
  have hm : n₀ ≤ m := by dsimp [m]; omega
  have hnm : m + k = n := by dsimp [m]; omega
  have hres := hn₀ m hm
  rw [dist_zero_right, hnm] at hres
  have hop : ‖(A ^ k) (v m)‖ < ε / 2 :=
    ((A ^ k).le_opNorm (v m)).trans_lt
      ((mul_le_mul_of_nonneg_left (hv _) (norm_nonneg _)).trans_lt hk)
  rw [dist_zero_right]
  calc
    _ ≤ ‖v n - (A ^ k) (v m)‖ + ‖(A ^ k) (v m)‖ := by simpa only [add_comm] using norm_le_insert' (v n) ((A ^ k) (v m))
    _ < ε := by linarith

/-- With no inflow from higher than `M`, each positive level tends to
zero from any uniformly bounded trajectory. Each repeated zero-output
block has its own decay rate and uses the same operator at every visit. -/
theorem visitDrain_positive (M : ℕ) (A : ℕ → Op H)
    (hA : ∀ j, 0 < j → j ≤ M → Tendsto (fun k : ℕ => ‖A j ^ k‖) atTop (𝓝 0))
    (v e : ℕ → ℕ → H.E) (C : ℝ)
    (hv : ∀ n j, ‖v n j‖ ≤ C)
    (hstep : ∀ n j, 0 < j → j ≤ M → v (n + 1) j = A j (v n j) + e n j)
    (hfeed : ∀ n j, 0 < j → j ≤ M →
      ‖e n j‖ ≤ ∑ l ∈ Finset.Ioc j M, ‖v n l‖) :
    ∀ j, 0 < j → j ≤ M → Tendsto (fun n => v n j) atTop (𝓝 0) := by
  suffices h : ∀ d j, M - j = d → 0 < j → j ≤ M → Tendsto (fun n => v n j) atTop (𝓝 0) by
    exact fun j hj hjM => h _ _ rfl hj hjM
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro j hd hj hjM
    have hhigh (l : ℕ) (hl : l ∈ Finset.Ioc j M) :
        Tendsto (fun n => ‖v n l‖) atTop (𝓝 0) := by
      obtain ⟨hl₁, hl₂⟩ := Finset.mem_Ioc.mp hl
      have hlt : M - l < d := by omega
      simpa only [norm_zero] using (ih (M - l) hlt l rfl (hj.trans hl₁) hl₂).norm
    have hsum : Tendsto (fun n => ∑ l ∈ Finset.Ioc j M, ‖v n l‖) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.Ioc j M) hhigh
    have he : Tendsto (fun n => e n j) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) (fun n => hfeed n j hj hjM) hsum)
    exact tendsto_of_decaying_block (A j) (hA j hj hjM) (fun n => v n j) (fun n => e n j)
      he C (fun n => hv n j) (fun n => hstep n j hj hjM)

end QG.Scalar.Microscopic
