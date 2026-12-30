import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Uniform operator-norm bounds for finitely many strong derivatives at a point. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Laboratory

set_option autoImplicit false

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smoothness and a common bound for the strong derivatives up to order `k`,
including the value at order zero. -/
structure NewtonJets (k : ℕ) (x : E) (f : E → F) (C : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bound : ∀ i : ℕ, i ≤ k → ‖iteratedFDeriv ℝ i f x‖ ≤ C

namespace NewtonJets

variable {k : ℕ} {x : E} {f g : E → F} {C D : ℝ}

theorem value (h : NewtonJets k x f C) : ‖f x‖ ≤ C := by
  simpa only [norm_iteratedFDeriv_zero] using h.bound 0 (Nat.zero_le k)

theorem nonneg (h : NewtonJets k x f C) : 0 ≤ C :=
  (norm_nonneg _).trans h.value

theorem mono (h : NewtonJets k x f C) (hCD : C ≤ D) : NewtonJets k x f D :=
  ⟨h.smooth, fun i hi => (h.bound i hi).trans hCD⟩

private theorem smoothAt (h : NewtonJets k x f C) (i : ℕ) : ContDiffAt ℝ i f x :=
  (contDiff_infty.mp h.smooth i).contDiffAt

theorem add (h : NewtonJets k x f C) (hg : NewtonJets k x g D) :
    NewtonJets k x (fun z => f z + g z) (C+D) := by
  refine ⟨h.smooth.add hg.smooth, fun i hi => ?_⟩
  rw [fun_iteratedFDeriv_add_apply (h.smoothAt i) (hg.smoothAt i)]
  exact (norm_add_le _ _).trans (add_le_add (h.bound i hi) (hg.bound i hi))

theorem sub (h : NewtonJets k x f C) (hg : NewtonJets k x g D) :
    NewtonJets k x (fun z => f z - g z) (C+D) := by
  refine ⟨h.smooth.sub hg.smooth, fun i hi => ?_⟩
  rw [fun_iteratedFDeriv_sub_apply (h.smoothAt i) (hg.smoothAt i)]
  exact (norm_sub_le _ _).trans (add_le_add (h.bound i hi) (hg.bound i hi))

theorem const_smul (h : NewtonJets k x f C) (a : ℝ) :
    NewtonJets k x (fun z => a • f z) (|a| * C) := by
  refine ⟨h.smooth.const_smul a, fun i hi => ?_⟩
  rw [iteratedFDeriv_const_smul_apply' (h.smoothAt i), norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h.bound i hi) (abs_nonneg a)

/-- The sum of Leibniz coefficients at order `i` is `2^i`. -/
theorem smul {u : E → ℝ} (h : NewtonJets k x u C) (hg : NewtonJets k x g D) :
    NewtonJets k x (fun z => u z • g z) ((2:ℝ)^k*C*D) := by
  refine ⟨h.smooth.smul hg.smooth, fun i hi => ?_⟩
  apply (norm_iteratedFDeriv_smul_le h.smooth hg.smooth x (by simp : (i : ℕ∞ω) ≤ ∞)).trans
  have hChoose : ∑ j ∈ Finset.range (i+1), (i.choose j : ℝ) = (2:ℝ)^i := by
    exact_mod_cast Nat.sum_range_choose i
  calc
    _ ≤ ∑ j ∈ Finset.range (i+1), (i.choose j : ℝ) * (C*D) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjk : j ≤ k := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hi
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (h.bound j hjk) (hg.bound (i-j) ((Nat.sub_le i j).trans hi))
          (norm_nonneg _) h.nonneg) (Nat.cast_nonneg _)
    _ = (2:ℝ)^i*C*D := by rw [← Finset.sum_mul, hChoose, ← mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) h.nonneg) hg.nonneg

theorem mul {u v : E → ℝ} (h : NewtonJets k x u C) (hv : NewtonJets k x v D) :
    NewtonJets k x (fun z => u z * v z) ((2:ℝ)^k*C*D) :=
  h.smul hv

end NewtonJets

end QG.Scalar.Laboratory
