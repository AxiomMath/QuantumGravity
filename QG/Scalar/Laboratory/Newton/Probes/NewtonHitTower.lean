import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! Uniqueness for a uniformly bounded sequence of paths with linear growth in the derivative bound. -/

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

set_option autoImplicit false

private theorem newton_hit_tower_small {E : ℕ → Type}
    [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
    {X Y : ∀ n, ℝ → E n} {C B : ℝ} (hC : 0 < C) (hB : 0 ≤ B)
    (h0 : ∀ n, X n 0 = 0) (h : ∀ n t, HasDerivAt (X n) (Y n t) t)
    (hBound : ∀ n t, ‖X n t‖ ≤ B)
    (hStep : ∀ n t, ‖Y n t‖ ≤ C * ((n : ℝ) + 1) * ‖X (n + 1) t‖)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (htSmall : t < 1 / (2 * C)) : X n t = 0 := by
  have hIter (k n : ℕ) (s : ℝ) (hs : 0 ≤ s) :
      ‖X n s‖ ≤ B * ((n + k).choose k : ℝ) * (C * s) ^ k := by
    induction k generalizing n s with
    | zero => simpa using hBound n s
    | succ k ih =>
      have hShift : n + 1 + k = n + (k + 1) := by omega
      have hSub : n + (k + 1) - k = n + 1 := by omega
      have hChooseNat : (n + (k + 1)).choose (k + 1) * (k + 1) =
          (n + 1) * (n + 1 + k).choose k := by
        simpa only [hShift, hSub, mul_comm] using Nat.choose_succ_right_eq (n + (k + 1)) k
      have hChoose : ((n + (k + 1)).choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
          ((n : ℝ) + 1) * ((n + 1 + k).choose k : ℝ) := by exact_mod_cast hChooseNat
      let A : ℝ := B * ((n + (k + 1)).choose (k + 1) : ℝ)
      have hDerivative (u : ℝ) :
          HasDerivAt (fun v => A * (C * v) ^ (k + 1))
            (A * (((k : ℝ) + 1) * (C * u) ^ k * C)) u := by
        simpa only [Nat.cast_succ, Nat.succ_sub_one] using
          (((hasDerivAt_const_mul (x := u) C).fun_pow (k + 1)).const_mul A)
      refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
        (fun u _ => (h n u).continuousAt.continuousWithinAt)
        (fun u _ => (h n u).hasDerivWithinAt) ?_ hDerivative ?_
        (right_mem_Icc.mpr hs)
      · simp [h0 n]
      · intro u hu
        calc
          ‖Y n u‖ ≤ C * ((n : ℝ) + 1) * ‖X (n + 1) u‖ := hStep n u
          _ ≤ C * ((n : ℝ) + 1) *
              (B * ((n + 1 + k).choose k : ℝ) * (C * u) ^ k) :=
            mul_le_mul_of_nonneg_left (ih (n + 1) u hu.1) (by positivity)
          _ = B * (((n : ℝ) + 1) * ((n + 1 + k).choose k : ℝ)) * (C * u) ^ k * C := by
            ring
          _ = A * (((k : ℝ) + 1) * (C * u) ^ k * C) := by
            rw [← hChoose]
            dsimp [A]
            ring
  have hGeometric (k : ℕ) : ‖X n t‖ ≤ (B * (2 : ℝ) ^ n) * (2 * C * t) ^ k := by
    have hChoose : ((n + k).choose k : ℝ) ≤ (2 : ℝ) ^ (n + k) := by
      exact_mod_cast Nat.choose_le_two_pow (n + k) k
    calc
      ‖X n t‖ ≤ B * ((n + k).choose k : ℝ) * (C * t) ^ k := hIter k n t ht
      _ ≤ B * (2 : ℝ) ^ (n + k) * (C * t) ^ k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hChoose hB) (by positivity)
      _ = (B * (2 : ℝ) ^ n) * (2 * C * t) ^ k := by
        rw [pow_add, show 2 * C * t = 2 * (C * t) by ring, mul_pow]
        ring
  have hRatio : 2 * C * t < 1 := by
    simpa only [mul_comm t] using (lt_div_iff₀ (by positivity : 0 < 2 * C)).mp htSmall
  have hLimit : Tendsto (fun k : ℕ => (B * (2 : ℝ) ^ n) * (2 * C * t) ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hRatio)
  exact norm_eq_zero.mp (le_antisymm (ge_of_tendsto' hLimit hGeometric) (norm_nonneg _))

/-- A bounded tower with a vanishing initial value and a linear derivative bound vanishes. -/
theorem newton_hit_tower {E : ℕ → Type}
    [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
    {X Y : ∀ n, ℝ → E n} {C B : ℝ} (hC : 0 < C) (hB : 0 ≤ B)
    (h0 : ∀ n, X n 0 = 0) (h : ∀ n t, HasDerivAt (X n) (Y n t) t)
    (hBound : ∀ n t, ‖X n t‖ ≤ B)
    (hStep : ∀ n t, ‖Y n t‖ ≤ C * ((n : ℝ) + 1) * ‖X (n + 1) t‖) :
    ∀ n t, X n t = 0 := by
  let S : Set ℝ := {a | ∀ n, X n a = 0}
  have hClosed : IsClosed S := by
    have hEq : S = ⋂ n, {a | X n a = 0} := by
      ext a
      simp [S]
    rw [hEq]
    exact isClosed_iInter fun n =>
      isClosed_eq (continuous_iff_continuousAt.mpr fun t => (h n t).continuousAt) continuous_const
  have hOpen : IsOpen S := by
    refine Metric.isOpen_iff.mpr fun a ha => ⟨1 / (2 * C), by positivity, ?_⟩
    have hShift (u : ℝ) (hu : ‖u‖ = 1) (s : ℝ) (hs : 0 ≤ s) (hsSmall : s < 1 / (2 * C))
        (n : ℕ) : X n (a + u * s) = 0 :=
      newton_hit_tower_small (X := fun m v => X m (a + u * v))
        (Y := fun m v => u • Y m (a + u * v)) hC hB
        (fun m => by simpa using ha m)
        (fun m v => by
          have hAffine : HasDerivAt (fun x : ℝ => a + u * x) u v :=
            (hasDerivAt_const_mul u).const_add a
          exact (h m (a + u * v)).scomp v hAffine)
        (fun m v => hBound m (a + u * v))
        (fun m v => by simpa only [norm_smul, hu, one_mul] using hStep m (a + u * v))
        n s hs hsSmall
    intro t ht n
    have hDist : |t - a| < 1 / (2 * C) := by
      simpa only [Metric.mem_ball, Real.dist_eq] using ht
    obtain hat | hta := le_total a t
    · rw [abs_of_nonneg (sub_nonneg.mpr hat)] at hDist
      simpa using hShift 1 (by norm_num) (t - a) (sub_nonneg.mpr hat) hDist n
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hta)] at hDist
      have hTime : a + (-1 : ℝ) * (a - t) = t := by ring
      simpa only [hTime] using hShift (-1) (by norm_num) (a - t) (sub_nonneg.mpr hta) hDist n
  have hAll : S = univ := IsClopen.eq_univ ⟨hClosed, hOpen⟩ ⟨0, h0⟩
  intro n t
  have ht : t ∈ S := hAll.symm ▸ mem_univ t
  exact ht n

end QG.Scalar.Laboratory
