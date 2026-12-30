import QG.Scalar.Measurements.Survey.Estimation.PilotCyclic
import Mathlib.Algebra.Group.ForwardDiff

/-! Compact support permits unwrapped real stencils for the cyclic register. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel
open private cis_add_real from QG.Scalar.Measurements.Survey.Estimation.PilotCyclic

set_option autoImplicit false

variable {P : ℕ} {K : Hilbert}

private def stencilIndex (p : Fin P) (k : ℕ) : Fin P :=
  ⟨(p.val + k) % P, Nat.mod_lt _ (Nat.zero_lt_of_lt p.isLt)⟩

private theorem stencilIndex_zero (p : Fin P) : stencilIndex p 0 = p :=
  Fin.ext (by simp [stencilIndex, Nat.mod_eq_of_lt p.isLt])

private theorem stencilIndex_succ (p : Fin P) (k : ℕ) :
    stencilIndex (finRotate P p) k = stencilIndex p (k + 1) := by
  apply Fin.ext
  change ((finRotate P p).val + k) % P = (p.val + (k + 1)) % P
  rw [pilot_finRotate_val, Nat.mod_add_mod]
  congr 1
  omega

private theorem pilot_cyclic_stencil {q : Fin P → K.E} {F : ℝ → K.E} {Φ h : ℝ}
    (j : ℕ) (p : Fin P) (φ t : ℝ)
    (hs : ∀ k ≤ j, q (stencilIndex p k) = cis (φ - (k : ℝ) * Φ) • F (t + k * h)) :
    ((pilotCyclicDiff (cis (-Φ)))^[j] q) p =
      cis (φ - (j : ℝ) * Φ) • ((fwdDiff h)^[j] F) t := by
  induction j generalizing p φ t with
  | zero =>
    simpa only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul, sub_zero,
      add_zero, stencilIndex_zero] using hs 0 le_rfl
  | succ j ih =>
    have hs' (k : ℕ) (hk : k ≤ j) :
        q (stencilIndex (finRotate P p) k) =
          cis ((φ - Φ) - (k : ℝ) * Φ) • F ((t + h) + k * h) := by
      rw [stencilIndex_succ, hs (k + 1) (Nat.succ_le_succ hk), Nat.cast_succ]
      congr 2 <;> ring
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pilotCyclicDiff,
      ih _ _ _ hs', ih p φ t (fun k hk => hs k (Nat.le_succ_of_le hk)), fwdDiff,
      smul_smul, ← cis_add_real, smul_sub, Nat.cast_succ]
    rw [show φ - Φ - (j : ℝ) * Φ = φ - ((j : ℝ) + 1) * Φ by ring,
      show -Φ + (φ - (j : ℝ) * Φ) = φ - ((j : ℝ) + 1) * Φ by ring]

/-- On an inner-support sampled column, phase removal transforms the
cyclic stencil into the ordinary forward difference in p/P. -/
theorem pilot_cyclic_diff_inner_support (F : ℝ → K.E) (Φ ε : ℝ) (j : ℕ) (p : Fin P)
    (hε : (j : ℝ) / P ≤ ε) (hleft : ∀ t ≤ ε, F t = 0) (hright : ∀ t ≥ 1, F t = 0) :
    ((pilotCyclicDiff (cis (-Φ)))^[j]
      (fun q : Fin P => cis (-(q.val : ℝ) * Φ) • F ((q.val : ℝ) / P))) p =
      cis (-(p.val : ℝ) * Φ - (j : ℝ) * Φ) •
        ((fwdDiff ((P : ℝ)⁻¹))^[j] F) ((p.val : ℝ) / P) := by
  apply pilot_cyclic_stencil
  intro k hk
  have hP : (0 : ℝ) < P := by exact_mod_cast (Nat.zero_lt_of_lt p.isLt)
  have hpoint : (p.val : ℝ) / P + (k : ℝ) * (P : ℝ)⁻¹ =
      ((p.val + k : ℕ) : ℝ) / P := by
    push_cast
    rw [add_div, div_eq_mul_inv (k : ℝ)]
  rw [hpoint]
  by_cases hn : p.val + k < P
  · have hi : (stencilIndex p k).val = p.val + k := Nat.mod_eq_of_lt hn
    rw [hi]
    push_cast
    congr 2
    ring
  · have hj : (stencilIndex p k).val ≤ k := by
      change (p.val + k) % P ≤ k
      rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt hn)]
      exact (Nat.mod_le _ _).trans (by omega)
    have hj' : ((stencilIndex p k).val : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
    have hk' : (k : ℝ) ≤ j := by exact_mod_cast hk
    have hL : ((stencilIndex p k).val : ℝ) / P ≤ ε :=
      (div_le_div_of_nonneg_right (hj'.trans hk') hP.le).trans hε
    have hR : (1 : ℝ) ≤ ((p.val + k : ℕ) : ℝ) / P := by
      rw [le_div_iff₀ hP, one_mul]
      exact_mod_cast Nat.le_of_not_gt hn
    rw [hleft _ hL, hright _ hR, smul_zero, smul_zero]

end QG.Scalar.Measurements.Stations
