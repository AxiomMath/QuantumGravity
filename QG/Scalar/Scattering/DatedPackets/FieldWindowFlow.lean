import QG.Scalar.Scattering.Collision.Generators.BoundedExponentialInteraction
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-! Group law and residual comparison for strong limits of window evolutions. -/

noncomputable section

open Filter Set NormedSpace
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel BoundedInteraction.Group

variable {H : Hilbert}

local instance fieldWindowRat : NormedAlgebra ℚ (Op H) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Op H)

private theorem fieldWindowFlow_limit (B : ℕ → Op H) (hB : ∀ n, IsSelfAdjoint (B n))
    (W : ℝ → Unitary H H)
    (hW : ∀ (t : ℝ) (u : H.E), Tendsto (fun n => exp (((t : ℂ) * Complex.I) • B n) u)
      atTop (𝓝 (W t u))) (t : ℝ) (u : H.E) :
    Tendsto (fun n => (exponentialGroup (B n) (hB n)).U t u) atTop (𝓝 (W t u)) := by
  refine (hW t u).congr fun n => ?_
  rw [exponentialGroup_apply, ← Complex.real_smul, smul_assoc]

/-- The exact composition law survives the strong limit because the window
evolutions are isometries. -/
theorem fieldWindowFlow_add (B : ℕ → Op H) (hB : ∀ n, IsSelfAdjoint (B n))
    (W : ℝ → Unitary H H)
    (hW : ∀ (t : ℝ) (u : H.E), Tendsto (fun n => exp (((t : ℂ) * Complex.I) • B n) u)
      atTop (𝓝 (W t u))) (s t : ℝ) (u : H.E) :
    W s (W t u) = W (s+t) u := by
  let G (n : ℕ) := exponentialGroup (B n) (hB n)
  have hLim (r : ℝ) (v : H.E) :
      Tendsto (fun n => (G n).U r v) atTop (𝓝 (W r v)) :=
    fieldWindowFlow_limit B hB W hW r v
  refine tendsto_nhds_unique ?_ (hLim (s+t) u)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp (hLim t u) (ε/2) (half_pos hε),
    Metric.tendsto_nhds.mp (hLim s (W t u)) (ε/2) (half_pos hε)] with n ht hs
  rw [← (G n).add]
  calc
    _ ≤ dist ((G n).U s ((G n).U t u)) ((G n).U s (W t u)) +
        dist ((G n).U s (W t u)) (W s (W t u)) := dist_triangle _ _ _
    _ < ε := by
      rw [((G n).U s).isometry.dist_eq]
      linarith

private theorem fieldWindowFlow_finite_bound (A : Op H) (hA : IsSelfAdjoint A)
    (w w' : ℝ → H.E) (hw : ∀ s, HasDerivAt w (w' s) s) (t D : ℝ)
    (hD : ∀ s, |s| ≤ |t| → ‖w' s - Complex.I • A (w s)‖ ≤ D) :
    ‖w t - (exponentialGroup A hA).U t (w 0)‖ ≤ D * |t| := by
  let K : Op H := Complex.I • A
  let E (s : ℝ) : Op H := exp ((t-s) • K)
  have hDeriv (s : ℝ) :
      HasDerivAt (fun s => E s (w s)) (E s (w' s - K (w s))) s := by
    have hTime : HasDerivAt (fun r : ℝ => t-r) (-1) s := by
      simpa only [id_eq] using (hasDerivAt_id s).const_sub t
    have hExp : HasDerivAt E (-(K * E s)) s := by
      simpa only [Function.comp_def, E, neg_smul, one_smul] using
        (hasDerivAt_exp_smul_const' (𝕂 := ℝ) K (t-s)).scomp s hTime
    let R := ContinuousLinearMap.restrictScalarsL ℂ H.E H.E ℝ ℝ
    have hApply := (R.hasFDerivAt.comp_hasDerivAt s hExp).clm_apply (hw s)
    have hComm : K * E s = E s * K :=
      (((Commute.refl K).smul_right (t-s)).exp_right).eq
    rw [hComm] at hApply
    change HasDerivAt (fun y => E y (w y)) (-(E s (K (w s))) + E s (w' s)) s at hApply
    rw [map_sub, sub_eq_neg_add]
    exact hApply
  have hBound (s : ℝ) (hs : s ∈ uIcc 0 t) : ‖E s (w' s - K (w s))‖ ≤ D := by
    rw [show E s (w' s - K (w s)) =
      (exponentialGroup A hA).U (t-s) (w' s - K (w s)) from rfl,
      LinearIsometryEquiv.norm_map]
    apply hD
    rcases le_total 0 t with h | h
    · rw [uIcc_of_le h] at hs
      simpa only [abs_of_nonneg hs.1, abs_of_nonneg h] using hs.2
    · rw [uIcc_comm, uIcc_of_le h] at hs
      simpa only [abs_of_nonpos hs.2, abs_of_nonpos h, neg_le_neg_iff] using hs.1
  have h := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hDeriv s).hasDerivWithinAt) hBound left_mem_uIcc right_mem_uIcc
  rw [exponentialGroup_apply]
  simpa only [E, K, sub_self, sub_zero, zero_smul, exp_zero, one_apply_eq_self,
    Real.norm_eq_abs] using h

/-- An eventual uniform residual bound on the signed interval from zero to
the target time controls the distance to the limiting evolution. -/
theorem fieldWindowFlow_bound (B : ℕ → Op H) (hB : ∀ n, IsSelfAdjoint (B n))
    (W : ℝ → Unitary H H)
    (hW : ∀ (t : ℝ) (u : H.E), Tendsto (fun n => exp (((t : ℂ) * Complex.I) • B n) u)
      atTop (𝓝 (W t u))) (w w' : ℝ → H.E)
    (hw : ∀ s, HasDerivAt w (w' s) s) (t D : ℝ)
    (hD : ∀ᶠ n in atTop, ∀ s, |s| ≤ |t| → ‖w' s - Complex.I • B n (w s)‖ ≤ D) :
    ‖w t - W t (w 0)‖ ≤ D * |t| := by
  refine le_of_tendsto ((tendsto_const_nhds.sub
    (fieldWindowFlow_limit B hB W hW t (w 0))).norm) ?_
  exact hD.mono fun n hn => fieldWindowFlow_finite_bound (B n) (hB n) w w' hw t D hn

end QG.Scalar.Scattering
