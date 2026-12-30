import QG.Canonical.FirstOrder
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul

noncomputable section
open Filter QG.ScalarModel
open scoped Topology

namespace QG.Canonical.Energy

variable {c : Constants} {y : Amp} {r : Space3 → Tensor} {a v w : Aux}

private theorem mixed_line_derivatives {f : ℝ × ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (u d : ℝ × ℝ) :
    (∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (fun s : ℝ => f (t • u + s • d))
      (fderiv ℝ f (t • u) d) 0) ∧
    HasDerivAt (fun t : ℝ => deriv (fun s : ℝ => f (t • u + s • d)) 0)
      (fderiv ℝ (fderiv ℝ f) 0 u d) 0 := by
  have hu : HasDerivAt (fun t : ℝ => t • u) u 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const u
  have hlim : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 (0 : ℝ × ℝ)) := by
    simpa only [zero_smul] using hu.continuousAt.tendsto
  have hInner : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (fun s : ℝ => f (t • u + s • d))
      (fderiv ℝ f (t • u) d) 0 := by
    filter_upwards [hlim.eventually (hf.eventually (by simp))] with t ht
    have hs : HasDerivAt (fun s : ℝ => t • u + s • d) d 0 := by
      simpa only [one_smul] using
        ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add (t • u)
    exact (ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hs (by simp)
  have hF : DifferentiableAt ℝ (fderiv ℝ f) 0 :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hOuter : HasDerivAt (fun t : ℝ => fderiv ℝ f (t • u) d)
      (fderiv ℝ (fderiv ℝ f) 0 u d) 0 := by
    simpa only [Function.comp_apply, map_zero, add_zero] using
      (hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hu (by simp)).clm_apply (hasDerivAt_const 0 d)
  exact ⟨hInner, hOuter.congr_of_eventuallyEq (hInner.mono fun _ ht => ht.deriv)⟩

private theorem coordinate_pair (t s : ℝ) :
    t • ((1, 0) : ℝ × ℝ) + s • ((0, 1) : ℝ × ℝ) = (t, s) := by
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]

/-- The inner action derivative exists for nearby parameters and is itself
differentiable at zero. -/
theorem action_plane_differentiable (h : Stationary c y r a)
    (hv : variation v) (hw : variation w) :
    (∀ᶠ t : ℝ in 𝓝 0,
      DifferentiableAt ℝ (fun s : ℝ => action c y r (a + t • v + s • w)) 0) ∧
    DifferentiableAt ℝ
      (fun t : ℝ => deriv (fun s : ℝ => action c y r (a + t • v + s • w)) 0) 0 := by
  let f : ℝ × ℝ → ℝ := fun p => action c y r (a + p.1 • v + p.2 • w)
  have hf : ContDiffAt ℝ 2 f 0 := (h.planes v w hv hw).2
  obtain ⟨hInner, hOuter⟩ := mixed_line_derivatives hf (1, 0) (0, 1)
  simpa only [coordinate_pair, f] using
    And.intro (hInner.mono fun _ ht => ht.differentiableAt) hOuter.differentiableAt

/-- The two orders of differentiation on a compact variation plane give
the same mixed derivative of the action. -/
theorem action_mixed_deriv_comm (h : Stationary c y r a)
    (hv : variation v) (hw : variation w) :
    deriv (fun t : ℝ => deriv (fun s : ℝ => action c y r (a + t • v + s • w)) 0) 0 =
      deriv (fun t : ℝ => deriv (fun s : ℝ => action c y r (a + t • w + s • v)) 0) 0 := by
  let f : ℝ × ℝ → ℝ := fun p => action c y r (a + p.1 • v + p.2 • w)
  have hf : ContDiffAt ℝ 2 f 0 := (h.planes v w hv hw).2
  have hvw := (mixed_line_derivatives hf (1, 0) (0, 1)).2.deriv
  have hwv := (mixed_line_derivatives hf (0, 1) (1, 0)).2.deriv
  have hswap (t s : ℝ) :
      f (t • ((0, 1) : ℝ × ℝ) + s • ((1, 0) : ℝ × ℝ)) =
        action c y r (a + t • w + s • v) := by
    rw [add_comm (t • ((0, 1) : ℝ × ℝ)), coordinate_pair]
    exact congrArg (action c y r) (add_right_comm a (s • v) (t • w))
  simp only [coordinate_pair, f] at hvw
  simp only [hswap] at hwv
  exact hvw.trans (((hf.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)).trans hwv.symm)

end QG.Canonical.Energy
