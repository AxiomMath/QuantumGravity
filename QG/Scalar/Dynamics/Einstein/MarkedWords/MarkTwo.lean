import QG.Scalar.Fields.Operators.Marks
import QG.Scalar.Geometry.Dirichlet.Agreement
import QG.Scalar.Geometry.Normalization.Vacuum
import QG.Scalar.Geometry.Normalization.WeakSlope
import QG.Scalar.Dynamics.Einstein.Fluctuations.FittedCentre

/-! The uniform order-two bound at fitted history marks. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel
open QG.Scalar.Fields (mark_bound)
open QG.Scalar.Geometry (lower_X xNorm_add_le)
open QG.Scalar.Geometry.Dirichlet (x_sub)

set_option autoImplicit false

/-- The order-six closeness to the marked history gives a uniform
order-two bound on the fitted centres. -/
theorem fitted_mark_two {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {U : Set History} {L : ℕ → ℝ} {y : ℕ → Amp} {d k : ℕ → History}
    (hU : Canonical.GoodFamily e U) (hd : ∀ n, d n ∈ U) (hm : ∀ n, Mark (d n) (k n))
    (hy : FittedCentre c L y)
    (hClose : Tendsto (fun n => xNorm 6 (y n - Canonical.follow e (k n))) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, xNorm 2 (y n) ≤ 1 + e.bound * e.small := by
  filter_upwards [hClose.eventually_lt_const (show (0 : ℝ) < 1 from zero_lt_one)] with n hNear
  obtain ⟨hSmooth, hBound⟩ := mark_bound e hU (hd n) (hm n)
  have hySix := hy.smooth n 6
  calc
    xNorm 2 (y n) ≤ xNorm 6 (y n) := (lower_X (by decide : 2 ≤ 6) hySix).2
    _ = xNorm 6 ((y n - Canonical.follow e (k n)) + Canonical.follow e (k n)) := by
      rw [sub_add_cancel]
    _ ≤ xNorm 6 (y n - Canonical.follow e (k n)) + xNorm 6 (Canonical.follow e (k n)) :=
      xNorm_add_le (x_sub hySix (hSmooth 6)) (hSmooth 6)
    _ ≤ _ := add_le_add hNear.le hBound

end QG.Scalar.Dynamics.Einstein
