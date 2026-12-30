import QG.Scalar.Geometry.Flow.CutCompact
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalStability

/-! Strong convergence from amplitude tracking and a single higher bound. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel
open QG.Scalar.Geometry (coordinates_norm_le_xNorm lower_X xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet
  (coordinates_sub x_sub xNorm_split_bound xNorm_sub_le_add)
open Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Laboratory (newtonPoint newton_point_eq)

set_option autoImplicit false

/-- An eventual bound at one higher order suffices to pass from amplitude
convergence to convergence at each strictly lower weighted order. -/
theorem orbit_higher_xNorm {ι : Type*} {l : Filter ι} {y : ι → Amp} {x : Amp}
    {k m : ℕ} (hk : k < m) (hx : X m x) {B : ℝ}
    (hy : ∀ᶠ n in l, X m (y n) ∧ xNorm m (y n) ≤ B)
    (h : Tendsto (fun n => normAmp (y n - x)) l (𝓝 0)) :
    Tendsto (fun n => xNorm k (y n - x)) l (𝓝 0) := by
  let K := max 0 (B + xNorm m x)
  have hK : 0 ≤ K := le_max_left _ _
  apply tendsto_order.2
  refine ⟨fun a ha => .of_forall fun n => ha.trans_le (xNorm_nonneg _ _), ?_⟩
  intro ε hε
  let A := 1 + K / (ε / 2)
  have hA : 0 < A :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hK (half_pos hε).le)
  have hTail : A⁻¹ * K ≤ ε / 2 := by
    rw [← div_eq_inv_mul, div_le_iff₀ hA]
    dsimp only [A]
    rw [mul_add, mul_one, mul_div_cancel₀ _ (half_pos hε).ne']
    exact le_add_of_nonneg_left (half_pos hε).le
  have hHead := h.const_mul (A ^ k)
  rw [mul_zero] at hHead
  filter_upwards [hy, hHead.eventually_lt_const (half_pos hε)] with n hn hNear
  have hNext := lower_X (Nat.succ_le_of_lt hk) (x_sub hn.1 hx)
  have hBound : xNorm (k + 1) (y n - x) ≤ K :=
    hNext.2.trans ((xNorm_sub_le_add hn.1 hx).trans
      ((add_le_add hn.2 le_rfl).trans (le_max_right _ _)))
  calc
    xNorm k (y n - x) ≤ A ^ k * normAmp (y n - x) + A⁻¹ * xNorm (k + 1) (y n - x) :=
      xNorm_split_bound hA hNext.1
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hNear
      ((mul_le_mul_of_nonneg_left hBound (inv_nonneg.mpr hA.le)).trans hTail)
    _ = ε := add_halves ε

/-- Physical amplitude tracking with a uniform order-six bound gives
convergence in the order-two chart. -/
theorem orbit_higher_strong {y : ℕ → Amp} {x : Amp} (hx : SmoothEnergy x) {B : ℝ}
    (hy : ∀ᶠ n in atTop, SmoothEnergy (y n) ∧ xNorm 6 (y n) ≤ B)
    (h : Tendsto (fun n => normAmp (y n - x)) atTop (𝓝 0)) :
    Tendsto (newtonPoint ∘ y) atTop (𝓝 (newtonPoint x)) := by
  have hTwo := orbit_higher_xNorm (by decide : 2 < 6) (hx 6)
    (hy.mono fun _ hn => ⟨hn.1 6, hn.2⟩) h
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hTwo
  filter_upwards [hy] with n hn
  rw [Function.comp_apply, dist_eq_norm, newton_point_eq (hn.1 2), newton_point_eq (hx 2)]
  change ‖coordinates 2 (y n) - coordinates 2 x‖ ≤ xNorm 2 (y n - x)
  rw [← coordinates_sub (hn.1 2) (hx 2)]
  exact coordinates_norm_le_xNorm (x_sub (hn.1 2) (hx 2))

end QG.Scalar.Dynamics.Einstein
