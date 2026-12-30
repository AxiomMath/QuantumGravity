import QG.Scalar.Fields.Newton.Cubic.ShortPathWaitPower
import QG.Scalar.Integration.Propagation.RegisteredJointMarginals

/-! Physical energy graph control for the short-path opening. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Paths Boson Recognition QG.Spectral
open private shortPath_load_chart shortPath_load_displacement_power shortPath_scaling_graph
  from QG.Scalar.Fields.Newton.Cubic.ShortPathWaitPower

variable {c : Constants} {x : Realized c}

/-- The literal path load chart sends the second joint graph into the
second physical energy graph with a polynomial cost uniform in the path. -/
theorem short_path_opening_power (w : Field x) (S : Sectors x.H) (A : Shear c)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) (hOrders : QG.Scalar.Integration.RegisteredCutOrders x)
    (l : Layout) (r : ℝ) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ (i : Path) v y,
      Graph ((S.jointEnergy c.hbar 1).power 2) v y →
      x.D.energy.graphBound 2
        (QG.Scalar.Laboratory.pathResetLoadChart S w l r ℓ i v) (ℓ^5 * ‖y‖) := by
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have hTwo : (0 : ℝ) ≤ 2 := by norm_num
  obtain ⟨C, _, hDisplace⟩ := shortPath_load_displacement_power (x := x) S l r 2
  obtain ⟨M, hM, hForward⟩ := hOrders.forward 2 hTwo
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (M * C)]
    with ℓ hℓ hAbsorb
  intro i v y hy
  have hℓ₀ := zero_lt_one.trans_le hℓ
  obtain ⟨d, hd, hdN⟩ := hDisplace hℓ (show |ℓ| ≤ ℓ by rw [abs_of_pos hℓ₀]) i hy
  obtain ⟨s, hs, hsN⟩ := shortPath_scaling_graph S c.quantum hℓ 2 hd
  obtain ⟨e, he, heN⟩ := (QG.Scalar.Integration.JointOrders.marginals c.quantum hTwo hs).2
  rw [← hF] at he
  obtain ⟨z, hz, hzN⟩ := hForward _ _ he
  rw [shortPath_load_chart w S A B hx l r i hℓ₀, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply]
  refine ⟨z, hz, ?_⟩
  calc
    ‖z‖ ≤ M * ‖e‖ := hzN
    _ ≤ M * (C * ℓ^4 * ‖y‖) :=
      mul_le_mul_of_nonneg_left (heN.trans (hsN.trans hdN)) hM
    _ = (M * C) * (ℓ^4 * ‖y‖) := by ring
    _ ≤ ℓ * (ℓ^4 * ‖y‖) := mul_le_mul_of_nonneg_right hAbsorb (by positivity)
    _ = ℓ^5 * ‖y‖ := by ring

end QG.Scalar.Fields
