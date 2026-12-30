import QG.Scalar.Scattering.LateTime.Angles.LateAngularModulus

/-! Size and incoming secants on a single conserving fibre. These
control the resampled pair even if a kernel has no transverse derivative. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

variable {r s : ℕ} {K : KernelRS r s} {δ e J U : ℝ}

def LateAngularBound (K : KernelRS r s) (δ e J : ℝ) : Prop :=
  ∀ (p : Shell r) (q : Shell s), total p = total q → LateLabRegion δ e q →
    (∀ a, δ ≤ ‖p a‖) → ∀ i j, ‖K p q i j‖ ≤ J ∧
      ∀ᶠ v in 𝓝 p, total v = total q → ‖K p q i j - K v q i j‖ ≤ J*‖p-v‖

theorem LateAngularBound.mono (h : LateAngularBound K δ e J) (hJ : J ≤ U) :
    LateAngularBound K δ e U := by
  intro p q ht hq hp i j
  obtain ⟨hv,hd⟩ := h p q ht hq hp i j
  refine ⟨hv.trans hJ,?_⟩
  filter_upwards [hd] with v h' he
  exact (h' he).trans (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))

end QG.Scalar.Scattering
