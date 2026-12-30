import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitReferenceRate

/-! Smallness of the sheared reference in the physical order-six energy norm. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel QG.Scalar.Laboratory

set_option autoImplicit false

theorem orbit_reference_six (c : Constants) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {y : Amp}, SmoothEnergy y → xNorm 6 y ≤ δ →
      xNorm 6 (newtonStrongCentre c y) ≤ ε := by
  obtain ⟨M,hM,δ,hδ,bound⟩ := orbit_reference_rate c
  have hp := zero_lt_one.trans_le hM
  refine ⟨min δ (ε/M),lt_min hδ (div_pos hε hp),?_⟩
  intro y hy he
  exact (bound hy (he.trans (min_le_left _ _))).trans
    ((le_div_iff₀' hp).mp (he.trans (min_le_right _ _)))

end QG.Scalar.Dynamics.Einstein
