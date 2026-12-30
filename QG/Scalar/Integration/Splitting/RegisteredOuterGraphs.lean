import QG.Scalar.Integration.Splitting.RegisteredOuterBands
import QG.Scalar.Integration.Splitting.RegisteredSplitPrincipal

/-! Energy graph bounds and late vacancy fixation for the regular outer map. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering Witness Canonical.RadialDelay
open Scattering.RadialRegistration (base)
open QG.Scalar.Binding.BindingVacancyBanks (assignedVacancy)
open RegisteredHead (OnStrips)

set_option autoImplicit false

namespace OuterBands

variable {c : Constants} {B K : ℝ} {U : Unitary completedHilbert completedHilbert}

theorem inverse (h : OuterBands c B K U) : OuterBands c B K U.symm := by
  refine ⟨h.positive, ?_, ?_, ?_, ?_⟩
  · intro v hv
    simpa only [LinearIsometryEquiv.symm_symm] using (h.low v hv).symm
  · intro d hd v hv
    simpa only [LinearIsometryEquiv.symm_symm] using (h.transfer d hd v hv).symm
  · intro v hv
    simpa only [LinearIsometryEquiv.symm_symm] using (h.four v hv).symm
  · intro v hv
    simpa only [LinearIsometryEquiv.symm_symm] using (h.high v hv).symm

theorem affine (h : OuterBands c B K U) :
    ∀ d ≥ (0 : ℝ), ∀ v, boundedEnergy (base c) d v →
      boundedEnergy (base c) (max 1 K * (1 + d)) (U v) := by
  intro d hd v hv
  have h₁ : 0 < 1 + d := add_pos_of_pos_of_nonneg zero_lt_one hd
  have hv' := boundedEnergy_mono (le_add_of_nonneg_left (zero_le_one : (0 : ℝ) ≤ 1)) hv
  exact boundedEnergy_mono (mul_le_mul_of_nonneg_right (le_max_right 1 K) h₁.le)
    (h.transfer (1 + d) h₁ v hv').1

theorem particle (h : OuterBands c B K U) (v : completedHilbert.E) :
    U (particleCut completedSectors 4 v) = particleCut completedSectors 4 v := by
  apply (h.four _ ?_).1
  apply (finiteCount_iff (x := base c) 4 _).mpr
  intro n hn
  change completedSectors.wave n (particleCut completedSectors 4 v) =ᵐ[volume] 0
  simpa only [ite_eq_right (not_le_of_gt hn)] using particleCut_wave completedSectors 4 n v

theorem strips (h : OuterBands c B K U) : OnStrips (base c) 10 U := by
  intro i hi m v hv
  exact (h.high v (HighLegs.of_vacancy hi (assignedVacancy (base c) i m 0) hv)).1

end OuterBands

/-- Once the inner rotation is chosen, the same floor works for all outer
maps with the band bounds, even when the outer map varies with the floor. -/
theorem Choice.outer_strips {c : Constants} {N q j₀ : ℕ} {ε : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} (Z : Choice c C q ε j₀ W) :
    ∀ᶠ j : ℕ in atTop, ∀ (Q : FactorMap (elementaryBoundary c)) {B K : ℝ},
      OuterBands c B K Q.map → OnStrips (base c) j (Z.regular Q).map := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp (fixes_vacancy Z.rotation)
  refine eventually_atTop.mpr ⟨max k 10, ?_⟩
  intro j hj Q B K hQ
  have hZ : OnStrips (base c) j Z.inner.map := by
    intro i hi m v hv
    exact hk i ((le_max_left k 10).trans (hj.trans hi)) (assignedVacancy (base c) i m 0) v hv
  have hOuter : OnStrips (base c) j Q.map :=
    fun i hi => hQ.strips i ((le_max_right k 10).trans (hj.trans hi))
  exact hZ.trans hOuter


end QG.Scalar.Integration.RegisteredSplitting
