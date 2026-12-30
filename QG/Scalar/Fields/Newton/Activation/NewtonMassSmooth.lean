import QG.Scalar.Fields.Transfers.MovingOrderedWaitTaylorMass

/-! Smoothness and the unsubtracted wave formula for the Newton mass gate. -/

noncomputable section

open Filter MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.CellRegion
open private movingOrderedWaitHardCapProfile_measurable movingOrderedWaitHardCapProfile_bounds
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitTaylorMass

set_option autoImplicit false

/-- The mass profile is smooth on the entire energy line, including at zero. -/
theorem newton_mass_profile_smooth (c : Constants) {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ ∞ (movingOrderedWaitTaylorMassProfile c a) := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  rw [contDiff_iff_contDiffAt]
  intro e
  by_cases he : e = 0
  · subst e
    have hcollar : 0 < 5 / 8 * (c.mass * a) := by positivity
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hcollar] with t ht
    by_contra hne
    exact (not_lt_of_ge ht.le) (movingOrderedWaitTaylorMassProfile_support c ha hne).1
  · have hscale : ContDiff ℝ ∞ (fun t : ℝ => t / c.mass) := contDiff_id.div_const _
    have hchi : ContDiff ℝ ∞ AnnularFrame.chi := contDiff_infty.mpr AnnularFrame.chi_smooth
    exact ((hchi.comp (hscale.div_const a)).contDiffAt).div hscale.contDiffAt
      (div_ne_zero he hm.ne')

/-- With the upper cut set to zero, the mass gate multiplies every sector by
the unsubtracted profile at its scaled free energy. -/
theorem newton_mass_zero_wave {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hFree : x.F = S.fock c.hbar) (i : ℕ) (σ : ℝ) {a : ℝ} (ha : 0 < a)
    (v : x.H.E) (n : ℕ) :
    let D := movingOrderedWaitMassGate x i σ (cut := fun _ => 0) measurable_const
      (movingOrderedWaitTaylorMassProfile c a) movingOrderedWaitHardCapProfile
    ∀ᵐ k ∂volume, S.wave n (D v) k =
      (movingOrderedWaitTaylorMassProfile c a ((∑ j, c.hbar * ‖k j‖) / scale i) : ℂ) •
        S.wave n v k := by
  intro D
  have hD : D = movingMassGate S c.hbar (scale i) σ (fun _ => 0) measurable_const
      (movingOrderedWaitTaylorMassProfile c a) movingOrderedWaitHardCapProfile := by
    simp only [D, movingOrderedWaitMassGate, hFree]
    rfl
  rw [hD]
  filter_upwards [movingMassGate_wave S c.hbar (scale i) σ (cut := fun _ => 0) measurable_const
    (movingOrderedWaitTaylorMassProfile_measurable c a) movingOrderedWaitHardCapProfile_measurable
    (movingOrderedWaitTaylorMassProfile_bound c ha) movingOrderedWaitHardCapProfile_bounds n v]
    with k hk
  simpa [movingUpperEnergyWeight, movingMassGateSymbol, freeTotal_time] using hk

end QG.Scalar.Fields
