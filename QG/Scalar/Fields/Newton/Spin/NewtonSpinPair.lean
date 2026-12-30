import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegBose
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularProjections
import Mathlib.MeasureTheory.Integral.Prod

/-! Pairings on the Cartesian spin carrier and the projected Fock space. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Scattering
open private trialAnnularChangedLegIsometry from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegRow

set_option autoImplicit false

/-- A product input on the spin carrier pairs separately over its
spectator and changed-leg variables. -/
theorem newton_spin_pair {S : Type*} [MeasurableSpace S] (τ : Measure S) [SFinite τ]
    (j : ℕ) (v w : TrialActiveSpinL2 τ j) (f g : S → ℂ)
    (u t : Lp (EuclideanSpace ℂ (Spins j)) 2 (volume : Measure (Shell j)))
    (hv : ⇑v =ᵐ[τ.prod (volume : Measure (Shell j))] fun z => f z.1 • u z.2)
    (hw : ⇑w =ᵐ[τ.prod (volume : Measure (Shell j))] fun z => g z.1 • t z.2) :
    ⟪v, w⟫_ℂ = (∫ y, conj (f y) * g y ∂τ) * ⟪u, t⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  calc
    _ = ∫ z : S × Shell j, (conj (f z.1) * g z.1) * ⟪u z.2, t z.2⟫_ℂ ∂τ.prod volume := by
      apply integral_congr_ae
      filter_upwards [hv, hw] with z hzv hzw
      rw [hzv, hzw, inner_smul_left, inner_smul_right, mul_assoc]
    _ = _ := integral_prod_mul (μ := τ) (ν := volume)
      (fun y => conj (f y) * g y) (fun k => ⟪u k, t k⟫_ℂ)

/-- Moving the unchanged active legs into the spectator measure preserves
the pairing of the original annular count projection. -/
theorem newton_changed_pair {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    {V : Set Space3} (hV : MeasurableSet V) (s d j : ℕ) (v w : H.E) :
    ⟪trialAnnularFockChangedLegInput F hV s d j v, trialAnnularFockChangedLegInput F hV s d j w⟫_ℂ =
      ⟪trialAnnularProjection F hV (s+j) d v, trialAnnularProjection F hV (s+j) d w⟫_ℂ := by
  let A := trialAnnularFockChangedLegInput F hV s d j
  let P := trialAnnularProjection F hV (s+j) d
  have hNorm (z : H.E) : ‖A z‖ = ‖P z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖trialAnnularChangedLegIsometry s d hV j
      (trialAnnularFockLabelledInput F hV (s+j) d z)‖ ^ 2 =
        ‖trialAnnularProjection F hV (s+j) d z‖ ^ 2
    rw [LinearIsometry.norm_map, trialAnnularFockLabelledInput_norm_sq, trialAnnularProjection_norm_sq]
  change ⟪A v, A w⟫_ℂ = ⟪P v, P w⟫_ℂ
  rw [inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (A v) (A w),
    inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (P v) (P w)]
  simp only [← map_smul, ← map_add, ← map_sub, hNorm]

end QG.Scalar.Fields
