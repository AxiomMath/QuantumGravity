import QG.Scalar.Fields.Newton.Readings.HighPhaseBand
import QG.Scalar.Fields.Newton.Angular.HighPhysicalRow
import QG.Scalar.Fields.Newton.Angular.HighPriceCut
import QG.Scalar.Laboratory.Newton.Flow.NewtonCutPair

/-! The two parts of the signed mask use the same activation readings.
The angular error uses only the first mass coordinate. -/

noncomputable section

open Filter
open scoped ContDiff Polynomial

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_eq_half_pair from QG.Scalar.Laboratory.Newton.Flow.NewtonCutPair
open private softGamma from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

/-- Keep the exact saturation on the angular error. The finite
band can still be chosen before the strong argument. -/
theorem high_phase_masks {Z : Set E} {a : ℝ} (ha : 0 < a) (ε : ℝ) (p : ℝ[X])
    {f : Fin 7 → E → ℝ} {m : E → ℝ} (hf : ∀ i, HighPhaseBand Z (f i)) (hm : HighPhaseBand Z m) :
    HighPhaseBand Z (fun y => highSoftMask a (fun k => f k.succ y)) ∧
      HighPhaseBand Z (fun y => highAngularTerm a ε (fun k => f k y) (p.eval (m y))) := by
  have hMask := HighPhaseBand.comp (high_soft_mask_smooth ha) (fun i => hf i.succ)
  refine ⟨hMask,?_⟩
  let γ (q : Fin 7 → ℝ) := softGamma (highAngularDefect q / ε)^2 - 1
  have hT : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hγ : ContDiff ℝ ∞ γ := by
    unfold γ softGamma highAngularDefect
    exact ((hT.comp (by fun_prop)).pow 2).sub contDiff_const
  have hP : ContDiff ℝ ∞ p.eval := by simpa using p.contDiff_aeval (𝕜 := ℝ) ∞
  let g (q : Fin 3 → ℝ) := q 0 * q 1 * p.eval (q 2)
  have hg : ContDiff ℝ ∞ g :=
    ((contDiff_apply ℝ ℝ 0).mul (contDiff_apply ℝ ℝ 1)).mul
      (hP.comp (contDiff_apply ℝ ℝ 2))
  let u : Fin 3 → E → ℝ := ![fun y => highSoftMask a (fun k => f k.succ y),
    fun y => γ (fun k => f k y), m]
  have hu (i : Fin 3) : HighPhaseBand Z (u i) := by
    fin_cases i
    · exact hMask
    · exact HighPhaseBand.comp hγ hf
    · exact hm
  exact HighPhaseBand.comp hg hu

/-- Restoring the full free mass profile keeps translation invariance
and extends the fixed-scale estimate to the entire strong ball. -/
theorem high_phase_masked (c : Constants) {a ρ : ℝ} (ha : 0 < a) (hρ : ρ ≤ 1)
    (s : ℝ) {f : E → ℝ}
    (hf : HighPhaseBand {z : E | ‖z‖ ≤ ρ ∧ s * strongFree z ≤ 2*(c.mass*a)} f) :
    let V (z : E) := movingOrderedWaitTaylorMassProfile c a (s * strongFree z)^2 * f z
    HighPhasePrice {z : E | ‖z‖ ≤ ρ} V ∧ ∀ b z, V (newtonTranslate b z) = V z := by
  intro V
  refine ⟨high_price_cut c ha s hρ hf.1,?_⟩
  intro b z
  have h : strongFree (newtonTranslate b z) = strongFree z := by
    simp only [strongFree_eq_half_pair,newton_weak_pair_translate]
  dsimp only [V]
  rw [h,hf.2.1 b z]

end QG.Scalar.Fields
