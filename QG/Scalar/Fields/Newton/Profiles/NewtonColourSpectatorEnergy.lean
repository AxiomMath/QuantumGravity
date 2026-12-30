import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourAdditive
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleProjection

/-! Projected windows preserve visible energy above their active annulus. -/

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson

set_option autoImplicit false

/-- The projected window commutes with every sharp visible-energy event
whose frequency cut lies above the enlarged active annulus. -/
theorem newton_colour_spectator_energy {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    {H : Hilbert} (S : Sectors H) (cap : ℕ) (F : ℕ → ℝ) (D wE wSq : ℝ) (U : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v)
    (cut : ℝ) (hCut : ∀ k : Space3, ‖k‖ ∈ Icc (1 / (24 * s * ℓ)) (6 / s) →
      frequency c k < cut) {A : Set ℝ} (hA : MeasurableSet A) :
    let M := wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint)
    Commute M (((rareReturn_outerVisibleObservable c cut).spectral S).P A) := by
  intro M
  let w (k : Space3) := if cut ≤ frequency c k then frequency c k else 0
  have hFreq : Measurable (frequency c) := measurable_const.mul continuous_norm.measurable
  have hw : Measurable w := hFreq.ite (measurableSet_le measurable_const hFreq) measurable_const
  have hZero (k : Space3) (hk : ‖k‖ ∈ Icc (1 / (24 * s * ℓ)) (6 / s)) : w k = 0 :=
    ite_eq_right (hCut k hk).not_ge
  have hRadial (k l : Space3) (h : ‖k‖ = ‖l‖) : w k = w l :=
    congrArg (fun z : ℝ => if cut ≤ z then z else 0) (congrArg (fun z => c.length * z) h)
  have hObs : rareReturn_outerVisibleObservable c cut = sharpAdditiveObservable w hw := rfl
  change M.comp (((rareReturn_outerVisibleObservable c cut).spectral S).P A) =
    (((rareReturn_outerVisibleObservable c cut).spectral S).P A).comp M
  rw [hObs]
  exact QG.Scalar.Dynamics.Radiation.colour_projectedShell_additive_event C c R ρ hs hℓ I hI
    S cap F D wE wSq U hU hw hZero hRadial hA

end QG.Scalar.Fields
