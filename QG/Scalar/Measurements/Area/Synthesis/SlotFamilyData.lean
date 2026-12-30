import QG.Scalar.Measurements.Area.Exterior.Projection
import QG.Scalar.Measurements.Area.LowBlock.Bands
import QG.Scalar.Measurements.Area.LowBlock.Small

/-! Finite physical input for the infrared slot application. -/

noncomputable section

open Finset QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Scalar.Laboratory
open QG.Scalar.Measurements.Area.LowBlock QG.Scalar.Measurements.Area.Exterior
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.Synthesis
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 768
set_option synthInstance.maxHeartbeats 120000

/-- A polynomial-size family of unit-bounded restricted pairs, with the
two moment fits for each slot. The coefficient bound is uniform over
slots and the crossed bound is in the assigned white basis. -/
def InfraredPairs {c : Constants} (shear : Shear c) (b : WhiteBasis) (q : ℕ)
    {L : ℝ} (hL : 0 < L) (a : ℝ) (k : ℕ) (y₀ y₁ : realFrameSpace) : Prop :=
  ∃ R : ℝ, a^100 ≤ R ∧ R ≤ a^q ∧
    ∃ E : Submodule ℝ realFrameSpace, ∃ hFinite : FiniteDimensional ℝ E,
    ∃ ι : Type, ∃ hCard : Fintype ι,
      letI : FiniteDimensional ℝ E := hFinite
      letI : CompleteSpace E := E.closed_of_finiteDimensional.completeSpace_coe
      letI : Fintype ι := hCard
      let m := ⌈a^8⌉₊
      let M := ⌈a^16⌉₊
      let β := lowRadius R
      let D := whiteInfraredCut β
      let P := whiteMomentProjection β M
      let A := whiteInfraredResidual β M
      let e := E.starProjection
      (Module.finrank ℝ E : ℝ) ≤ a^q ∧ (Fintype.card ι : ℝ) ≤ a^q ∧
      (∀ v ∈ E, A v = v) ∧
      ∃ (r s : Fin k → ι → realFrameSpace) (coeff : Fin k → ι → ℂ),
        (∀ i t, r i t ∈ E ∧ s i t ∈ E ∧ ‖r i t‖ ≤ 1 ∧ ‖s i t‖ ≤ 1) ∧
        (∀ i t, let K := scaledKernel shear hL (r i t)
          (∀ u v, K (D u) (D v) = K u v) ∧
          (∀ u v, K (P u) (P v) = 0) ∧
          SquareBound b (K.bilinearComp P (A-e)) (Real.exp (-(a^16*R)))) ∧
        (∀ i j, i ≠ j → ∀ t p,
          scaledShearVector shear hL (r i t) (r j p) = 0 ∧
          scaledShearVector shear hL (r i t) (s j p) = 0) ∧
        (∀ i, ∑ t, ‖coeff i t‖ ≤ Real.exp (((m : ℝ)+2+1/16)*R)) ∧
        let z (i : Fin k) (g : ℂ → ℝ) :=
          ∑ t, (g (coeff i t)/c.hbar) • P (scaledShearVector shear hL (r i t) (s i t))
        ∀ (i : Fin k) (j : ModeIndex),
          (a < (j.degree : ℝ) →
            whiteRadialEquiv (z i Complex.re) j = 0 ∧ whiteRadialEquiv (z i Complex.im) j = 0) ∧
          (∀ t ≤ m,
            ⟪radialMoment a t, whiteRadialEquiv y₀ j⟫_ℝ =
              ⟪radialMoment β t, whiteRadialEquiv (z i Complex.re) j⟫_ℝ ∧
            ⟪radialMoment a t, whiteRadialEquiv y₁ j⟫_ℝ =
              ⟪radialMoment β t, whiteRadialEquiv (z i Complex.im) j⟫_ℝ)

end QG.Scalar.Measurements.Area.Synthesis
