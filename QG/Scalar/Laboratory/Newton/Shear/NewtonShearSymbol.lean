import QG.Scalar.Integration.SlowRows.RegisteredSlowShapeRead
import QG.Scalar.Scattering.UpperClock.Energy.FittedEinsteinShear
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearOriginal

/-! The uncut white shear in order-two energy coordinates. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Boson Scattering QG.Scalar.Evaporation.TerminalActualShearJets
open private legScale from QG.Boson.WhiteSymbol.Scaling
open private slow_uncut_read from QG.Scalar.Integration.SlowRows.RegisteredSlowShapeRead
open private ae_plane_injective from QG.Scalar.Scattering.UpperClock.Energy.FittedEinsteinShear
open private trialEinsteinStrongSymbol from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear
open private trialPlane_nonzero from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearOriginal
open private strongWeight strongWeight_pos shearShell from
  QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearKernel

set_option autoImplicit false

/-- The multiplier for the order-two energy coordinates of a shear leg. -/
def newtonShearWeight (c : Constants) (k : Space3) : ℝ :=
  bracket k ^ 2 * Real.sqrt (c.hbar * ‖k‖)

private theorem shear_leg_weights (c : Constants) (k : Shell 3) :
    legScale c k * newtonShearWeight c (k 2) =
      (c.hbar / (2 * Real.sqrt 2)) *
        (‖k 2‖ * strongWeight (k 2) / (strongWeight (k 0) * strongWeight (k 1))) *
        newtonShearWeight c (k 0) * newtonShearWeight c (k 1) := by
  let s (j : Fin 3) := Real.sqrt (c.hbar * ‖k j‖)
  have hSquare : s 2 * s 2 = c.hbar * ‖k 2‖ :=
    Real.mul_self_sqrt (mul_nonneg c.quantum.le (norm_nonneg _))
  have hHalf (j : Fin 3) : Real.sqrt (c.hbar * ‖k j‖ / 2) = s j / Real.sqrt 2 :=
    Real.sqrt_div (mul_nonneg c.quantum.le (norm_nonneg _)) _
  have hTwo : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hScale : legScale c k = (s 0 * s 1 * s 2) / (2 * Real.sqrt 2) := by
    rw [legScale, Fin.prod_univ_three, hHalf, hHalf, hHalf, div_mul_div_comm, div_mul_div_comm,
      ← sq (Real.sqrt 2), hTwo]
  have hWeight (q : Space3) : bracket q ^ 2 = strongWeight q := Real.sq_sqrt (by positivity)
  rw [hScale]
  simp only [newtonShearWeight, hWeight]
  change (s 0 * s 1 * s 2) / (2 * Real.sqrt 2) * (strongWeight (k 2) * s 2) =
    (c.hbar / (2 * Real.sqrt 2)) *
      (‖k 2‖ * strongWeight (k 2) / (strongWeight (k 0) * strongWeight (k 1))) *
      (strongWeight (k 0) * s 0) * (strongWeight (k 1) * s 1)
  calc
    _ = (s 0 * s 1 * (s 2 * s 2) * strongWeight (k 2)) / (2 * Real.sqrt 2) := by ring
    _ = (c.hbar / (2 * Real.sqrt 2)) * (‖k 2‖ * strongWeight (k 2)) * s 0 * s 1 := by
      rw [hSquare]
      ring
    _ = (c.hbar / (2 * Real.sqrt 2)) *
        ((‖k 2‖ * strongWeight (k 2) / (strongWeight (k 0) * strongWeight (k 1))) *
          (strongWeight (k 0) * strongWeight (k 1))) * s 0 * s 1 := by
      rw [div_mul_cancel₀ _ (mul_ne_zero (strongWeight_pos (k 0)).ne' (strongWeight_pos (k 1)).ne')]
    _ = _ := by ring

/-- On the conserving plane, converting the inputs and output to energy
coordinates identifies the installed uncut symbol with the strong trial symbol. -/
theorem newton_shear_symbol (c : Constants) :
    ∀ᵐ p : Space3 × Space3 ∂volume, let k := planeTriple p; ∀ a : Spins 3,
      uncutWhiteSymbol c k a * (newtonShearWeight c (k 2) : ℂ) =
        (↑(c.hbar / (2 * Real.sqrt 2)) : ℂ) * trialEinsteinStrongSymbol c k a *
          (newtonShearWeight c (k 0) : ℂ) * (newtonShearWeight c (k 1) : ℂ) := by
  filter_upwards [trialPlane_nonzero, ae_plane_injective] with p hNonzero hInjective
  intro k a
  have hShell : k ∈ shearShell :=
    ⟨by change p.1 + p.2 + (-p.1 - p.2) = 0; abel, hNonzero⟩
  rw [← slow_uncut_read c k hNonzero hInjective a, trialEinsteinStrongSymbol,
    trialStrongShearSymbol, Set.indicator_of_mem hShell]
  calc
    _ = (↑(legScale c k * newtonShearWeight c (k 2)) : ℂ) *
        trialEinsteinCubicCoefficient c k a := by rw [Complex.ofReal_mul]; ring
    _ = _ := by
      rw [shear_leg_weights]
      simp only [Complex.ofReal_mul]
      ring

end QG.Scalar.Laboratory
