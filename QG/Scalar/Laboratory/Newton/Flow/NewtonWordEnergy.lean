import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelJets
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalStability
import QG.Scalar.Geometry.Dirichlet.SpatialWord

/-! The instantaneous Hessian of the free energy plus the interaction,
evaluated on ordered spatial derivatives of the input. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Geometry.Dirichlet
open private weakNorm weakNorm_physical weakPair_self
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- The quadratic energy of one spatial word. -/
def newtonWordEnergy (f : E → ℝ) {n : ℕ} (a : Fin n → Axis) (y : Amp) : ℝ :=
  let w := newtonPoint (spatialWord a y)
  trialWeakPhasePair w w + fderiv ℝ (fderiv ℝ f) (newtonPoint y) w w

/-- The sum of word energies through order `m`, including the empty word. -/
def newtonSobolevEnergy (f : E → ℝ) (m : ℕ) (y : Amp) : ℝ :=
  ∑ n ∈ Finset.range (m + 1), ∑ a : Fin n → Axis, newtonWordEnergy f a y

/-- A unit weak bound on the interaction Hessian gives order-independent
bounds on the energy of each word. -/
theorem newton_word_energy_bounds {f : E → ℝ} {A B : ℝ} {y : Amp}
    (hy : SmoothEnergy y) (h : NewtonKernelJets 0 (newtonPoint y) f A B 1)
    {n : ℕ} (a : Fin n → Axis) :
    normAmp (spatialWord a y) ^ 2 ≤ newtonWordEnergy f a y ∧
      newtonWordEnergy f a y ≤ 3 * normAmp (spatialWord a y) ^ 2 := by
  let w := newtonPoint (spatialWord a y)
  have hw : weakNorm w = normAmp (spatialWord a y) := by
    dsimp only [w]
    rw [newton_point_eq (spatialWord_iteratedFDeriv (m := 2) hy a).1, weakNorm_physical]
  have hH := (h.second w w).value
  rw [Real.norm_eq_abs, one_mul, ← pow_two, hw] at hH
  obtain ⟨hl, hu⟩ := abs_le.mp hH
  unfold newtonWordEnergy
  change _ ≤ trialWeakPhasePair w w + _ ∧ trialWeakPhasePair w w + _ ≤ _
  rw [weakPair_self, hw]
  constructor <;> linarith only [hl, hu]

end QG.Scalar.Laboratory
