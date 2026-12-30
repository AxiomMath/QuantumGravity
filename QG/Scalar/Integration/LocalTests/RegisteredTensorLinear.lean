import QG.Scalar.Integration.LocalTests.RegisteredTensorIncident

/-! Complex linearity before passing to Lebesgue classes. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredTensor

open ScalarModel
open private trialScreenProject from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalScreenNorm

set_option autoImplicit false

private theorem incident_add (a : ℝ) (j : ℕ) (p : Space3) (v w : Fibre) :
    incident a j p (v + w) = incident a j p v + incident a j p w := by
  funext d
  by_cases hp : p ∈ Fields.ScalarConversion.lowBand a j
  · by_cases hd : d = sc <;>
      simp [incident, hp, hd, trialScreenProject, add_mul, Finset.sum_add_distrib]
  · simp [incident, hp]

private theorem incident_smul (a : ℝ) (j : ℕ) (p : Space3) (z : ℂ) (v : Fibre) :
    incident a j p (z • v) = z • incident a j p v := by
  funext d
  by_cases hp : p ∈ Fields.ScalarConversion.lowBand a j
  · by_cases hd : d = sc
    · simp [incident, hp, hd]
    · simp only [incident, ite_eq_left hp, Pi.smul_apply, ite_eq_right hd, trialScreenProject,
        smul_eq_mul, mul_assoc, Finset.mul_sum]
  · simp [incident, hp]

/-- The profile with the physical incident cut is linear in every
complex label, including those with a scalar component. -/
def column (a : ℝ) (j : ℕ) (p k : Space3) (s : Spins 2) : Fibre →ₗ[ℂ] ℂ where
  toFun v := profile a j p k (incident a j p v) s
  map_add' v w := by
    have h (l : Space3) (x y : Fibre) :
        contraction (x + y) l = contraction x l + contraction y l := by
      simp only [contraction, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    simp only [profile, raw, incident_add, h]
    ring
  map_smul' z v := by
    have h (l : Space3) (x : Fibre) : contraction (z • x) l = z * contraction x l := by
      simp only [contraction, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [profile, raw, incident_smul, h, RingHom.id_apply, smul_eq_mul]
    ring

end QG.Scalar.Integration.RegisteredTensor
