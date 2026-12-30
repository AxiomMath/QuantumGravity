import QG.Canonical.Scattering

/-! Invariant variables on the positive-mass conservation shell of the five-point kernels. -/

noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel Canonical

def mass (u : FiveShell) := invariantMass (total u.val.1)

def rho (u : FiveShell) (a : Fin 3) :=
  -minkowski (total u.val.1) (nullVec (u.val.2 a)) / mass u ^ 2

def outgoing (a b : Fin 3) : Finset (PairIndex 2 3) := {.inr a, .inr b}

def virtuality (u : FiveShell) (a b : Fin 3) :=
  |squareMass (signedLegs u.val.1 u.val.2) (outgoing a b)| / mass u ^ 2

def envelope (c : Constants) (m : ℝ) :=
  max ((m / c.mass) ^ 4) ((c.vertex * m) ^ 4)

def SmallMass (c : Constants) (M : ℝ) : Prop :=
  ∀ m ∈ Set.Ioc (0 : ℝ) M, m / c.mass < 1/2 ∧ c.vertex * m < 1 ∧
    envelope c m < 1/4 ∧ 2 * envelope c m * (1 + Real.log (1 / (c.vertex * m))) < 1

theorem mass_pos (u : FiveShell) : 0 < mass u := u.property.2

theorem planck_pos (c : Constants) : 0 < c.mass :=
  Real.sqrt_pos.2 (div_pos c.quantum c.gravity)

theorem vertex_pos (c : Constants) : 0 < c.vertex :=
  Real.sqrt_pos.2 (div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) c.gravity) c.quantum)

theorem continuous_mass : Continuous mass := by
  unfold mass invariantMass minkowski total nullVec
  fun_prop

theorem continuous_rho (a : Fin 3) : Continuous (fun u => rho u a) := by
  refine Continuous.div ?_ (continuous_mass.pow 2) (fun u => pow_ne_zero 2 (mass_pos u).ne')
  unfold minkowski total nullVec
  fun_prop

theorem continuous_envelope (c : Constants) : Continuous (envelope c) := by
  unfold envelope
  fun_prop

end QG.Scalar.Scattering
