import QG.Scalar.Scattering.Shifts.LateSpatialCap
import QG.Scalar.Scattering.Shifts.LateSpatialDefect

/-! The physical spin and scalar entries in Cartesian momenta. The
energy and rest axis of the incoming pair replace the sampled variables.
Only the two ramps depend on the smoothing parameters. -/

noncomputable section
open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

def lateSpatialCapMass : ℝ := Classical.choose late_spatial_cap

theorem lateSpatialCapMass_pos : 0 < lateSpatialCapMass :=
  (Classical.choose_spec late_spatial_cap).1

def lateSpatialAxis (p : Shell 2) : Space3 :=
  unitDirection (rest (total p) (nullVec (p 0))).2

def lateSpatialSpin (k : Shell 3) (p : Shell 2) (j : Fin 2) (a : Axis) : Space3 :=
  let P := total p
  let n := lateSpatialAxis p
  let initial := boostTo P (restLeg P n j)
  let atRest := screenBoost (P.1, -P.2) initial (axis a)
  let rotated := turn n (direction k) atRest
  let finalRest := restLeg (recoil k) (direction k) j
  screenBoost (total k) (boostTo (recoil k) finalRest) (screenBoost (recoil k) finalRest rotated)

def lateSpatialSpinEntry (k : Shell 3) (p : Shell 2) (j : Fin 2) :
    Component → Component → ℝ
  | .inr _, .inr _ => 1
  | .inl (a, d), .inl (u, v) => lateSpatialSpin k p j a u * lateSpatialSpin k p j d v
  | _, _ => 0

def lateSpatialJitter (c : Constants) (i : Fin 2) (k : Shell 3) (p : Shell 2) : ℝ :=
  ((total p).1-hardShiftBaseEnergy k i) / hardShiftJitterSlope c k

def lateSpatialDensity (c : Constants) (i : Fin 2) (k : Shell 3) (p : Shell 2) : ℝ :=
  let τ := Canonical.HardShift.ratio k
  jitter (lateSpatialJitter c i k p) / hardShiftJitterSlope c k *
    (expNegInvGlue (1 - (1 - ⟪direction k, lateSpatialAxis p⟫_ℝ) / τ^2) /
      (lateSpatialCapMass * τ^2))

def lateSpatialFormula (c : Constants) (B ε η : ℝ) (i : Fin 2) (a : Spins 3) (s : Spins 2)
    (k : Shell 3) (p : Shell 2) : ℝ :=
  lateSpatialMask ε η k *
    ((-c.vertex * hardShiftMask c B (arguments k) / (2*radius k)) * soft k i (a 2) *
      (∏ j : Fin 2, lateSpatialSpinEntry k p j (s j) (a j.castSucc)) *
      lateSpatialDensity c i k p) / (jac c k * jac c p)

end QG.Scalar.Scattering
