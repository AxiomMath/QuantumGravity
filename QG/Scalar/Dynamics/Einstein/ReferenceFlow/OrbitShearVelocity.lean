import QG.Scalar.Laboratory.Newton.Shear.NewtonShearHamiltonian
import QG.Scalar.Laboratory.Newton.Shear.NewtonStrongCentre

/-! Order-two coordinates and Hamiltonian velocity of the polarized forward shear. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel QG.Scalar.Laboratory Scattering Canonical.BH.RegularFlow
open QG.Scalar.Geometry (coordinates_add x_add)
open QG.Scalar.Geometry.Dirichlet (coordinates_sub x_sub)
open private newton_strong_centre_coordinates from QG.Scalar.Laboratory.Newton.Shear.NewtonStrongCentre

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-- Polarizing the forward shear preserves the order-two domain and keeps
the incident variation together with the two mixed shear terms. -/
theorem orbit_shear_polar_coordinates (c : Constants) {y v : Amp} (hy : X 2 y) (hv : X 2 v) :
    let C := newtonStrongCentre c
    let B := trialEinsteinStrongShear c
    let z := C (y + v) - C y - C v + v
    X 2 z ∧ coordinates 2 z = coordinates 2 v +
      B (coordinates 2 v) (coordinates 2 y) + B (coordinates 2 y) (coordinates 2 v) := by
  intro C B z
  obtain ⟨hSum, hSumCoord⟩ := newton_strong_centre_coordinates c (x_add hy hv)
  obtain ⟨hY, hYCoord⟩ := newton_strong_centre_coordinates c hy
  obtain ⟨hV, hVCoord⟩ := newton_strong_centre_coordinates c hv
  have hFirst := x_sub hSum hY
  have hSecond := x_sub hFirst hV
  refine ⟨x_add hSecond hv, ?_⟩
  change coordinates 2 (C (y + v) - C y - C v + v) = _
  rw [coordinates_add hSecond hv, coordinates_sub hFirst hV, coordinates_sub hSum hY,
    hSumCoord, hYCoord, hVCoord, coordinates_add hy hv]
  change (_ + _ + B (_ + _) (_ + _)) - (_ + B _ _) - (_ + B _ _) + _ = _
  simp only [map_add, add_apply]
  abel

/-- The derivative of the polarized forward shear is the Hamiltonian
velocity of the variation corrected by the two adjoint terms. -/
theorem orbit_shear_velocity (c : Constants) {s : ℝ} {y v : ℝ → Amp} {g l : Amp}
    (hY : ∀ᶠ t in 𝓝 s, X 2 (y t) ∧ X 2 (v t))
    (hg : X 2 g) (hl : X 2 l) (hvg : X 2 (vectorField g)) (hvl : X 2 (vectorField l))
    (hd : HasDerivAt (coordinates 2 ∘ y) (coordinates 2 (vectorField g)) s)
    (hv : HasDerivAt (coordinates 2 ∘ v) (coordinates 2 (vectorField l)) s) :
    let C := newtonStrongCentre c
    let A := trialEinsteinStrongAdjoint c
    let z := fun t => C (y t + v t) - C (y t) - C (v t) + v t
    ∃ D, X 2 D ∧ coordinates 2 D = coordinates 2 l -
      A (coordinates 2 (y s)) (coordinates 2 l) - A (coordinates 2 (v s)) (coordinates 2 g) ∧
      X 2 (vectorField D) ∧ HasDerivAt (coordinates 2 ∘ z) (coordinates 2 (vectorField D)) s := by
  intro C A z
  let B := trialEinsteinStrongShear c
  obtain ⟨L, hL, hLCoord, hVelL, hVelLCoord⟩ := newton_shear_hamiltonian c (y s) hl hvl
  obtain ⟨G, hG, hGCoord, hVelG, hVelGCoord⟩ := newton_shear_hamiltonian c (v s) hg hvg
  let D := L + G - g
  have hVel : vectorField D = vectorField L + vectorField G - vectorField g := by
    funext k i
    simp only [D, vectorField, Pi.add_apply, Pi.sub_apply, mul_add, mul_sub]
  refine ⟨D, x_sub (x_add hL hG) hg, ?_, hVel ▸ x_sub (x_add hVelL hVelG) hvg, ?_⟩
  · change coordinates 2 (L + G - g) = _
    rw [coordinates_sub (x_add hL hG) hg, coordinates_add hL hG, hLCoord, hGCoord]
    change (_ - A _ _) + (_ - A _ _) - _ = _
    abel
  · let p := coordinates 2 ∘ y
    let q := coordinates 2 ∘ v
    let dp := coordinates 2 (vectorField g)
    let dq := coordinates 2 (vectorField l)
    have hPolar : HasDerivAt (fun t => q t + B (q t) (p t) + B (p t) (q t))
        (dq + (B (q s) dp + B dq (p s)) + (B (p s) dq + B dp (q s))) s :=
      (hv.add (B.hasDerivAt_of_bilinear (fun _ => hv) (fun _ => hd))).add
        (B.hasDerivAt_of_bilinear (fun _ => hd) (fun _ => hv))
    have hDerivative : coordinates 2 (vectorField D) =
        dq + (B (q s) dp + B dq (p s)) + (B (p s) dq + B dp (q s)) := by
      rw [hVel, coordinates_sub (x_add hVelL hVelG) hvg, coordinates_add hVelL hVelG,
        hVelLCoord, hVelGCoord]
      change dq + B dq (p s) + B (p s) dq + (dp + B dp (q s) + B (q s) dp) - dp = _
      abel
    rw [hDerivative]
    apply hPolar.congr_of_eventuallyEq
    filter_upwards [hY] with t ht
    exact (orbit_shear_polar_coordinates c ht.1 ht.2).2

end QG.Scalar.Dynamics.Einstein
