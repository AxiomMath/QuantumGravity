import QG.Scalar.Integration.LocalTests.RegisteredNearby
import QG.Scalar.Scattering.Delay.RadialDelayMotion
import QG.Scalar.Scattering.Radial.RadialMotionCore

/-! The sixteen-leg position test respects the signed radial motions. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel Scattering Canonical.RadialDelay QG.Scalar.Binding
open RadialMotion (act scalar)
open BindingSourceRotation (spinWeight)

open private toShell positionCoord from QG.Canonical.RadialDelay
open private positionMotion positionMotion_ae motion_measurePreserving positionMate positionMate_ae
  from QG.Scalar.Scattering.Delay.RadialDelayMotionFourier
open private positionRotation positionShift toShell_sub_shift toShell_positionRotation_symm
  position_coordinate_sign position_coordinate_mate position_coordinate_spatial position_coordinate_rotate
  from QG.Scalar.Scattering.Delay.RadialDelayMotionCoordinates
open private weight_norm positionMate_inner from QG.Scalar.Scattering.Delay.RadialDelayMotion
open private spin_inner from QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation

set_option autoImplicit false
set_option maxHeartbeats 800000

local notation "L²(" n ")" => Lp ℂ 2 (volume : Measure (Position n))

private theorem positionLeg_eq_toShell {n : ℕ} (z : Position n) (i : Fin n) :
    positionLeg z i = toShell z i := rfl

private theorem nearbyWeight_shift (c : Constants) (g : Bump) {n : ℕ}
    (D : ℝ) (A : Finset (Fin n)) (y : Space3) (z : Position n) :
    nearbyWeight c g D A (z - positionShift n y) = nearbyWeight c g D A z := by
  simp only [nearbyWeight, nearbyCluster, delayPairWeight, positionLeg_eq_toShell,
    toShell_sub_shift, sub_sub_sub_cancel_right]

private theorem nearbyWeight_rotate (c : Constants) (g : Bump) {n : ℕ}
    (D : ℝ) (A : Finset (Fin n)) (R : Space3 ≃ₗᵢ[ℝ] Space3) (z : Position n) :
    nearbyWeight c g D A ((positionRotation n R).symm z) = nearbyWeight c g D A z := by
  have hPair (p : Fin n × Fin n) :
      delayPairWeight c g D p ((positionRotation n R).symm z) = delayPairWeight c g D p z := by
    unfold delayPairWeight
    apply g.radial
    simp only [positionLeg_eq_toShell, toShell_positionRotation_symm, vacancyShellIsometry_apply,
      ← map_sub, ← map_smul, R.symm.norm_map]
  simp only [nearbyWeight, nearbyCluster, hPair]

private theorem nearbyMultiplier_motion (c : Constants) (g : Bump) {n : ℕ}
    (D : ℝ) (A : Finset (Fin n)) (J : Position n ≃ₗᵢ[ℝ] Position n) (a : Position n)
    (hW : ∀ z, nearbyWeight c g D A (J.symm (z-a)) = nearbyWeight c g D A z) (u : L²(n)) :
    nearbyMultiplier c g D A (positionMotion J a u) =
      positionMotion J a (nearbyMultiplier c g D A u) := by
  apply Lp.ext
  filter_upwards [nearbyMultiplier_ae c g D A (positionMotion J a u), positionMotion_ae J a u,
    positionMotion_ae J a (nearbyMultiplier c g D A u),
    (motion_measurePreserving J a).quasiMeasurePreserving.ae (nearbyMultiplier_ae c g D A u)]
    with z h₁ h₂ h₃ h₄
  change nearbyMultiplier c g D A u (J.symm (z-a)) = _ at h₄
  rw [h₁, h₂, h₃, h₄, hW]

private theorem nearbyMultiplier_mate (c : Constants) (g : Bump) {n : ℕ}
    (D : ℝ) (A : Finset (Fin n)) (u : L²(n)) :
    nearbyMultiplier c g D A (positionMate u) = positionMate (nearbyMultiplier c g D A u) := by
  apply Lp.ext
  filter_upwards [nearbyMultiplier_ae c g D A (positionMate u), positionMate_ae u,
    positionMate_ae (nearbyMultiplier c g D A u), nearbyMultiplier_ae c g D A u] with z h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, map_mul, Complex.conj_ofReal]

private theorem nearbySector_form {c : Constants} (S : RadialMotion) (x : Realized c) (g : Bump)
    (n : ℕ) (D : ℝ) (u v : x.H.E) :
    ⟪S.act x u, nearbySector x g n D (S.act x v)⟫_ℂ = S.scalar ⟪u, nearbySector x g n D v⟫_ℂ := by
  rw [nearbySector_inner, nearbySector_inner]
  cases S with
  | sign =>
    simp only [act, scalar, RingHom.id_apply, position_coordinate_sign, map_smul,
      inner_smul_left, inner_smul_right, ← mul_assoc, Complex.mul_conj', weight_norm,
      Complex.ofReal_one, one_pow, one_mul]
  | mate =>
    simp only [act, scalar, position_coordinate_mate, nearbyMultiplier_mate, positionMate_inner, map_sum]
  | spatial y =>
    simp only [act, scalar, RingHom.id_apply, position_coordinate_spatial]
    let J := LinearIsometryEquiv.refl ℝ (Position n)
    let a := positionShift n y
    have hW (z : Position n) :
        nearbyWeight c g D Finset.univ (J.symm (z-a)) = nearbyWeight c g D Finset.univ z :=
      nearbyWeight_shift c g D Finset.univ y z
    exact Finset.sum_congr rfl fun s _ => by
      rw [nearbyMultiplier_motion c g D Finset.univ J a hW, (positionMotion J a).inner_map_map]
  | rotate A hA =>
    let K := nearbyMultiplier c g D (Finset.univ : Finset (Fin n))
    let R₀ := vacancyLorentzRotation A hA
    let R := R₀.val
    let J := positionRotation n R
    let G := vacancySpatialRotationMatrix R₀
    have hG : BindingInternalRotation.spatial G = R := BindingInternalRotation.spatial_rotationMatrix R₀
    have hW (z : Position n) :
        nearbyWeight c g D Finset.univ (J.symm (z-0)) = nearbyWeight c g D Finset.univ z := by
      rw [sub_zero]
      exact nearbyWeight_rotate c g D Finset.univ R z
    simp only [act, scalar, RingHom.id_apply]
    simp_rw [position_coordinate_rotate x _ A hA, map_sum, map_smul]
    change (∑ s : Spins n, ⟪∑ t, spinWeight R s t • positionMotion J 0 (positionCoord x t u),
        ∑ t, spinWeight R s t • K (positionMotion J 0 (positionCoord x t v))⟫_ℂ) =
      ∑ s : Spins n, ⟪positionCoord x s u, K (positionCoord x s v)⟫_ℂ
    simp_rw [show ∀ f : L²(n), K (positionMotion J 0 f) = positionMotion J 0 (K f)
      from nearbyMultiplier_motion c g D Finset.univ J 0 hW]
    calc
      _ = ∑ t : Spins n, ⟪positionMotion J 0 (positionCoord x t u),
          positionMotion J 0 (K (positionCoord x t v))⟫_ℂ := by
        simpa only [hG] using
          spin_inner G (fun t : Spins n => positionMotion J 0 (positionCoord x t u))
            (fun t : Spins n => positionMotion J 0 (K (positionCoord x t v)))
      _ = _ := Finset.sum_congr rfl fun t _ => (positionMotion J 0).inner_map_map _ _

/-- The actual nearby-sector compression commutes with each signed radial
motion, including the antilinear mate. -/
theorem nearbySector_motion {c : Constants} (S : RadialMotion) (x : Realized c)
    (g : Bump) (n : ℕ) (D : ℝ) (v : x.H.E) :
    nearbySector x g n D (S.act x v) = S.act x (nearbySector x g n D v) := by
  apply ext_inner_left ℂ
  intro u
  obtain ⟨w, rfl⟩ := S.act_surjective x u
  rw [nearbySector_form, S.inner_act]


end QG.Scalar.Integration.RegisteredNearby
