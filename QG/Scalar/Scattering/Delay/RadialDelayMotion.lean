import QG.Scalar.Scattering.Delay.RadialDelayMotionCoordinates
import QG.Scalar.Scattering.Delay.RadialDelayMotionPiece
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation
import QG.Spectral.Translations

/-! The actual close-position compression commutes with each radial motion. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.RadialMotion
open ScalarModel Recognition Canonical.RadialDelay QG.Scalar.Binding
open BindingSourceRotation (spinWeight)

open private toShell positionCoord lpMultiplier closeWeight_bounds closeWeight_measurable
  from QG.Canonical.RadialDelay
open private lpMultiplier_ae from QG.Scalar.Scattering.Delay.DelayFockTransfer
open private positionMotion positionMotion_ae motion_measurePreserving positionMate positionMate_ae
  from QG.Scalar.Scattering.Delay.RadialDelayMotionFourier
open private positionRotation positionShift toShell_sub_shift toShell_positionRotation_symm
  position_coordinate_sign position_coordinate_mate position_coordinate_spatial position_coordinate_rotate
  from QG.Scalar.Scattering.Delay.RadialDelayMotionCoordinates
open private spin_inner from QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation

local notation "L²(" n ")" => Lp ℂ 2 (volume : Measure (Position n))

private theorem weight_norm {n : ℕ} (s : Spins n) : ‖RowSign.weight s‖ = 1 := by
  unfold RowSign.weight
  rw [norm_prod]
  exact Finset.prod_eq_one fun i _ => by split <;> simp

private theorem closeWeight_norm_le_one (c : Constants) (g : Bump) {n : ℕ}
    (D : ℝ) (z : Position n) : ‖(closeWeight c g D z : ℂ)‖ ≤ 1 := by
  have h := closeWeight_bounds c g D z
  rw [Complex.norm_real, Real.norm_of_nonneg h.1]
  exact h.2

private def closeMultiplier (c : Constants) (g : Bump) (n : ℕ) (D : ℝ) : L²(n) →L[ℂ] L²(n) :=
  lpMultiplier (μ := (volume : Measure (Position n))) (fun z => (closeWeight c g D z : ℂ))
    ⟨closeWeight_measurable c g D, 1, closeWeight_norm_le_one c g D⟩
    (closeWeight_norm_le_one c g D)

private theorem closeMultiplier_ae (c : Constants) (g : Bump) {n : ℕ}
    (D : ℝ) (u : L²(n)) :
    closeMultiplier c g n D u =ᵐ[volume] fun z => (closeWeight c g D z : ℂ) * u z :=
  lpMultiplier_ae ⟨closeWeight_measurable c g D, 1, closeWeight_norm_le_one c g D⟩
    (closeWeight_norm_le_one c g D) u

private theorem closeWeight_shift (c : Constants) (g : Bump) {n : ℕ}
    (D : ℝ) (y : Space3) (z : Position n) :
    closeWeight c g D (z - positionShift n y) = closeWeight c g D z := by
  unfold closeWeight
  congr 1
  apply Finset.prod_congr rfl
  intro p _
  simp only [toShell_sub_shift, sub_sub_sub_cancel_right]

private theorem closeWeight_rotate (c : Constants) (g : Bump) {n : ℕ}
    (D : ℝ) (R : Space3 ≃ₗᵢ[ℝ] Space3) (z : Position n) :
    closeWeight c g D ((positionRotation n R).symm z) = closeWeight c g D z := by
  unfold closeWeight
  congr 1
  apply Finset.prod_congr rfl
  intro p _
  congr 1
  apply g.radial
  simp only [toShell_positionRotation_symm, vacancyShellIsometry_apply, ← map_sub, ← map_smul,
    R.symm.norm_map]

private theorem closeMultiplier_motion (c : Constants) (g : Bump) {n : ℕ} (D : ℝ)
    (J : Position n ≃ₗᵢ[ℝ] Position n) (a : Position n)
    (hW : ∀ z, closeWeight c g D (J.symm (z-a)) = closeWeight c g D z) (u : L²(n)) :
    closeMultiplier c g n D (positionMotion J a u) =
      positionMotion J a (closeMultiplier c g n D u) := by
  apply Lp.ext
  filter_upwards [closeMultiplier_ae c g D (positionMotion J a u), positionMotion_ae J a u,
    positionMotion_ae J a (closeMultiplier c g n D u),
    (motion_measurePreserving J a).quasiMeasurePreserving.ae (closeMultiplier_ae c g D u)]
    with z h₁ h₂ h₃ h₄
  change closeMultiplier c g n D u (J.symm (z-a)) = _ at h₄
  rw [h₁, h₂, h₃, h₄, hW]

private theorem closeMultiplier_mate (c : Constants) (g : Bump) {n : ℕ}
    (D : ℝ) (u : L²(n)) :
    closeMultiplier c g n D (positionMate u) = positionMate (closeMultiplier c g n D u) := by
  apply Lp.ext
  filter_upwards [closeMultiplier_ae c g D (positionMate u), positionMate_ae u,
    positionMate_ae (closeMultiplier c g n D u), closeMultiplier_ae c g D u]
    with z h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, map_mul, Complex.conj_ofReal]

private theorem positionMate_inner {n : ℕ} (v w : L²(n)) :
    ⟪positionMate v,positionMate w⟫_ℂ = conj ⟪v,w⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [positionMate_ae v, positionMate_ae w] with z hv hw
  rw [hv, hw]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_conj]

private theorem B_inner {c : Constants} (x : Realized c) (g : Bump) (n : ℕ) (D : ℝ)
    (u v : x.H.E) :
    ⟪u, B x g n D v⟫_ℂ =
      ∑ s : Spins n, ⟪positionCoord x s u, closeMultiplier c g n D (positionCoord x s v)⟫_ℂ := by
  unfold B
  dsimp only
  simp_rw [sum_apply, ContinuousLinearMap.comp_apply, inner_sum,
    ContinuousLinearMap.adjoint_inner_right]
  rfl

private theorem B_form {c : Constants} (S : RadialMotion) (x : Realized c) (g : Bump)
    (n : ℕ) (D : ℝ) (u v : x.H.E) :
    ⟪S.act x u, B x g n D (S.act x v)⟫_ℂ = S.scalar ⟪u, B x g n D v⟫_ℂ := by
  rw [B_inner, B_inner]
  let K := closeMultiplier c g n D
  cases S with
  | sign =>
    simp only [act, scalar, RingHom.id_apply, position_coordinate_sign, map_smul,
      inner_smul_left, inner_smul_right, ← mul_assoc, Complex.mul_conj', weight_norm,
      Complex.ofReal_one, one_pow, one_mul]
  | mate =>
    simp only [act, scalar, position_coordinate_mate, closeMultiplier_mate, positionMate_inner, map_sum]
  | spatial y =>
    simp only [act, scalar, RingHom.id_apply, position_coordinate_spatial]
    let J := LinearIsometryEquiv.refl ℝ (Position n)
    let a := positionShift n y
    have hW (z : Position n) : closeWeight c g D (J.symm (z-a)) = closeWeight c g D z :=
      closeWeight_shift c g D y z
    exact Finset.sum_congr rfl fun s _ => by
      rw [closeMultiplier_motion c g D J a hW, (positionMotion J a).inner_map_map]
  | rotate A hA =>
    let R₀ := vacancyLorentzRotation A hA
    let R := R₀.val
    let J := positionRotation n R
    let G := vacancySpatialRotationMatrix R₀
    have hG : BindingInternalRotation.spatial G = R := BindingInternalRotation.spatial_rotationMatrix R₀
    have hW (z : Position n) : closeWeight c g D (J.symm (z-0)) = closeWeight c g D z := by
      rw [sub_zero]
      exact closeWeight_rotate c g D R z
    simp only [act, scalar, RingHom.id_apply]
    simp_rw [position_coordinate_rotate x _ A hA, map_sum, map_smul]
    change (∑ s : Spins n, ⟪∑ t, spinWeight R s t • positionMotion J 0 (positionCoord x t u),
        ∑ t, spinWeight R s t • K (positionMotion J 0 (positionCoord x t v))⟫_ℂ) =
      ∑ s : Spins n, ⟪positionCoord x s u, K (positionCoord x s v)⟫_ℂ
    simp_rw [show ∀ f : L²(n), K (positionMotion J 0 f) = positionMotion J 0 (K f)
      from closeMultiplier_motion c g D J 0 hW]
    calc
      _ = ∑ t : Spins n, ⟪positionMotion J 0 (positionCoord x t u),
          positionMotion J 0 (K (positionCoord x t v))⟫_ℂ := by
        simpa only [hG] using
          spin_inner G (fun t : Spins n => positionMotion J 0 (positionCoord x t u))
            (fun t : Spins n => positionMotion J 0 (K (positionCoord x t v)))
      _ = _ := Finset.sum_congr rfl fun t _ =>
        (positionMotion J 0).inner_map_map _ _

/-- The Fock compression of the relative close-position multiplier
commutes with the physical motion, including the antilinear mate. -/
theorem B_commute {c : Constants} (S : RadialMotion) (x : Realized c) (g : Bump)
    (n : ℕ) (D : ℝ) (v : x.H.E) :
    B x g n D (S.act x v) = S.act x (B x g n D v) := by
  suffices h : Function.Surjective (S.act x) ∧
      ∀ u w, ⟪S.act x u, S.act x w⟫_ℂ = S.scalar ⟪u,w⟫_ℂ by
    apply ext_inner_left ℂ
    intro u
    obtain ⟨w, rfl⟩ := h.1 u
    rw [B_form, h.2]
  cases S with
  | sign => exact ⟨x.θ.boundary.symmetry.sign.surjective, x.θ.boundary.symmetry.sign.inner_map_map⟩
  | mate => exact ⟨x.θ.boundary.symmetry.involutive.surjective, x.θ.boundary.symmetry.anti⟩
  | spatial y =>
    let U := QG.Spectral.translations x.F.charge c.hbar (0,y)
    exact ⟨U.surjective, U.inner_map_map⟩
  | rotate A hA => exact ⟨(x.F.boost A).surjective, (x.F.boost A).inner_map_map⟩

end QG.Scalar.Scattering.RadialMotion
