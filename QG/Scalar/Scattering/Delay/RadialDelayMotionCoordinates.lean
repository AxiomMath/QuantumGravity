import QG.Scalar.Scattering.Radial.RadialMotion
import QG.Scalar.Scattering.Delay.RadialDelayMotionFourier
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingShortFlight

/-! The physical motions on each position coordinate of the delay. -/

noncomputable section

open Filter MeasureTheory FourierTransform
open scoped Classical ComplexConjugate FourierTransform InnerProductSpace

namespace QG.Scalar.Scattering.RadialMotion
open ScalarModel Recognition Canonical.RadialDelay QG.Scalar.Binding
open BindingSourceRotation (spinMix spinWeight wave_boost_rest)

open private toShell toShell_preserving momentumCoord positionCoord from QG.Canonical.RadialDelay
open private momentumCoord_ae from QG.Scalar.Scattering.Delay.DelayFockTransfer
open private positionMotion positionMotion_ae positionMate positionMate_ae translationPhase
  fourier_positionMotion_ae fourier_positionConjugation_ae
  from QG.Scalar.Scattering.Delay.RadialDelayMotionFourier
open private wave_bounded from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingShortFlight

private def legCoordinates (n : ℕ) :
    Position n ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin n => Space3) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Equiv.sigmaEquivProd (Fin n) Axis).symm).trans
    (LinearIsometryEquiv.piLpCurry ℝ 2 (fun _ : Fin n => fun _ : Axis => ℝ))

private theorem legCoordinates_apply {n : ℕ} (z : Position n) (i : Fin n) :
    legCoordinates n z i = toShell z i := rfl

private theorem toShell_neg {n : ℕ} (z : Position n) : toShell (-z) = -toShell z := rfl

private def positionRotation (n : ℕ) (R : Space3 ≃ₗᵢ[ℝ] Space3) :
    Position n ≃ₗᵢ[ℝ] Position n :=
  ((legCoordinates n).trans (LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Fin n => R))).trans
    (legCoordinates n).symm

private theorem toShell_positionRotation_symm {n : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (z : Position n) :
    toShell ((positionRotation n R).symm z) = vacancyShellIsometry R.symm n (toShell z) := by
  funext i
  change legCoordinates n ((positionRotation n R).symm z) i =
    R.symm (legCoordinates n z i)
  simp [positionRotation, LinearIsometryEquiv.piLpCongrRight_apply]

private def positionShift (n : ℕ) (y : Space3) : Position n :=
  (legCoordinates n).symm (WithLp.toLp 2 fun _ : Fin n => (2 * Real.pi)⁻¹ • y)

private theorem toShell_sub_shift {n : ℕ} (y : Space3) (z : Position n) (i : Fin n) :
    toShell (z - positionShift n y) i = toShell z i - (2 * Real.pi)⁻¹ • y := by
  change legCoordinates n (z - positionShift n y) i = _
  simp [positionShift, legCoordinates_apply]

private theorem character_positionShift (c : Constants) {n : ℕ} (y : Space3) (z : Position n) :
    character c.hbar (0,y) (freeTotal c.hbar (toShell z)) =
      translationPhase (positionShift n y) z := by
  have hI : ⟪positionShift n y, z⟫_ℝ =
      ∑ i : Fin n, (2 * Real.pi)⁻¹ * ⟪y,toShell z i⟫_ℝ := by
    rw [← (legCoordinates n).inner_map_map]
    simp only [positionShift, LinearIsometryEquiv.apply_symm_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl (fun i _ => real_inner_smul_left y (toShell z i) _)
  have hP : ⟪y,(freeTotal c.hbar (toShell z)).2⟫_ℝ =
      c.hbar * ∑ i : Fin n, ⟪y,toShell z i⟫_ℝ := by
    rw [Boson.freeTotal_space, inner_sum, Finset.mul_sum]
    simp only [real_inner_smul_right]
  have harg : (0 * (freeTotal c.hbar (toShell z)).1 -
      ⟪y,(freeTotal c.hbar (toShell z)).2⟫_ℝ) / c.hbar =
      -2 * Real.pi * ⟪positionShift n y,z⟫_ℝ := by
    rw [zero_mul, zero_sub, hP, hI, ← Finset.mul_sum]
    field_simp [c.quantum.ne', Real.pi_ne_zero]
  unfold character translationPhase
  rw [Prod.fst, Prod.snd, harg, mul_comm]

private theorem fourier_coordinate_ae {c : Constants} (x : Realized c)
    {n : ℕ} (s : Spins n) (v : x.H.E) :
    (𝓕 (positionCoord x s v) : Lp ℂ 2 (volume : Measure (Position n))) =ᵐ[volume]
      fun z => x.F.wave n v (toShell z) s := by
  let F := Lp.fourierTransformₗᵢ (Position n) ℂ
  let C : Lp ℂ 2 (volume : Measure (Shell n)) →ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (Position n)) := Lp.compMeasurePreservingₗᵢ ℂ toShell (toShell_preserving n)
  change F (F.symm (C (momentumCoord x s v))) =ᵐ[volume] _
  rw [F.apply_symm_apply]
  exact (Lp.coeFn_compMeasurePreserving _ (toShell_preserving n)).trans
    ((toShell_preserving n).quasiMeasurePreserving.ae_eq_comp (momentumCoord_ae x s v))

private theorem position_coordinate_sign {c : Constants} (x : Realized c)
    {n : ℕ} (s : Spins n) (v : x.H.E) :
    positionCoord x s (x.θ.boundary.symmetry.sign v) = RowSign.weight s • positionCoord x s v := by
  let F := Lp.fourierTransformₗᵢ (Position n) ℂ
  apply F.injective
  rw [map_smul]
  apply Lp.ext
  filter_upwards [fourier_coordinate_ae x s (x.θ.boundary.symmetry.sign v),
    fourier_coordinate_ae x s v,
    (toShell_preserving n).quasiMeasurePreserving.ae
      (RowSign.wave_sign x.θ.boundary.symmetry n v),
    Lp.coeFn_smul (RowSign.weight s) (F (positionCoord x s v))] with z h₁ h₂ h₃ h₄
  change F (positionCoord x s (x.θ.boundary.symmetry.sign v)) z = _ at h₁
  change F (positionCoord x s v) z = _ at h₂
  rw [h₁, h₄, Pi.smul_apply, smul_eq_mul, h₂]
  exact h₃ s

private theorem position_coordinate_mate {c : Constants} (x : Realized c)
    {n : ℕ} (s : Spins n) (v : x.H.E) :
    positionCoord x s (x.θ.boundary.symmetry.mate v) = positionMate (positionCoord x s v) := by
  let F := Lp.fourierTransformₗᵢ (Position n) ℂ
  apply F.injective
  apply Lp.ext
  filter_upwards [fourier_coordinate_ae x s (x.θ.boundary.symmetry.mate v),
    (Measure.measurePreserving_neg (volume : Measure (Position n))).quasiMeasurePreserving.ae
      (fourier_coordinate_ae x s v),
    (toShell_preserving n).quasiMeasurePreserving.ae
      (vacancyFock_wave_mate x.F x.θ.boundary.symmetry v n),
    fourier_positionConjugation_ae (positionCoord x s v)] with z h₁ h₂ h₃ h₄
  change (F (positionCoord x s v)) (-z) = _ at h₂
  change F (positionCoord x s (x.θ.boundary.symmetry.mate v)) z = _ at h₁
  change F (positionMate (positionCoord x s v)) z = conj (F (positionCoord x s v) (-z)) at h₄
  rw [h₁, h₄, h₂, toShell_neg]
  exact congrFun h₃ s

private theorem position_coordinate_spatial {c : Constants} (x : Realized c)
    {n : ℕ} (s : Spins n) (y : Space3) (v : x.H.E) :
    positionCoord x s (freeTranslation x (0,y) v) =
      positionMotion (LinearIsometryEquiv.refl ℝ (Position n)) (positionShift n y)
        (positionCoord x s v) := by
  let F := Lp.fourierTransformₗᵢ (Position n) ℂ
  apply F.injective
  apply Lp.ext
  filter_upwards [fourier_coordinate_ae x s (freeTranslation x (0,y) v),
    fourier_coordinate_ae x s v,
    (toShell_preserving n).quasiMeasurePreserving.ae (wave_bounded x (charBB c.hbar (0,y)) n v),
    fourier_positionMotion_ae (LinearIsometryEquiv.refl ℝ (Position n)) (positionShift n y)
      (positionCoord x s v)] with z h₁ h₂ h₃ h₄
  change F (positionCoord x s (freeTranslation x (0,y) v)) z = _ at h₁
  change F (positionCoord x s v) z = _ at h₂
  change F (positionMotion (LinearIsometryEquiv.refl ℝ _) (positionShift n y)
    (positionCoord x s v)) z = translationPhase (positionShift n y) z * F (positionCoord x s v) z at h₄
  rw [h₁, h₄, h₂]
  simpa only [freeTranslation, Pi.smul_apply, smul_eq_mul, character_positionShift] using congrFun h₃ s

private theorem position_coordinate_rotate {c : Constants} (x : Realized c)
    {n : ℕ} (s : Spins n) (A : Lorentz) (hA : A.L (1,0) = (1,0)) (v : x.H.E) :
    let R := (vacancyLorentzRotation A hA).val
    positionCoord x s (x.F.boost A v) =
      ∑ t : Spins n, spinWeight R s t • positionMotion (positionRotation n R) 0 (positionCoord x t v) := by
  let R := (vacancyLorentzRotation A hA).val
  let J := positionRotation n R
  let F := Lp.fourierTransformₗᵢ (Position n) ℂ
  apply F.injective
  simp only [map_sum, map_smul]
  apply Lp.ext
  have h (t : Spins n) :
      (spinWeight R s t • F (positionMotion J 0 (positionCoord x t v))) =ᵐ[volume]
        fun z => spinWeight R s t * x.F.wave n v (vacancyShellIsometry R.symm n (toShell z)) t := by
    filter_upwards [Lp.coeFn_smul (spinWeight R s t) (F (positionMotion J 0 (positionCoord x t v))),
      fourier_positionMotion_ae J 0 (positionCoord x t v),
      J.symm.measurePreserving.quasiMeasurePreserving.ae (fourier_coordinate_ae x t v)]
      with z h₁ h₂ h₃
    change (F (positionCoord x t v)) (J.symm z) = _ at h₃
    change F (positionMotion J 0 (positionCoord x t v)) z =
      translationPhase 0 z * F (positionCoord x t v) (J.symm z) at h₂
    rw [h₁, Pi.smul_apply, smul_eq_mul, h₂, h₃, toShell_positionRotation_symm]
    simp [translationPhase]
  filter_upwards [fourier_coordinate_ae x s (x.F.boost A v),
    (toShell_preserving n).quasiMeasurePreserving.ae (wave_boost_rest x.F A hA n v),
    ae_all_iff.mpr h, Lp.coeFn_fun_finsetSum Finset.univ
      (fun t => spinWeight R s t • F (positionMotion J 0 (positionCoord x t v)))]
    with z h₁ h₂ h₃ h₄
  change F (positionCoord x s (x.F.boost A v)) z = _ at h₁
  change F (positionCoord x s (x.F.boost A v)) z =
    (∑ t : Spins n, spinWeight R s t • F (positionMotion J 0 (positionCoord x t v))) z
  rw [h₁, h₂ s, h₄]
  exact Finset.sum_congr rfl fun t _ => (h₃ t).symm

end QG.Scalar.Scattering.RadialMotion
