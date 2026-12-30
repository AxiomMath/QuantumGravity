import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingGateCovariance
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOneParticle
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralSpectral
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceRotation
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertSymmetry

/-! The Cartesian position operations on the post-dilation one-particle
chart are the original realized Fock operations. -/

noncomputable section

open Filter FourierTransform MeasureTheory QG.ScalarModel QG.Boson
open scoped Classical ComplexConjugate FourierTransform InnerProductSpace Matrix

namespace QG.Scalar.Binding.PressureFillingPhysicalMotion

open PressureFillingGateCovariance
open PressureFillingOneParticle
open PressureFillingSemiclassical (Spatial)
open PressureFillingWeylConjugateMotion (positionConjugation positionMotion)
open PressureFillingWeylHilbert (ComponentSpace)
open PressureFillingNeutralSpectral (spatial translation)
open BindingSourceRotation (spinEntry spinWeight spinMix wave_boost_rest)
open private sectors oneMomentum_preserving from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOneParticle
open private axisVector rotationEntry from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingGateCovariance
open private wave_bounded from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingShortFlight
open private restLorentz translation_apply from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralSpectral

private theorem motion_momentum_ae (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3)
    (u : ComponentSpace Component) :
    momentumAmp (componentMotion R y u) =ᵐ[volume]
      fun p => translationPhase y p • (componentRotation R).mulVec (momentumAmp u (R.symm p)) := by
  filter_upwards [ae_all_iff.mpr (fourier_componentMotion_ae R y u)] with p hp
  exact funext hp

/-- The Cartesian rigid motion preserves the momentum screen in the chart. -/
def screenedMotion (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3) (u : screened) : screened := by
  refine ⟨componentMotion R y u, ?_⟩
  change ∀ᵐ p ∂volume, Screen p (momentumAmp (componentMotion R y u) p)
  filter_upwards [motion_momentum_ae R y u,
    R.symm.measurePreserving.quasiMeasurePreserving.ae u.property] with p hm hu
  rw [hm]
  apply screen_smul
  simpa only [LinearIsometryEquiv.apply_symm_apply] using componentRotation_screen R hu

private theorem mate_momentum_ae (u : ComponentSpace Component) :
    momentumAmp (componentRealMate u) =ᵐ[volume] realMate (momentumAmp u) := by
  have h (i : Component) :
      (fun p => momentumAmp (componentRealMate u) p i) =ᵐ[volume]
        fun p => realMate (momentumAmp u) p i := by
    change (𝓕 (componentRealMate u i) : Spatial) =ᵐ[volume] fun p => conj ((𝓕 (u i) : Spatial) (-p))
    rw [componentRealMate_apply]
    exact fourier_positionConjugation_ae (u i)
  filter_upwards [ae_all_iff.mpr h] with p hp
  exact funext hp

/-- Position conjugation preserves the momentum screen. -/
def screenedMate (u : screened) : screened := by
  refine ⟨componentRealMate u, ?_⟩
  change ∀ᵐ p ∂volume, Screen p (momentumAmp (componentRealMate u) p)
  filter_upwards [mate_momentum_ae u, (mate_valid (momentumAmp_valid u)).2] with p hm hp
  exact hm.symm ▸ hp

private theorem physicalAmp_motion {a : ℝ} (ha : 0 < a)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3) (u : screened) :
    physicalAmp a (screenedMotion R y u) =ᵐ[volume] fun k =>
      translationPhase y ((a / (2 * Real.pi)) • k) •
        (componentRotation R).mulVec (physicalAmp a u (R.symm k)) := by
  let L := a / (2 * Real.pi)
  have hL : L ≠ 0 := by dsimp [L]; positivity
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL).ae
    (motion_momentum_ae R y u)] with k hk
  funext i
  have hm := congrFun hk i
  change (↑(L ^ (3 / 2 : ℝ)) : ℂ) * momentumAmp (componentMotion R y u) (L • k) i = _
  rw [hm]
  simp only [physicalAmp, dilate, Matrix.mulVec, dotProduct, map_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (_ : ℂ) * (_ * (_ * momentumAmp u (L • R.symm k) j)) = _
  dsimp only [L]
  ac_rfl

private theorem physicalAmp_mate {a : ℝ} (ha : 0 < a) (u : screened) :
    physicalAmp a (screenedMate u) =ᵐ[volume] realMate (physicalAmp a u) := by
  let L := a / (2 * Real.pi)
  have hL : L ≠ 0 := by dsimp [L]; positivity
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL).ae
    (mate_momentum_ae u)] with k hk
  funext i
  change (↑(L ^ (3 / 2 : ℝ)) : ℂ) * momentumAmp (componentRealMate u) (L • k) i = _
  rw [congrFun hk i]
  simp only [realMate, physicalAmp, dilate, smul_neg, map_mul, Complex.conj_ofReal, L]

private theorem componentRotation_spinEntry (R : Space3 ≃ₗᵢ[ℝ] Space3) (i j : Component) :
    componentRotation R i j = spinEntry R i j := by
  rcases i with ⟨i₁, i₂⟩ | ⟨⟩ <;> rcases j with ⟨j₁, j₂⟩ | ⟨⟩ <;> try rfl
  simp only [componentRotation, spinEntry, Complex.ofReal_mul]
  rfl

private theorem spinMix_one (R : Space3 ≃ₗᵢ[ℝ] Space3) (w : Spins 1 → ℂ) (σ : Spins 1) :
    spinMix R w σ = (componentRotation R).mulVec (fun j => w (fun _ => j)) (σ 0) := by
  unfold spinMix Matrix.mulVec dotProduct
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) Component)
  intro τ
  rw [spinWeight, Fin.prod_univ_one]
  change spinEntry R (σ 0) (τ 0) * w τ = componentRotation R (σ 0) (τ 0) * w (fun _ => τ 0)
  rw [componentRotation_spinEntry]
  apply congrArg (fun t => spinEntry R (σ 0) (τ 0) * w t)
  funext j
  fin_cases j
  rfl

variable {c : Constants} (x : Realized c)

/-- The position rotation agrees with the original Fock action of any
proper Lorentz transformation fixing the time axis. -/
theorem embed_boost_rest {a : ℝ} (ha : 0 < a) (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (u : screened) :
    embed x ha (screenedMotion (vacancyLorentzRotation A hA).val 0 u) =
      x.F.boost A (embed x ha u) := by
  let R := (vacancyLorentzRotation A hA).val
  apply (sectors x).ext
  intro n
  change x.F.wave n (embed x ha (screenedMotion R 0 u)) =ᵐ[volume]
    x.F.wave n (x.F.boost A (embed x ha u))
  have hBoost := wave_boost_rest x.F A hA n (embed x ha u)
  have hPull := (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving
  by_cases hn : n = 1
  · subst n
    filter_upwards [embed_wave x ha (screenedMotion R 0 u), hBoost,
      hPull.ae (embed_wave x ha u),
      oneMomentum_preserving.quasiMeasurePreserving.ae (physicalAmp_motion ha R 0 u)]
      with k h₁ h₂ h₃ h₄
    funext σ
    rw [h₁, h₂ σ, h₃, spinMix_one, h₄]
    simp only [vacancyShellIsometry_apply, translationPhase, inner_zero_left, mul_zero,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
    rfl
  · filter_upwards [embed_other x ha (screenedMotion R 0 u) hn, hBoost,
      hPull.ae (embed_other x ha u hn)] with k h₁ h₂ h₃
    funext σ
    rw [h₁, h₂ σ, h₃]
    simp [spinMix]

private theorem restLorentz_axis (g : VacancySO3) : (restLorentz g).L (1, 0) = (1, 0) := by
  change (1, spatial g 0) = (1, 0)
  rw [map_zero]

private theorem restLorentz_spatial (g : VacancySO3) :
    (vacancyLorentzRotation (restLorentz g) (restLorentz_axis g)).val = spatial g := by
  apply LinearIsometryEquiv.ext
  intro p
  exact (congrArg Prod.snd (vacancyLorentzRotation_apply _ (restLorentz_axis g) (0, p))).symm

/-- The parametrized original SO(3) action is the Cartesian position rotation. -/
theorem embed_rotation {a : ℝ} (ha : 0 < a) (g : VacancySO3) (u : screened) :
    embed x ha (screenedMotion (spatial g) 0 u) =
      PressureFillingNeutralSpectral.rotation x g (embed x ha u) := by
  simpa only [PressureFillingNeutralSpectral.rotation, restLorentz_spatial] using
    embed_boost_rest x ha _ (restLorentz_axis g) u

/-- The original Fock mate is plain position conjugation on every component. -/
theorem embed_mate {a : ℝ} (ha : 0 < a) (u : screened) :
    embed x ha (screenedMate u) = x.θ.boundary.symmetry.mate (embed x ha u) := by
  apply (sectors x).ext
  intro n
  change x.F.wave n (embed x ha (screenedMate u)) =ᵐ[volume]
    x.F.wave n (x.θ.boundary.symmetry.mate (embed x ha u))
  have hMate := vacancyFock_wave_mate x.F x.θ.boundary.symmetry (embed x ha u) n
  have hNeg : MeasurePreserving (fun k : Shell n => -k) volume volume :=
    volume_preserving_pi (f := fun _ : Fin n => (Neg.neg : Space3 → Space3))
      (fun _ => Measure.measurePreserving_neg volume)
  by_cases hn : n = 1
  · subst n
    filter_upwards [embed_wave x ha (screenedMate u), hMate,
      hNeg.quasiMeasurePreserving.ae (embed_wave x ha u),
      oneMomentum_preserving.quasiMeasurePreserving.ae (physicalAmp_mate ha u)]
      with k h₁ h₂ h₃ h₄
    funext σ
    rw [h₁, h₂, mateSector, h₃, h₄]
    rfl
  · filter_upwards [embed_other x ha (screenedMate u) hn, hMate,
      hNeg.quasiMeasurePreserving.ae (embed_other x ha u hn)] with k h₁ h₂ h₃
    rw [h₁, h₂]
    funext σ
    simp [mateSector, h₃]

private theorem componentRotation_refl :
    componentRotation (LinearIsometryEquiv.refl ℝ Space3) = 1 := by
  ext i j
  rcases i with ⟨i₁, i₂⟩ | ⟨⟩ <;> rcases j with ⟨j₁, j₂⟩ | ⟨⟩
  · by_cases h₁ : i₁ = j₁ <;> by_cases h₂ : i₂ = j₂ <;>
      simp [componentRotation, rotationEntry, axisVector, PiLp.single_apply, Matrix.one_apply, h₁, h₂]
  all_goals simp [componentRotation]

theorem screenedMotion_refl_apply (y : Space3) (u : screened) (i : Component) :
    (screenedMotion (LinearIsometryEquiv.refl ℝ Space3) y u).val i =
      positionMotion (LinearIsometryEquiv.refl ℝ Space3) y (u.val i) := by
  change componentMotion (LinearIsometryEquiv.refl ℝ Space3) y u i = _
  rw [componentMotion_apply, componentRotation_refl]
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem chart_phase {a : ℝ} (ha : 0 < a) (z : Space3) (k : Shell 1) :
    translationPhase (-(c.length / a) • z) ((a / (2 * Real.pi)) • k 0) =
      character c.hbar (0, (-c.length) • z) (freeTotal c.hbar k) := by
  have h₁ : -2 * Real.pi * ⟪-(c.length / a) • z, (a / (2 * Real.pi)) • k 0⟫_ℝ =
      c.length * ⟪z, k 0⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_smul_right]
    field_simp [ha.ne', Real.pi_ne_zero]
  have h₂ : ((0 : ℝ) * (freeTotal c.hbar k).1 -
      ⟪(-c.length) • z, (freeTotal c.hbar k).2⟫_ℝ) / c.hbar =
      c.length * ⟪z, k 0⟫_ℝ := by
    rw [freeTotal_space, Fin.sum_univ_one, real_inner_smul_left, real_inner_smul_right]
    field_simp [c.quantum.ne']
    ring
  rw [translationPhase, character, h₁, h₂, mul_comm]

/-- The translation parameter in comoving distance gives the stated
position shift after dilation to the chart of physical length `a`. -/
theorem embed_translation {a : ℝ} (ha : 0 < a) (z : Space3) (u : screened) :
    embed x ha (screenedMotion (LinearIsometryEquiv.refl ℝ Space3) (-(c.length / a) • z) u) =
      translation x z (embed x ha u) := by
  let R := LinearIsometryEquiv.refl ℝ Space3
  let y := -(c.length / a) • z
  rw [translation_apply]
  apply (sectors x).ext
  intro n
  change x.F.wave n (embed x ha (screenedMotion R y u)) =ᵐ[volume]
    x.F.wave n (x.F.charge.bounded (character c.hbar (0, (-c.length) • z)) (embed x ha u))
  have hTranslation := wave_bounded x (QG.Recognition.charBB c.hbar (0, (-c.length) • z))
    n (embed x ha u)
  by_cases hn : n = 1
  · subst n
    filter_upwards [embed_wave x ha (screenedMotion R y u), embed_wave x ha u, hTranslation,
      oneMomentum_preserving.quasiMeasurePreserving.ae (physicalAmp_motion ha R y u)]
      with k h₁ h₂ h₃ h₄
    rw [h₁, h₃, h₂, h₄]
    funext σ
    simp only [R, componentRotation_refl, Matrix.one_mulVec, y, chart_phase ha, Pi.smul_apply, smul_eq_mul]
    rfl
  · filter_upwards [embed_other x ha (screenedMotion R y u) hn, embed_other x ha u hn,
      hTranslation] with k h₁ h₂ h₃
    rw [h₁, h₃, h₂, Pi.zero_apply, smul_zero]

theorem spatialRead_boost_rest {a : ℝ} (ha : 0 < a) (A : Lorentz)
    (hA : A.L (1, 0) = (1, 0)) (u : screened) (i : Component) :
    spatialRead x a (x.F.boost A (embed x ha u)) i =
      componentMotion (vacancyLorentzRotation A hA).val 0 u i := by
  rw [← embed_boost_rest x ha A hA, spatialRead_embed]
  rfl

theorem spatialRead_rotation {a : ℝ} (ha : 0 < a) (g : VacancySO3) (u : screened)
    (i : Component) :
    spatialRead x a (PressureFillingNeutralSpectral.rotation x g (embed x ha u)) i =
      componentMotion (spatial g) 0 u i := by
  rw [← embed_rotation x ha, spatialRead_embed]
  rfl

theorem spatialRead_mate {a : ℝ} (ha : 0 < a) (u : screened) (i : Component) :
    spatialRead x a (x.θ.boundary.symmetry.mate (embed x ha u)) i = positionConjugation (u.val i) := by
  rw [← embed_mate x ha, spatialRead_embed]
  exact componentRealMate_apply u i

theorem spatialRead_translation {a : ℝ} (ha : 0 < a) (z : Space3) (u : screened)
    (i : Component) :
    spatialRead x a (translation x z (embed x ha u)) i =
      positionMotion (LinearIsometryEquiv.refl ℝ Space3) (-(c.length / a) • z) (u.val i) := by
  rw [← embed_translation x ha, spatialRead_embed, screenedMotion_refl_apply]

end QG.Scalar.Binding.PressureFillingPhysicalMotion
