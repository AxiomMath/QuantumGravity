import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRotationAction
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpatial
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceMate
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSign

/-! The spatial subgroup and the two Fock involutions on the original sectors. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open QG.Scalar.Binding (vacancyLorentzRotation vacancyLorentzRotation_apply vacancySpatialRotationMatrix
  vacancyShellIsometry vacancyShellIsometry_apply vacancyShellIsometry_measurePreserving)
open QG.Scalar.Binding.BindingSourceRotation (spinWeight spinMix wave_boost_rest)
open private spatial_coord from QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation
open private spinWeight_scalar_iff from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowRotation
open private spinWeight_conj shell_neg_measurePreserving from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceMate
open private Rotation from QG.Scalar.Fields.Occupation.Frames
open private wickVertexDyadic_restFrame wickVertexDyadic_restFrame_apply wickVertexDyadic_lorentz_ext
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRotationAction
open private countSpatial countSpatial_wave from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpatial

set_option autoImplicit false
set_option maxHeartbeats 850000

theorem rest_frame (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) :
    ∃ g : Rotation, A = wickVertexDyadic_restFrame g := by
  let R := vacancyLorentzRotation A hA
  let g : Rotation := vacancySpatialRotationMatrix R
  refine ⟨g, wickVertexDyadic_lorentz_ext (LinearEquiv.ext fun x => ?_)⟩
  rw [vacancyLorentzRotation_apply A hA, wickVertexDyadic_restFrame_apply]
  apply congrArg (Prod.mk x.1)
  change R.val x.2 = g.val.toEuclideanLin x.2
  rw [← QG.Scalar.Binding.BindingInternalRotation.spatial_rotationMatrix R]
  ext i
  exact spatial_coord g x.2 i

variable {H : Hilbert} (S : Sectors H)

def spatialTranslation (h : ℝ) (y : Space3) : Unitary H H :=
  translations (S.fock h).charge h (0, y)

theorem spatialTranslation_apply (h : ℝ) (y : Space3) (v : H.E) :
    spatialTranslation S h y v = (S.fock h).charge.bounded (character h (0, y)) v := rfl

private theorem spatial_wave {h : ℝ} (hh : h ≠ 0) (y : Space3) (n : ℕ) (v : H.E) :
    ∀ᵐ k ∂volume, S.wave n (spatialTranslation S h y v) k =
      cis (-⟪∑ j, k j, y⟫_ℝ) • S.wave n v k := by
  simpa only [countSpatial, spatialTranslation, neg_neg, inner_neg_right] using
    countSpatial_wave S hh (-y) n v

private theorem sign_wave (h : ℝ) (n : ℕ) (v : H.E) :
    ∀ᵐ k ∂(volume : Measure (Shell n)), ∀ σ,
      S.wave n (S.sign v) k σ = QG.Scalar.Binding.RowSign.weight σ * S.wave n v k σ :=
  QG.Scalar.Binding.RowSign.wave_sign (S.symmetries h) n v

private theorem boost_wave (h : ℝ) (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (n : ℕ) (v : H.E) :
    ∀ᵐ k ∂(volume : Measure (Shell n)), ∀ σ,
      S.wave n (S.boost A v) k σ = spinMix (vacancyLorentzRotation A hA).val
        (S.wave n v (vacancyShellIsometry (vacancyLorentzRotation A hA).val.symm n k)) σ :=
  wave_boost_rest (S.fock h) A hA n v

theorem sign_spatial (h : ℝ) (y : Space3) (v : H.E) :
    S.sign (spatialTranslation S h y v) = spatialTranslation S h y (S.sign v) := by
  apply S.ext
  intro n
  have hT (u : H.E) := S.charge_bounded (hbar := h) (charBB h (0, y)) n u
  have hs (u : H.E) := sign_wave S h n u
  filter_upwards [hT v, hT (S.sign v), hs v, hs (spatialTranslation S h y v)] with k h₁ h₂ h₃ h₄
  funext σ
  change S.wave n (spatialTranslation S h y v) k = _ at h₁
  change S.wave n (spatialTranslation S h y (S.sign v)) k = _ at h₂
  rw [h₄ σ, h₁, h₂, Pi.smul_apply, Pi.smul_apply, h₃ σ]
  simp only [smul_eq_mul]
  ring

private theorem conj_cis (a : ℝ) : conj (cis a) = cis (-a) := by
  simp [cis, ← Complex.exp_conj, mul_neg]

theorem mate_spatial {h : ℝ} (hh : h ≠ 0) (y : Space3) (v : H.E) :
    S.mate (spatialTranslation S h y v) = spatialTranslation S h y (S.mate v) := by
  apply S.ext
  intro n
  filter_upwards [S.wave_mate (spatialTranslation S h y v) n, S.wave_mate v n,
    (shell_neg_measurePreserving n).quasiMeasurePreserving.ae
      (spatial_wave S hh y n v), spatial_wave S hh y n (S.mate v)] with k h₁ h₂ h₃ h₄
  rw [h₁, h₄, h₂]
  funext σ
  change S.wave n (spatialTranslation S h y v) (-k) =
    cis (-⟪∑ j, (-k) j, y⟫_ℝ) • S.wave n v (-k) at h₃
  simp only [mateSector, h₃, Pi.smul_apply, smul_eq_mul, map_mul, conj_cis,
    Pi.neg_apply, Finset.sum_neg_distrib, inner_neg_left, neg_neg]

theorem rotation_spatial {h : ℝ} (hh : h ≠ 0) (A : Lorentz)
    (hA : A.L (1, 0) = (1, 0)) (y : Space3) (v : H.E) :
    S.boost A (spatialTranslation S h y v) =
      spatialTranslation S h ((vacancyLorentzRotation A hA).val y) (S.boost A v) := by
  let R := (vacancyLorentzRotation A hA).val
  apply S.ext
  intro n
  let pull := vacancyShellIsometry R.symm n
  filter_upwards [boost_wave S h A hA n (spatialTranslation S h y v),
    boost_wave S h A hA n v,
    (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving.ae (spatial_wave S hh y n v),
    spatial_wave S hh (R y) n (S.boost A v)] with k hb hv hp ht
  funext σ
  change S.wave n (spatialTranslation S h y v) (pull k) = _ at hp
  rw [hb σ, congrFun ht σ, Pi.smul_apply, hv σ, hp]
  have he : ⟪∑ j, vacancyShellIsometry R.symm n k j, y⟫_ℝ = ⟪∑ j, k j, R y⟫_ℝ := by
    simp only [vacancyShellIsometry_apply, ← map_sum]
    rw [← R.inner_map_map, R.apply_symm_apply]
  simp only [he, spinMix, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem rotation_sign (h : ℝ) (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (v : H.E) :
    S.boost A (S.sign v) = S.sign (S.boost A v) := by
  let R := (vacancyLorentzRotation A hA).val
  apply S.ext
  intro n
  let pull := vacancyShellIsometry R.symm n
  have hs (u : H.E) := sign_wave S h n u
  filter_upwards [boost_wave S h A hA n (S.sign v),
    boost_wave S h A hA n v, hs (S.boost A v),
    (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving.ae (hs v)]
    with k hb hv hs hp
  funext σ
  rw [hb σ, hs σ, hv σ]
  simp only [spinMix, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  change spinWeight R σ τ * S.wave n (S.sign v) (pull k) τ = _
  change ∀ τ, S.wave n (S.sign v) (pull k) τ = _ at hp
  rw [hp τ]
  by_cases hz : spinWeight R σ τ = 0
  · rw [hz, zero_mul, zero_mul, mul_zero]
  · have he : QG.Scalar.Binding.RowSign.weight σ = QG.Scalar.Binding.RowSign.weight τ := Finset.prod_congr rfl fun i _ => by
      simp only [spinWeight_scalar_iff R hz i]
    rw [he]
    ring

theorem rotation_mate (h : ℝ) (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (v : H.E) :
    S.boost A (S.mate v) = S.mate (S.boost A v) := by
  symm
  let R := (vacancyLorentzRotation A hA).val
  apply S.ext
  intro n
  filter_upwards [S.wave_mate (S.boost A v) n,
    (shell_neg_measurePreserving n).quasiMeasurePreserving.ae
      (boost_wave S h A hA n v),
    boost_wave S h A hA n (S.mate v),
    (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving.ae (S.wave_mate v n)]
    with k h₁ h₂ h₃ h₄
  funext σ
  have hneg : vacancyShellIsometry R.symm n (-k) = -vacancyShellIsometry R.symm n k := map_neg _ _
  change ∀ τ, S.wave n (S.boost A v) (-k) τ = _ at h₂
  rw [congrFun h₁ σ, mateSector, h₂ σ, hneg, h₃ σ, h₄]
  simp only [mateSector, spinMix, map_sum, map_mul, spinWeight_conj]

end QG.Scalar.Integration.RegisteredSplitting
