import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerRotorHaar
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyOrbit

/-! Off-diagonal entries of the spherical rotation intertwiner vanish. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Binding QG.Scalar.Binding.MovingSpinOrthogonality QG.Scalar.Microscopic
open private partnerSpinFrame_cover partnerCoverRotation
  partnerCover_no_intertwiner partnerCover_scalar_commutant from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerRotorHaar

set_option autoImplicit false

theorem stationSpherical_schur (H : Harmonics) {l k : ℕ}
    (X : Matrix (Fin (2*l+1)) (Fin (2*k+1)) ℝ)
    (h : ∀ R : QG.Scalar.Binding.VacancyRotation,
      QG.Scalar.Microscopic.partnerAngularRotation H l R.val.symm * X =
        X * QG.Scalar.Microscopic.partnerAngularRotation H k R.val.symm)
    (i : Fin (2*l+1)) (j : Fin (2*k+1)) (hne : l ≠ k ∨ i.val ≠ j.val) :
    X i j = 0 := by
  let Y := X.map Complex.ofRealHom
  have hY (g : SU2) : partnerCoverRotation H l g * Y = Y * partnerCoverRotation H k g := by
    let G := MovingSpinCover.cover g
    let A := partnerAngularSpatial G.val (partnerSpinFrame_cover G).1
    have hDet : LinearMap.det A.toLinearEquiv.toLinearMap = 1 := by
      change LinearMap.det G.val.toEuclideanLin = 1
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,LinearMap.det_toLin,
        (partnerSpinFrame_cover G).2]
    let R : VacancyRotation := ⟨A.symm,by
      have hComp : A.symm.toLinearEquiv.toLinearMap.comp A.toLinearEquiv.toLinearMap =
          LinearMap.id := by
        ext v
        simp
      have hInv := congrArg LinearMap.det hComp
      rwa [LinearMap.det_comp,hDet,mul_one,LinearMap.det_id] at hInv⟩
    have hR : R.val.symm = A := LinearIsometryEquiv.symm_symm A
    have hReal := h R
    rw [hR] at hReal
    change (partnerAngularRotation H l A).map Complex.ofRealHom * Y =
      Y * (partnerAngularRotation H k A).map Complex.ofRealHom
    simpa only [Matrix.map_mul,Y] using
      congrArg (fun M : Matrix (Fin (2*l+1)) (Fin (2*k+1)) ℝ => M.map Complex.ofRealHom) hReal
  have hEntry : Y i j = 0 := by
    by_cases hlk : l = k
    · subst k
      have hij : i ≠ j := fun he => (hne.resolve_left (fun hf => hf rfl)) (congrArg Fin.val he)
      obtain ⟨z,hz⟩ := partnerCover_scalar_commutant H l Y hY
      have he := congrArg (fun M : Matrix (Fin (2*l+1)) (Fin (2*l+1)) ℂ => M i j) hz
      simpa only [Matrix.smul_apply,Matrix.one_apply_ne hij,smul_zero] using he
    · exact congrArg (fun M : Matrix (Fin (2*l+1)) (Fin (2*k+1)) ℂ => M i j)
        (partnerCover_no_intertwiner H hlk Y hY)
  change (X i j : ℂ) = 0 at hEntry
  simpa only [Complex.ofReal_re,Complex.zero_re] using congrArg Complex.re hEntry

end QG.Scalar.Measurements.Stations
