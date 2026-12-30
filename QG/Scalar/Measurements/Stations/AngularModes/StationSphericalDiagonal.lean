import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalSchur
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAngularAssembly
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalPhysicalReflection

/-! The spherical intertwining and reflection identities select one odd mode. -/

noncomputable section

open Matrix QG.ScalarModel QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

open private partnerAngularRotation_inverse from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAngularAssembly

set_option autoImplicit false

theorem stationSpherical_diagonal (H : Harmonics) (F : ModeIndex → ModeIndex → ℝ)
    (h : ∀ (i j : ModeIndex), j.type = .odd → ∀ R : QG.Scalar.Binding.VacancyRotation,
      (∑ k, QG.Scalar.Microscopic.partnerAngularRotation H i.degree R.val.symm i.component k *
        F {i with component := k} j) =
      ∑ l, QG.Scalar.Microscopic.partnerAngularRotation H j.degree R.val j.component l *
        F i {j with component := l})
    (hn : ∀ (i j : ModeIndex), j.type = .odd →
      QG.Scalar.Evaporation.TerminalPhysicalReflection.angularParity i * F i j =
        -((-1 : ℝ)^j.degree) * F i j)
    (i j : ModeIndex) (hj : j.type = .odd) (hne : i ≠ j) : F i j = 0 := by
  by_cases hOff : i.degree ≠ j.degree ∨ i.component.val ≠ j.component.val
  · let X : Matrix (Fin (2*i.degree+1)) (Fin (2*j.degree+1)) ℝ :=
      fun k l => F {i with component := k} {j with component := l}
    have hX (R : QG.Scalar.Binding.VacancyRotation) :
        QG.Scalar.Microscopic.partnerAngularRotation H i.degree R.val.symm * X =
          X * QG.Scalar.Microscopic.partnerAngularRotation H j.degree R.val.symm := by
      ext k l
      rw [partnerAngularRotation_inverse H j.degree R.val, Matrix.mul_apply, Matrix.mul_apply]
      simp only [Matrix.transpose_apply, X]
      exact (h {i with component := k} {j with component := l} hj R).trans
        (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
    exact stationSpherical_schur H X hX i.component j.component hOff
  · push Not at hOff
    obtain ⟨hDegree, hComponent⟩ := hOff
    have hType : i.type ≠ .odd := by
      intro hi
      apply hne
      have hSpecies := hi.trans hj.symm
      rcases i with ⟨s, d, k, hk⟩
      rcases j with ⟨t, e, l, hl⟩
      dsimp only at hSpecies hDegree hComponent
      subst t
      subst e
      have hkl : k = l := Fin.ext hComponent
      subst l
      rfl
    have hParity := hn i j hj
    rw [QG.Scalar.Evaporation.TerminalPhysicalReflection.angularParity, ite_eq_right hType, hDegree] at hParity
    have hProduct : (-1 : ℝ) ^ j.degree * F i j = 0 := by linarith only [hParity]
    exact (mul_eq_zero.mp hProduct).resolve_left (pow_ne_zero _ (by norm_num))

end QG.Scalar.Measurements.Stations
