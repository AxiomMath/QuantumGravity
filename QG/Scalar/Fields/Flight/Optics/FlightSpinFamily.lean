import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthSpace

noncomputable section

open Filter MeasureTheory Matrix

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson QG.Scalar.Measurements.Stations

open private rotationInv from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyOrbit
open private partnerHarmonic_zeroRotation from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAngularAssembly
open private pair_sum_right from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalPhysicalReflection

set_option autoImplicit false

/-- Rotation-invariant pairings vanish on every positive-degree angular
family, including families defined only up to almost-everywhere equality. -/
theorem flight_spin_family {a : Amp} (ha : Amplitude a)
    (h : ∀ R : QG.Scalar.Binding.VacancyRotation, ∀ f, Amplitude f →
      pairAmp a (QG.Scalar.Laboratory.facePastRotateAmp R.val f) = pairAmp a f)
    {H : Harmonics} {l : ℕ} (hl : 0 < l) {u : Fin (2*l+1) → Amp}
    (hu : StationAngularFamily H l u) (i : Fin (2*l+1)) :
    pairAmp a (u i) = 0 := by
  let C (k : Fin (2*l+1)) := pairAmp a (u k)
  have hMix (R : QG.Scalar.Binding.VacancyRotation) (k : Fin (2*l+1)) :
      (∑ b, (QG.Scalar.Microscopic.partnerAngularRotation H l R.val.symm k b : ℂ) * C b) = C k := by
    let g (b : Fin (2*l+1)) := QG.Scalar.Microscopic.partnerAngularRotation H l R.val.symm k b • u b
    have hg (b : Fin (2*l+1)) : Amplitude (g b) := by
      simpa only [g, Complex.coe_smul] using
        amplitude_smul (QG.Scalar.Microscopic.partnerAngularRotation H l R.val.symm k b : ℂ) (hu.1 b)
    have hRotate : QG.Scalar.Laboratory.facePastRotateAmp R.val (u k) =ᵐ[volume] ∑ b, g b := by
      simpa only [rotationInv, LinearIsometryEquiv.symm_symm, g] using hu.2 k (rotationInv R)
    have hPair : pairAmp a (∑ b, g b) = C k :=
      (realFrame_pair_congr EventuallyEq.rfl hRotate).symm.trans (h R (u k) (hu.1 k))
    rw [(pair_sum_right Finset.univ ha g hg).2] at hPair
    simpa only [g, C, ← Complex.coe_smul, pair_smul_right] using hPair
  have hReadZero (p : ℂ →ₗ[ℝ] ℝ) : p (C i) = 0 := by
    let X : Matrix (Fin (2*l+1)) (Fin (2*0+1)) ℝ := fun k _ => p (C k)
    have hX (R : QG.Scalar.Binding.VacancyRotation) :
        QG.Scalar.Microscopic.partnerAngularRotation H l R.val.symm * X =
          X * QG.Scalar.Microscopic.partnerAngularRotation H 0 R.val.symm := by
      ext k m
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp only [X, partnerHarmonic_zeroRotation, mul_one]
      change _ = ∑ _ : Fin 1, p (C k)
      rw [Fin.sum_univ_one]
      simpa only [← Complex.real_smul, map_sum, map_smul, smul_eq_mul] using
        congrArg p (hMix R k)
    exact stationSpherical_schur H X hX i 0 (.inl (Nat.ne_of_gt hl))
  exact Complex.ext (hReadZero Complex.reLm) (hReadZero Complex.imLm)

end QG.Scalar.Fields
