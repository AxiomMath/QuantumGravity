import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelPair
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalStability

/-! Scalar variations along the localized phase give the physical gradient pairing. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson QG.Scalar.Laboratory Scattering Geometry.Dirichlet
open QG.Canonical.SmallBranch (coordinates_congr)
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false

theorem broad_thin_pair {c : Constants} {H : ↥freeSpace → ℝ} (hH : NewtonKernelPair H)
    {F : Amp → ℝ}
    (hF : ∀ {f : Amp}, Amplitude f → ∀ h : X 2 (toEnergy c f),
      H (trialStrongPoint h) = normAmp (toEnergy c f)^2 + F f)
    {y u : Amp} (hy : SmoothEnergy y) (hu : X 2 u)
    (hg : newtonPoint u = newtonGradient H (newtonPoint y))
    {V : Set Space3} {D : ℝ} :
    let f := toAmp c y
    let v := vectorField (V.indicator (toEnergy c f))
    X 2 v →
    ∀ {g : ℝ → Amp}, g 0 = f →
      (∀ t, Amplitude (g t) ∧ X 2 (toEnergy c (g t)) ∧ ∀ k i, ‖g t k i‖ = ‖f k i‖) →
      HasDerivAt (fun t => newtonPoint (toEnergy c (g t))) (newtonPoint v) 0 →
      (∃ p : ℝ, HasDerivAt (fun t => F (g t)) p 0 ∧ |p| ≤ D) →
        |2 * (pairAmp u (vectorField (V.indicator y))).re| ≤ D := by
  intro f v hv g hZero hCurve hd hP
  obtain ⟨p, hp, hBound⟩ := hP
  have hNorm (t : ℝ) : normAmp (toEnergy c (g t)) = normAmp (toEnergy c f) := by
    simp only [normAmp, pairAmp, Complex.conj_mul', toEnergy, weightedAmp, Pi.smul_apply,
      norm_smul, (hCurve t).2.2]
  have hEnergy : (fun t => H (newtonPoint (toEnergy c (g t)))) =
      fun t => normAmp (toEnergy c f)^2 + F (g t) := by
    funext t
    rw [newton_point_eq (hCurve t).2.1, hF (hCurve t).1, hNorm t]
  have hEnergyAE : toEnergy c f =ᵐ[volume] y := toEnergy_toAmp c y
  have hOrigin : newtonPoint (toEnergy c (g 0)) = newtonPoint y := by
    have hAE : toEnergy c (g 0) =ᵐ[volume] y := hZero ▸ hEnergyAE
    unfold newtonPoint
    rw [coordinates_congr (hCurve 0).2.1 (hy 2) hAE]
  have hVariation := (hH (newtonPoint (toEnergy c (g 0)))).comp_hasDerivAt 0 hd
  change HasDerivAt (fun t => H (newtonPoint (toEnergy c (g t))))
    (trialWeakPhasePair (newtonGradient H (newtonPoint (toEnergy c (g 0)))) (newtonPoint v)) 0
    at hVariation
  rw [hEnergy, hOrigin, ← hg, newton_point_eq hu, newton_point_eq hv,
    trialWeakPhasePair_physical hu hv] at hVariation
  have hSlope := hVariation.unique (hp.const_add (normAmp (toEnergy c f)^2))
  have hVelocity : v =ᵐ[volume] vectorField (V.indicator y) :=
    hEnergyAE.mono fun k hk => by
      funext i
      by_cases hMem : k ∈ V <;> simp [v, vectorField, hMem, hk]
  rw [← realFrame_pair_congr EventuallyEq.rfl hVelocity, hSlope]
  exact hBound

end QG.Scalar.Dynamics.Radiation
