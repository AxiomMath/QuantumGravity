import QG.Scalar.Integration.LocalTests.RegisteredHitProduct

/-! The one-particle position vector of a physical amplitude. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate FourierTransform InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson QG.Scalar.Integration.RegisteredNearby

set_option autoImplicit false

private def hitMomentumLeg (f : Amp) (s : Component) : Lp ℂ 2 (volume : Measure Space3) :=
  if hf : Amplitude f then (hf.1 s).toLp (fun k => f k s) else 0

private theorem hitMomentumLeg_ae {f : Amp} (hf : Amplitude f) (s : Component) :
    ⇑(hitMomentumLeg f s) =ᵐ[volume] fun k => f k s := by
  rw [hitMomentumLeg, dite_eq_left hf]
  exact (hf.1 s).coeFn_toLp

/-- The componentwise inverse Fourier transform on the one-particle L² space. -/
def newtonHitPosition (f : Amp) : HitLeg :=
  WithLp.toLp 2 fun s => 𝓕⁻ (hitMomentumLeg f s)

theorem newtonHitPosition_inner {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ⟪newtonHitPosition f, newtonHitPosition g⟫_ℂ = pairAmp f g := by
  rw [PiLp.inner_apply, pairAmp, integral_finsetSum]
  · refine Finset.sum_congr rfl fun s _ => ?_
    change ⟪(Lp.fourierTransformₗᵢ Space3 ℂ).symm (hitMomentumLeg f s),
      (Lp.fourierTransformₗᵢ Space3 ℂ).symm (hitMomentumLeg g s)⟫_ℂ = _
    rw [LinearIsometryEquiv.inner_map_map, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hitMomentumLeg_ae hf s, hitMomentumLeg_ae hg s] with k hkf hkg
    simp only [RCLike.inner_apply', hkf, hkg]
  · intro s _
    exact (hf.1 s).star.integrable_mul (hg.1 s)

theorem newtonHitPosition_add {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    newtonHitPosition (f + g) = newtonHitPosition f + newtonHitPosition g := by
  apply PiLp.ext
  intro s
  change (Lp.fourierTransformₗᵢ Space3 ℂ).symm (hitMomentumLeg (f + g) s) =
    (Lp.fourierTransformₗᵢ Space3 ℂ).symm (hitMomentumLeg f s) +
      (Lp.fourierTransformₗᵢ Space3 ℂ).symm (hitMomentumLeg g s)
  rw [← map_add]
  congr 1
  apply Lp.ext
  filter_upwards [hitMomentumLeg_ae (amplitude_add hf hg) s, hitMomentumLeg_ae hf s,
    hitMomentumLeg_ae hg s, Lp.coeFn_add (hitMomentumLeg f s) (hitMomentumLeg g s)]
    with k hSum hF hG hAdd
  rw [hSum, hAdd]
  exact congrArg₂ (· + ·) hF.symm hG.symm

theorem newtonHitPosition_smul (z : ℂ) {f : Amp} (hf : Amplitude f) :
    newtonHitPosition (z • f) = z • newtonHitPosition f := by
  apply PiLp.ext
  intro s
  change (Lp.fourierTransformₗᵢ Space3 ℂ).symm (hitMomentumLeg (z • f) s) =
    z • (Lp.fourierTransformₗᵢ Space3 ℂ).symm (hitMomentumLeg f s)
  rw [← map_smul]
  congr 1
  apply Lp.ext
  filter_upwards [hitMomentumLeg_ae (amplitude_smul z hf) s, hitMomentumLeg_ae hf s,
    Lp.coeFn_smul z (hitMomentumLeg f s)] with k hScale hF hSmul
  rw [hScale, hSmul]
  exact congrArg (z • ·) hF.symm

theorem newtonHitPosition_orthonormal {d : ℕ} (e : Fin d → Amp)
    (he : ∀ i, Amplitude (e i)) (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0) :
    Orthonormal ℂ (fun i => newtonHitPosition (e i)) :=
  orthonormal_iff_ite.mpr fun i j => (newtonHitPosition_inner (he i) (he j)).trans (ho i j)

end QG.Scalar.Laboratory
