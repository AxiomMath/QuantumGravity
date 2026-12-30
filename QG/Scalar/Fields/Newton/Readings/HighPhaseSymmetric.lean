import QG.Scalar.Fields.Newton.Readings.HighPhaseSymmetry

/-! Physical symmetrizer bounds from the directly measured weak Hessian
and its derivative along the chosen base velocity. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory Scattering Geometry.Dirichlet
open private high_phase_norm high_phase_pair from QG.Scalar.Fields.Newton.Readings.HighPhaseSymmetry
open private weakPair_symmetric from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private abbrev E := ↥freeSpace

private local instance {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup

private local instance {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] F) := ContinuousLinearMap.toNormedSpace

/-- Direct weak bounds on the Hessian and its derivative in the actual
base velocity give near-identity and time-variation estimates in physical
amplitude norm. The symmetrizer is symmetric in the physical pairing. -/
theorem high_phase_symmetric {f : E → ℝ} {y u : ℝ → E} {t ε δ : ℝ}
    (hPair : NewtonKernelPair f) (hSmooth : ContDiff ℝ ∞ (newtonGradient f))
    (hy : ∀ s ∈ uIcc 0 t, HasDerivAt y (u s) s)
    (hNear : ∀ s ∈ uIcc 0 t, ∀ v, weakNorm (fderiv ℝ (newtonGradient f) (y s) v) ≤ ε * weakNorm v)
    (hJet : ∀ s ∈ uIcc 0 t, ∀ v,
      weakNorm (iteratedFDeriv ℝ 2 (newtonGradient f) (y s) ![u s, v]) ≤ δ * weakNorm v)
    (hLocal : ∀ s ∈ uIcc 0 t, ∃ M : ℝ, ∀ᶠ q in 𝓝[≠] s, ∀ x : E,
      weakNorm (fderiv ℝ (newtonGradient f) (y q) x) ≤ M * weakNorm x)
    (hS : ∀ s ∈ uIcc 0 t, ∀ x, SmoothEnergy x → SmoothEnergy (highPhaseSymmetrizer f (y s) x)) :
    let S (s : ℝ) := highPhaseSymmetrizer f (y s)
    (∀ s ∈ uIcc 0 t, ∀ x, SmoothEnergy x →
      normAmp (S s x - x) ≤ ε * normAmp x) ∧
    (∀ s ∈ uIcc 0 t, ∀ x z, SmoothEnergy x → SmoothEnergy z →
      (pairAmp (S s x) z).re = (pairAmp x (S s z)).re) ∧
    (∀ s ∈ uIcc 0 t, ∀ z : ℝ → Amp, (∀ q, SmoothEnergy (z q)) →
      let v := vectorField (S s (z s))
      HasDerivAt (fun q => ampLp (z q)) (ampLp v) s →
        ∃ w : Amp, Amplitude w ∧ normAmp w ≤ δ * normAmp (z s) ∧
          HasDerivAt (fun q => ampLp (S q (z q))) (ampLp (S s v) + ampLp w) s) := by
  let S (s : ℝ) := highPhaseSymmetrizer f (y s)
  have hPoint (s : ℝ) (x : Amp) :
      newtonPoint (S s x) = newtonPoint x + fderiv ℝ (newtonGradient f) (y s) (newtonPoint x) :=
    high_phase_lift_point _ _
  have hFirst : fderiv ℝ f = trialWeakPhasePair ∘ newtonGradient f :=
    funext fun p => (hPair p).fderiv
  have hValue : ContDiff ℝ ∞ f := by
    apply contDiff_infty_iff_fderiv.mpr
    refine ⟨fun p => (hPair p).differentiableAt, ?_⟩
    rw [hFirst]
    exact trialWeakPhasePair.contDiff.comp hSmooth
  have hSecond (p v w : E) :
      trialWeakPhasePair (fderiv ℝ (newtonGradient f) p v) w = fderiv ℝ (fderiv ℝ f) p v w := by
    have h := trialWeakPhasePair.hasFDerivAt.comp p
      ((hSmooth.differentiable (by simp) p).hasFDerivAt)
    rw [← hFirst] at h
    rw [h.fderiv]
    rfl
  have hSym (p v w : E) :
      trialWeakPhasePair (fderiv ℝ (newtonGradient f) p v) w =
        trialWeakPhasePair (fderiv ℝ (newtonGradient f) p w) v := by
    rw [hSecond, hSecond]
    exact (contDiff_infty.mp hValue 2).contDiffAt.isSymmSndFDerivAt (by norm_num) v w
  refine ⟨?_, ?_, ?_⟩
  · intro s hs x hx
    change normAmp (S s x - x) ≤ _
    rw [← newton_point_distance (hS s hs x hx 2) (hx 2), hPoint, add_sub_cancel_left,
      ← high_phase_norm (hx 2)]
    exact hNear s hs _
  · intro s hs x z hx hz
    change (pairAmp (S s x) z).re = (pairAmp x (S s z)).re
    apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
    rw [← high_phase_pair (hS s hs x hx 2) (hz 2), ← high_phase_pair (hx 2) (hS s hs z hz 2),
      hPoint, hPoint]
    simp only [map_add, add_apply]
    rw [weakPair_symmetric (newtonPoint x) (fderiv ℝ (newtonGradient f) (y s) (newtonPoint z)),
      hSym]
  · intro s hs z hz v hz'
    let A (q : ℝ) : E →L[ℝ] E := ContinuousLinearMap.id ℝ E + fderiv ℝ (newtonGradient f) (y q)
    let B := fderiv ℝ (fderiv ℝ (newtonGradient f)) (y s) (u s)
    let w := highPhaseLift B (z s)
    have hD : ContDiff ℝ 1 (fderiv ℝ (newtonGradient f)) :=
      (contDiff_infty.mp hSmooth 2).fderiv_right (by norm_num)
    have hAB : HasDerivAt A B s := by
      have h := ((hD.differentiable (by norm_num) (y s)).hasFDerivAt.comp_hasDerivAt s (hy s hs))
      exact h.const_add (ContinuousLinearMap.id ℝ E)
    obtain ⟨M, hM⟩ := hLocal s hs
    have hBound : ∀ᶠ q in 𝓝[≠] s, ∀ x : E, weakNorm (A q x) ≤ (1 + M) * weakNorm x := by
      filter_upwards [hM] with q hq x
      calc
        weakNorm (A q x) = ‖weakHilbert x + weakHilbert (fderiv ℝ (newtonGradient f) (y q) x)‖ := by
          simp only [A, weakNorm, add_apply, ContinuousLinearMap.id_apply, map_add]
        _ ≤ weakNorm x + weakNorm (fderiv ℝ (newtonGradient f) (y q) x) := norm_add_le _ _
        _ ≤ (1 + M) * weakNorm x := by
          rw [add_mul, one_mul]
          exact add_le_add_right (hq x) _
    have hv : X 2 v := newton_vector_smooth (hS s hs (z s) (hz s)) 2
    have hw : X 2 w := high_phase_lift_X B (z s)
    refine ⟨w, (amplitude_norm_of_X hw).1, ?_, ?_⟩
    · rw [← high_phase_norm hw, high_phase_lift_point, ← high_phase_norm (hz s 2)]
      simpa [B, iteratedFDeriv_two_apply] using hJet s hs (newtonPoint (z s))
    · exact high_phase_lift_hasDerivAt hAB hBound (fun q => hz q 2) hv hz'

end QG.Scalar.Fields
