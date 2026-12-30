import QG.Scalar.Fields.Newton.Readings.HighPhaseWeak
import QG.Scalar.Fields.Newton.Readings.HighPhaseLift

/-! The near-identity, symmetry and time-variation bounds for the lifted phase symmetrizer. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory Scattering Canonical.BH.RegularFlow Geometry.Dirichlet
open private weakPair_symmetric from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakHilbert weakNorm weakNorm_physical
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000

private abbrev E := ↥freeSpace

private local instance {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup

private local instance {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] F) := ContinuousLinearMap.toNormedSpace

/-- Lift the identity plus the linearized interaction gradient to physical amplitudes. -/
def highPhaseSymmetrizer (f : E → ℝ) (a : E) (x : Amp) : Amp :=
  highPhaseLift (ContinuousLinearMap.id ℝ E + fderiv ℝ (newtonGradient f) a) x

private theorem high_phase_norm {x : Amp} (hx : X 2 x) :
    weakNorm (newtonPoint x) = normAmp x := by
  rw [newton_point_eq hx, weakNorm_physical hx]

private theorem high_phase_pair {x z : Amp} (hx : X 2 x) (hz : X 2 z) :
    trialWeakPhasePair (newtonPoint x) (newtonPoint z) = 2 * (pairAmp x z).re := by
  rw [newton_point_eq hx, newton_point_eq hz, trialWeakPhasePair_physical hx hz]

/-- The three physical bounds needed by `high_tangent_control` follow from the
weak Hessian bounds on the interaction along the strongly differentiable base curve. -/
theorem high_phase_symmetry {f : E → ℝ} {y u : ℝ → E} {t δ : ℝ}
    (hPair : NewtonKernelPair f) (hy : ∀ s ∈ uIcc 0 t, HasDerivAt y (u s) s)
    (hNearJets : ∀ s ∈ uIcc 0 t, ∃ A B : ℝ, NewtonKernelJets 0 (y s) f A B (1 / 4))
    (hJets : ∀ s ∈ uIcc 0 t, ∃ A B C : ℝ, NewtonKernelJets 1 (y s) f A B C ∧ C * ‖u s‖ ≤ δ)
    (hLocal : ∀ s ∈ uIcc 0 t, ∃ M : ℝ, ∀ᶠ q in 𝓝[≠] s, ∀ x : E,
      weakNorm (fderiv ℝ (newtonGradient f) (y q) x) ≤ M * weakNorm x)
    (hS : ∀ s ∈ uIcc 0 t, ∀ x, SmoothEnergy x → SmoothEnergy (highPhaseSymmetrizer f (y s) x)) :
    let S (s : ℝ) := highPhaseSymmetrizer f (y s)
    (∀ s ∈ uIcc 0 t, ∀ x, SmoothEnergy x →
      normAmp (S s x - x) ≤ 1 / 4 * normAmp x) ∧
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
  refine ⟨?_, ?_, ?_⟩
  · intro s hs x hx
    obtain ⟨A, B, hNear⟩ := hNearJets s hs
    have hWeak := newton_weak_jet (n := 1) hPair hNear (by decide) (by decide)
      (fun _ => newtonPoint x) 0 zero_le_one (fun j hj => (hj (Fin.eq_zero j)).elim)
    change normAmp (S s x - x) ≤ _
    rw [← newton_point_distance (hS s hs x hx 2) (hx 2), hPoint, add_sub_cancel_left,
      ← high_phase_norm (hx 2)]
    simpa only [iteratedFDeriv_one_apply, Nat.sub_self, pow_zero, mul_one] using hWeak
  · intro s hs x z hx hz
    obtain ⟨A, B, C, hJet, _⟩ := hJets s hs
    have hSym := (high_phase_weak hPair hJet).2.1 (newtonPoint x) (newtonPoint z)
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
    obtain ⟨P, Q, C, hJet, hPrice⟩ := hJets s hs
    have hD : ContDiff ℝ 1 (fderiv ℝ (newtonGradient f)) :=
      (contDiff_infty.mp hJet.gradient.smooth 2).fderiv_right (by norm_num)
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
      exact ((high_phase_weak hPair hJet).2.2 (u s) (newtonPoint (z s))).trans
        (mul_le_mul_of_nonneg_right hPrice (norm_nonneg _))
    · exact high_phase_lift_hasDerivAt hAB hBound (fun q => hz q 2) hv hz'

end QG.Scalar.Fields
