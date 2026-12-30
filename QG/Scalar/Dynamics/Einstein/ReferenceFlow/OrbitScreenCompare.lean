import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitScreenRestore
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitScreenRotate

/-! Physical tangent comparison on a signed segment. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields QG.Spectral
open QG.Scalar.Geometry (AmpCore amplitudeSpace amplitudePoint)
open private high_differential_prefix from QG.Scalar.Fields.Newton.Readings.HighTangentControl
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

local notation "J[" c "]" => completedSectors.jointEnergy (Constants.hbar c) 1
local notation "EndJ[" c "]" => Module.End ℂ (movingEnergyCore J[c])
local notation "Auto" => Unitary completedHilbert completedHilbert

/-- The ordinary (X_1) residual along a smooth comparison column controls
the physical tangent at the endpoint of the same signed segment. -/
theorem orbit_screen_compare {c : Constants} {t : ℝ} {A : ℝ → EndJ[c]} {V : Auto}
    (H : HighScreenFlow c t A V) {S : ℝ → Amp → Amp}
    (hS : ∀ s ∈ uIcc 0 t, ∀ x, SmoothEnergy x → SmoothEnergy (S s x))
    (hEq : ∀ s ∈ uIcc 0 t, ∀ x, ∀ hx : AmpCore c x, QG.Scalar.Laboratory.newtonSignedLabel c (S s x) =ᵐ[volume]
      H.rate s • QG.Scalar.Laboratory.newtonSignedLabel c x + H.R s ⟨toAmp c x, hx.2⟩)
    {δ : ℝ} (hδ : 0 ≤ δ) (hClock : 4 * |t| * δ ≤ 1)
    (hNear : ∀ s ∈ uIcc 0 t, ∀ x, SmoothEnergy x →
      normAmp (S s x - x) ≤ 1 / 4 * normAmp x)
    (hSym : ∀ s ∈ uIcc 0 t, ∀ x y, SmoothEnergy x → SmoothEnergy y →
      (pairAmp (S s x) y).re = (pairAmp x (S s y)).re)
    (hChange : ∀ s ∈ uIcc 0 t, ∀ z : ℝ → Amp, (∀ q, SmoothEnergy (z q)) →
      let v := vectorField (S s (z s))
      HasDerivAt (fun q => ampLp (z q)) (ampLp v) s →
        ∃ w : Amp, Amplitude w ∧ normAmp w ≤ δ * normAmp (z s) ∧
          HasDerivAt (fun q => ampLp (S q (z q))) (ampLp (S s v) + ampLp w) s)
    {z D : ℝ → Amp} (hz : ∀ q, Amplitude (toAmp c (z q)))
    (hzEnergy : ∀ s ∈ uIcc 0 t, SmoothEnergy (z s))
    (hzAmp : ∀ s ∈ uIcc 0 t, SmoothEnergy (toAmp c (z s)))
    (hD : ∀ s ∈ uIcc 0 t, X 1 (D s))
    (hDeriv : ∀ s ∈ uIcc 0 t, HasDerivAt (fun q => ampLp (toAmp c (z q)))
      (ampLp ((-1/c.hbar : ℝ) • QG.Scalar.Laboratory.newtonSignedLabel c (D s))) s)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hResidual : ∀ s ∈ uIcc 0 t, xNorm 1 (D s - S s (z s)) ≤ ε) :
    normAmp (H.tangent.direct (toAmp c (z 0)) - toAmp c (z t)) ≤
      |t| * 2^2 * (|-1/c.hbar| * Real.sqrt c.hbar * ε) := by
  obtain ⟨K, M, hM, hBound, hCont, hK, hSkew, hPaths⟩ := H.equation
  have hPrefix (r : ℝ) (hr : r ∈ uIcc 0 t) (U : amplitudeSpace ≃L[ℝ] amplitudeSpace)
      (hU : ∀ u, ∃ v : ℝ → amplitudeSpace, v 0 = u ∧ v r = U u ∧
        ∀ s ∈ uIcc 0 r, HasDerivAt v (K s (v s)) s) :
      ‖U.toContinuousLinearMap‖ ≤ 2 := by
    have hSub := uIcc_subset_uIcc_left hr
    have hAbs : |r| ≤ |t| := by
      rcases mem_uIcc.mp hr with ⟨hr₀, hrt⟩ | ⟨htr, hr₀⟩
      · exact (abs_of_nonneg hr₀).le.trans (hrt.trans (le_abs_self _))
      · exact (abs_of_nonpos hr₀).le.trans ((neg_le_neg htr).trans (neg_le_abs _))
    have hClock' : 4 * |r| * δ ≤ 1 := le_trans (by gcongr) hClock
    exact high_energy_endpoint c (fun s hs => H.derivative s (hSub hs))
      (high_differential_prefix H.differential hr) (fun s hs => hK s (hSub hs))
      (fun s hs => hS s (hSub hs)) (fun s hs => hEq s (hSub hs)) hδ hClock'
      (fun s hs => hNear s (hSub hs)) (fun s hs => hSym s (hSub hs))
      (fun s hs => hChange s (hSub hs)) (fun s hs => hSkew s (hSub hs)) hU
  apply orbit_screen_restore H hM hBound hCont hSkew hPaths hPrefix hz
    (by positivity : 0 ≤ |-1/c.hbar| * Real.sqrt c.hbar * ε)
  intro _ s hs
  have hLabel : QG.Scalar.Laboratory.newtonSignedLabel c (z s) =ᵐ[volume]
      QG.Scalar.Laboratory.newtonSignedLabel c (toEnergy c (toAmp c (z s))) := by
    filter_upwards [(toEnergy_toAmp c (z s)).symm] with k hk
    simp only [QG.Scalar.Laboratory.newtonSignedLabel, toEnergy, weightedAmp, Pi.smul_apply, hk]
  have hW := (hEq s hs (z s) ⟨hzEnergy s hs, hz s⟩).trans
    ((hLabel.const_smul (H.rate s)).add EventuallyEq.rfl)
  obtain ⟨v, hv, hError⟩ := orbit_screen_rotate c (H.derivative s hs) (hK s hs)
    hz (hzAmp s hs) (hD s hs) (hS s hs (z s) (hzEnergy s hs) 1) (hDeriv s hs) hW
  exact ⟨v, hv, hError.trans (mul_le_mul_of_nonneg_left (hResidual s hs) (by positivity))⟩

end QG.Scalar.Dynamics.Einstein
