import QG.Scalar.Laboratory.Newton.Shear.NewtonArcDistance
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel
import QG.Scalar.Laboratory.Newton.Shear.NewtonLabelDerivative
import QG.Scalar.Laboratory.Newton.Shear.NewtonRadialDrift
import QG.Scalar.Laboratory.Newton.Shear.NewtonRadialPairing

/-! Energy and infrared bounds along the same signed Newton arc. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The velocity consists of an imaginary radial multiplier and a remainder
with small relative energy and zeroth label norms. -/
def NewtonRadialVelocity (c : Constants) (L : ℝ) (f g : Amp) : Prop :=
  ∃ (v : Amp) (r : Space3 → ℝ),
    (∀ᵐ k ∂volume, g k = v k + (Complex.I * (r k : ℂ)) • f k) ∧
    Amplitude (toEnergy c v) ∧ Amplitude (weightAmp (labelWeight 0) v) ∧
    normAmp (toEnergy c v) ≤ L * normAmp (toEnergy c f) / 4000 ∧
    normAmp (weightAmp (labelWeight 0) v) ≤ L * normAmp (weightAmp (labelWeight 0) f) / 4000

/-- The scaled velocity bounds control energy drift, the zeroth label norm,
and the order-two energy displacement on either signed unit arc. -/
theorem newton_radial_path (c : Constants) {t L ε : ℝ} (ht : |t| ≤ 1) (hL : 0 < L)
    (hε : 0 ≤ ε) (f : ℝ → Amp) (hf : ∀ r, Amplitude (f r))
    (hw : ∀ r, Amplitude (weightAmp (labelWeight 1) (f r)))
    (h : ∀ u ∈ uIcc 0 t, (∀ j, Amplitude (weightAmp (labelWeight j) (f u))) ∧
      ∃ g : Amp, Amplitude g ∧ Amplitude (weightAmp (labelWeight 1) g) ∧
        HasDerivAt (fun r => ampLp (weightAmp (labelWeight 1) (L • f r)))
          (ampLp (weightAmp (labelWeight 1) g)) u ∧
        NewtonRadialVelocity c L (f u) g ∧ X 2 (toEnergy c g) ∧ xNorm 2 (toEnergy c g) ≤ L * ε) :
    ∀ u ∈ uIcc 0 t,
      |L * normAmp (toEnergy c (f u))^2 - L * normAmp (toEnergy c (f 0))^2| ≤
        L * normAmp (toEnergy c (f 0))^2 / 1000 ∧
      normAmp (weightAmp (labelWeight 0) (f u)) ≤ 2 * normAmp (weightAmp (labelWeight 0) (f 0)) ∧
      xNorm 2 (toEnergy c (f u) - toEnergy c (f 0)) ≤ ε := by
  let energy (s : ℝ) := toEnergy c (f s)
  let infrared (s : ℝ) := weightAmp (labelWeight 0) (f s)
  have hLower (s : ℝ) : Amplitude (energy s) ∧ Amplitude (infrared s) :=
    newton_label_lower_amplitudes c (hf s) (hw s)
  let w (k : Space3) := Real.sqrt (c.hbar * ‖k‖)
  have hWeight (a : Amp) : weightAmp w a = toEnergy c a := by
    funext k i
    simp only [w, weightAmp, toEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  have hTest (s : ℝ) (hs : s ∈ uIcc 0 t) :
      (∃ v : Amp, Amplitude v ∧ HasDerivAt (fun r => ampLp (L • energy r)) (ampLp v) s ∧
        |(pairAmp (energy s) v).re| ≤ L * normAmp (energy s)^2 / 4000) ∧
      (∃ v : Amp, Amplitude v ∧ HasDerivAt (fun r => ampLp (L • infrared r)) (ampLp v) s ∧
        |(pairAmp (infrared s) v).re| ≤ L * normAmp (infrared s)^2 / 4000) ∧
      (∃ v : Amp, X 2 v ∧ HasDerivAt (fun r => ampLp (L • energy r)) (ampLp v) s ∧
        xNorm 2 v ≤ L * ε) := by
    obtain ⟨_, g, hg, hgW, hDeriv, ⟨v, r, he, hvE, hvI, hNormE, hNormI⟩, hgE, hgBound⟩ := h s hs
    obtain ⟨_, hdE, hdI⟩ := newton_label_derivative c hf hw hg hgW hDeriv
    obtain ⟨hgAmpE, hgAmpI⟩ := newton_label_lower_amplitudes c hg hgW
    have hPairE : |(pairAmp (energy s) (toEnergy c g)).re| ≤ L * normAmp (energy s)^2 / 4000 := by
      change |(pairAmp (toEnergy c (f s)) (toEnergy c g)).re| ≤ L * normAmp (toEnergy c (f s))^2 / 4000
      rw [← hWeight (f s), ← hWeight g]
      exact newton_radial_pairing_bound w r (by simpa only [hWeight] using (hLower s).1)
        (by simpa only [hWeight] using hgAmpE) (by simpa only [hWeight] using hvE) he
        (by simpa only [hWeight] using hNormE)
    have hPairI := newton_radial_pairing_bound (labelWeight 0) r (hLower s).2 hgAmpI hvI he hNormI
    exact ⟨⟨toEnergy c g, hgAmpE, hdE, hPairE⟩,
      ⟨weightAmp (labelWeight 0) g, hgAmpI, hdI, hPairI⟩,
      ⟨toEnergy c g, hgE, hdE, hgBound⟩⟩
  have hEnergy := newton_radial_drift ht hL energy (fun s _ => (hLower s).1)
    (fun s hs => (hTest s hs).1)
  have hInfrared := newton_radial_drift ht hL infrared (fun s _ => (hLower s).2)
    (fun s hs => (hTest s hs).2.1)
  have hX (s : ℝ) (hs : s ∈ uIcc 0 t) : X (2 * 2) (energy s) :=
    (newton_energy_label c 4 (hf s) ((h s hs).1 5)).1
  have hDistance := newton_arc_distance 2 ht hL hε energy hX (fun s hs => (hTest s hs).2.2)
  exact fun u hu => ⟨(hEnergy u hu).1, (hInfrared u hu).2, hDistance u hu⟩

end QG.Scalar.Laboratory
