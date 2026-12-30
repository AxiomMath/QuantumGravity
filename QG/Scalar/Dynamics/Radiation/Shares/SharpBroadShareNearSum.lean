import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadShareDyads
import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadShareNear
import QG.Scalar.Fields.Newton.Cubic.NewtonArcSpeed

/-! Summing the shared logarithmic near-shell comparison. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)
open private normAmp_finset_le from QG.Scalar.Fields.Newton.Cubic.NewtonArcSpeed
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The logarithmic gain persists uniformly over finite sets of near shells. -/
theorem broad_share_near_sum {c : Constants} {N j₀ : ℕ} {W : Windows}
    (C : WickVertexCubeFamily N) {w : SplittingWindows N c} (hw : Scheduled W j₀ w)
    {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) (m : ℕ) {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L) (j : ℕ) (I : Finset ℕ),
      (∀ i ∈ I, L^(98/100:ℝ) ≤ r (w.d+i)) →
      (∀ i ∈ I, c.length * (6 / idealColourCutRadius w i) ≤ (Real.sqrt (r j))⁻¹) →
      ∀ {f : Amp} (hf : Amplitude f) (_hw : ∀ k, Amplitude (weightAmp (labelWeight k) f))
        {b n : ℝ}, 0 < b → 2 ≤ n → (∀ i ∈ I, n ≤ 2*w.J i ∧ w.J i ≤ 2*n) →
        normAmp (weightAmp (labelWeight (m+2)) f) ≤ K*b → K*b ≤ 1 →
        (∀ i ∈ I, (w.J i)^(1/64:ℝ) *
          newtonProfileCentre c L (r j) ((w.J i)^32 / idealColourCutRadius w i) f < δ^2/4) →
        let k := newtonColourLogFactor δ a n (b^2)
        normAmp (weightAmp (labelWeight m)
          ((∑ i ∈ I, broadNearDirection C w δ a j hL hf i) -
            (k^2) • middleSpeed C w I hL hf)) ≤ L*ε*b^2 := by
  obtain ⟨D, hD, near⟩ := broad_share_near C w hδ ha m hK
  obtain ⟨_, _, velocityValid⟩ := broad_velocity_weight C w
  let η := ε/(1+D)
  have hη : 0 < η := by dsimp [η]; positivity
  have hSize : D*η ≤ ε :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hη.le).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  filter_upwards [broad_share_dyads hw (128+m) hη] with L hDyads
  intro hL j I hRadius hMeeting f hf hWeighted b n hb hn hStages hNorm hSmall hPlateau k
  let u (i : ℕ) := weightAmp (labelWeight m)
    (broadNearDirection C w δ a j hL hf i - (k^2) • newtonCubicVelocity C w i hL hf)
  let s (i : ℕ) : ℝ :=
    let R := idealColourCutRadius w i
    wickVertexDyadicStageLength (w.J i)^(128+m) / Real.sqrt (Real.log (w.J i)) *
      (min (L/R) (R/L))^(1/2:ℝ)
  have hu (i : ℕ) : Amplitude (u i) := by
    dsimp only [u]
    rw [weightAmp_sub, weightAmp_real_smul]
    exact amplitude_sub ((opening_near_valid C w δ a j hL hf hWeighted i).2.2 m)
      (line_valid (velocityValid hL i m hf).2.1 _)
  have hSum : weightAmp (labelWeight m)
      ((∑ i ∈ I, broadNearDirection C w δ a j hL hf i) -
        (k^2) • middleSpeed C w I hL hf) = ∑ i ∈ I, u i := by
    rw [middleSpeed, Finset.smul_sum, ← Finset.sum_sub_distrib]
    funext x
    simp only [u, weightAmp, Finset.sum_apply, Finset.smul_sum]
  rw [hSum]
  calc
    _ ≤ ∑ i ∈ I, normAmp (u i) := normAmp_finset_le I u (fun i _ => hu i)
    _ ≤ ∑ i ∈ I, L*(D*s i)*b^2 := Finset.sum_le_sum fun i hi =>
      near hL j i (hMeeting i hi) hf hWeighted hb hn (hStages i hi).1 (hStages i hi).2
        hNorm hSmall (hPlateau i hi)
    _ = L*(D*(∑ i ∈ I, s i))*b^2 := by rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    _ ≤ L*ε*b^2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (hDyads I hRadius) hD).trans hSize)
      (zero_le_one.trans hL)) (sq_nonneg _)

end QG.Scalar.Dynamics.Radiation
