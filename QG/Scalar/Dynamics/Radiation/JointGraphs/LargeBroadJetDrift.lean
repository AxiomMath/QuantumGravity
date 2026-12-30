import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadLabelPrice
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadImpulseInput
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadDriftLipschitz

/-! Weighted jet estimates for the exact comoving shear drift. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Einstein
open private response_annular_label_weight from QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- The quadratic drift gives the second-order coefficient on a fixed
annular label and a weighted remainder on a perturbed incident label. -/
theorem broad_jet_drift {c : Constants} (A : Shear c) {L b G : ℕ → ℝ}
    {x : ℕ → Amp} {u : Amp} (hp : ∀ n, 0 < L n) (hG : ∀ n, 1 ≤ G n)
    (hu : Annular u) (hx : MiddleInput (fun n => |b n|) x)
    (hfirst : MiddleInput (fun n => G n*(b n)^2) (fun n => x n - b n • u)) :
    let d := fun n f => responseLargeKickCenterLabel A (hp n) f - f
    MiddleInput G (fun n => d n u) ∧
      MiddleInput (fun n => (b n)^2*((G n)^2*|b n|))
        (fun n => d n (x n) - (b n)^2 • d n u) := by
  intro d
  choose K hK hDrift using kick_drift_weight A
  have huW (m : ℕ) := response_annular_label_weight hu m
  have hD (n m : ℕ) {f : Amp} (hf : Amplitude f)
      (hfW : Amplitude (weightAmp (labelWeight (m+2)) f)) :
      Amplitude (d n f) ∧ Amplitude (weightAmp (labelWeight m) (d n f)) ∧
        normAmp (weightAmp (labelWeight m) (d n f)) ≤
          K m * normAmp (weightAmp (labelWeight (m+2)) f)^2 :=
    hDrift m (hp n) hf hfW
  refine ⟨⟨fun n => (hD n 0 hu.1 (huW 2)).1,
    fun n m => (hD n m hu.1 (huW (m+2))).2.1, ?_⟩, ?_⟩
  · intro m
    let B := K m * normAmp (weightAmp (labelWeight (m+2)) u)^2
    have hB : 0 ≤ B := mul_nonneg (hK m) (sq_nonneg _)
    exact ⟨B, hB, Eventually.of_forall fun n =>
      (hD n m hu.1 (huW (m+2))).2.2.trans (le_mul_of_one_le_right hB (hG n))⟩
  let z (n : ℕ) := b n • u
  have hZ : MiddleInput (fun n => |b n|) z := broad_input_annular hu b
  have hSum := broad_input_add hx hZ
  have hRemainder : MiddleInput (fun n => (b n)^2*((G n)^2*|b n|))
      (fun n => d n (x n) - d n (z n)) := by
    refine ⟨fun n => amplitude_sub (hD n 0 (hx.valid n) (hx.weighted n 2)).1
      (hD n 0 (hZ.valid n) (hZ.weighted n 2)).1, ?_, ?_⟩
    · intro n m
      rw [weightAmp_sub]
      exact amplitude_sub (hD n m (hx.valid n) (hx.weighted n (m+2))).2.1
        (hD n m (hZ.valid n) (hZ.weighted n (m+2))).2.1
    · intro m
      obtain ⟨P, hP, hLip⟩ := broad_drift_lipschitz A m
      obtain ⟨B, hB, hBnd⟩ := hSum.size (m+2)
      obtain ⟨E, hE, hErr⟩ := hfirst.size (m+2)
      refine ⟨P*B*E, by positivity, ?_⟩
      filter_upwards [hBnd, hErr] with n hBnd hErr
      have hG₀ := zero_le_one.trans (hG n)
      have hSquare : G n ≤ (G n)^2 := by
        rw [pow_two]
        exact le_mul_of_one_le_right hG₀ (hG n)
      have hError : normAmp (weightAmp (labelWeight (m+2)) (x n - z n)) ≤
          E * ((G n)^2*(b n)^2) :=
        hErr.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hSquare (sq_nonneg _)) hE)
      calc
        _ ≤ P * normAmp (weightAmp (labelWeight (m+2)) (x n + z n)) *
            normAmp (weightAmp (labelWeight (m+2)) (x n - z n)) :=
          hLip (hp n) (hx.valid n) (hZ.valid n) (hx.weighted n) (hZ.weighted n)
        _ ≤ P * (B*|b n|) * (E*((G n)^2*(b n)^2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hBnd hP) hError (Real.sqrt_nonneg _)
            (by positivity)
        _ = _ := by ring
  exact broad_input_ae hRemainder fun n =>
    EventuallyEq.rfl.sub (broad_drift_smul A (hp n) hu.1 (b n))

end QG.Scalar.Dynamics.Radiation
