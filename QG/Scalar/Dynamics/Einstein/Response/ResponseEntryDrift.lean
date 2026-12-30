import QG.Scalar.Dynamics.Einstein.Response.ResponseEntry
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseUndo
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadDriftLipschitz
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadLabelPrice

/-! Weighted drift bounds for the physical shear on an entry jet. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation
open Canonical.RadialDelay (Windows)
open private normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false

/-- The physical shear drift has the quadratic coefficient evaluated on
the fixed linear label, with a cubic error in every fixed weight. -/
theorem response_weighted_drift {c : Constants} {L b G : ℕ → ℝ}
    {x : ℕ → Amp} {u : Amp} (A : Shear c) (hs : SmallSignal L b)
    (hCost : ∀ n, 1 ≤ G n) (hx : BroadEntry c L b x)
    (hu : Amplitude u ∧ ∀ m, Amplitude (weightAmp (labelWeight m) u))
    (hFirst : MiddleInput (fun n => G n * (b n)^2) (fun n => x n - b n • u)) :
    BroadEntry c L b (fun n => scaleKickCentre A (L n) (x n)) ∧
      MiddleInput G (fun n => broadFreeDrift A (L n) u) ∧
      MiddleInput (fun n => (b n)^2 * ((G n)^2 * |b n|))
        (fun n => scaleKickCentre A (L n) (x n) - x n - (b n)^2 • broadFreeDrift A (L n) u) := by
  let l (n : ℕ) := max 1 (L n)
  have hp (n : ℕ) : 0 < l n := zero_lt_one.trans_le (le_max_left ..)
  let d (n : ℕ) (f : Amp) := responseLargeKickCenterLabel A (hp n) f - f
  have hScale : L =ᶠ[atTop] l :=
    (hs.1.eventually_ge_atTop 1).mono fun _ hn => (max_eq_right hn).symm
  have hEntry := response_shear_entry A hs.1 (hs.2.mono_right nhdsWithin_le_nhds) hx
  choose K hK hDrift using kick_drift_weight A
  have hU (n m : ℕ) := hDrift m (hp n) hu.1 (hu.2 (m+2))
  have hCoefficient : MiddleInput G (fun n => broadFreeDrift A (L n) u) := by
    refine ⟨fun n => (hU n 0).1, fun n m => (hU n m).2.1, fun m => ?_⟩
    let C := K m * normAmp (weightAmp (labelWeight (m+2)) u)^2
    have hC : 0 ≤ C := mul_nonneg (hK m) (sq_nonneg _)
    exact ⟨C, hC, Eventually.of_forall fun n =>
      (hU n m).2.2.trans (le_mul_of_one_le_right hC (hCost n))⟩
  have hLinear : MiddleInput (fun (_ : ℕ) => 1) (fun _ => u) :=
    ⟨fun _ => hu.1, fun _ => hu.2, fun m =>
      ⟨normAmp (weightAmp (labelWeight m) u), Real.sqrt_nonneg _,
        Eventually.of_forall fun _ => by simp only [mul_one, le_refl]⟩⟩
  have hScaled : MiddleInput (fun n => |b n|) (fun n => b n • u) := by
    simpa only [mul_one] using broad_input_smul hLinear b
  have hSum := broad_input_add hx.input hScaled
  have hActual := broad_input_sub hEntry.input hx.input
  have hQuadratic := broad_input_smul hCoefficient (fun n => (b n)^2)
  refine ⟨hEntry, hCoefficient, ⟨fun n => amplitude_sub (hActual.valid n) (hQuadratic.valid n), ?_, ?_⟩⟩
  · intro n m
    rw [weightAmp_sub]
    exact amplitude_sub (hActual.weighted n m) (hQuadratic.weighted n m)
  · intro m
    obtain ⟨P, hP, hLip⟩ := broad_drift_lipschitz A m
    obtain ⟨B, hB, hBound⟩ := hSum.size (m+2)
    obtain ⟨E, hE, hError⟩ := hFirst.size (m+2)
    refine ⟨P*B*E, by positivity, ?_⟩
    filter_upwards [hScale, hBound, hError] with n hScale hSum hFirst
    have hClipped : scaleKickCentre A (L n) (x n) - x n = d n (x n) := by
      rw [hScale, scaleKickCentre, dite_eq_left (hp n)]
    have he : d n (x n) - (b n)^2 • broadFreeDrift A (L n) u =ᵐ[volume]
        d n (x n) - d n (b n • u) :=
      EventuallyEq.rfl.sub (broad_drift_smul A (hp n) hu.1 (b n)).symm
    have hWeight : weightAmp (labelWeight m) (d n (x n) - (b n)^2 • broadFreeDrift A (L n) u)
        =ᵐ[volume] weightAmp (labelWeight m) (d n (x n) - d n (b n • u)) :=
      he.mono fun _ hk => by simp only [weightAmp, hk]
    have hG := hCost n
    have hSquare : G n ≤ (G n)^2 := by
      rw [pow_two]
      exact le_mul_of_one_le_right (zero_le_one.trans hG) hG
    have hFirst' : normAmp (weightAmp (labelWeight (m+2)) (x n - b n • u)) ≤
        E * ((G n)^2*(b n)^2) :=
      hFirst.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hSquare (sq_nonneg _)) hE)
    rw [hClipped, normAmp_congr hWeight]
    calc
      _ ≤ P * normAmp (weightAmp (labelWeight (m+2)) (x n + b n • u)) *
          normAmp (weightAmp (labelWeight (m+2)) (x n - b n • u)) :=
        hLip (hp n) (hx.input.valid n) (hScaled.valid n)
          (hx.input.weighted n) (hScaled.weighted n)
      _ ≤ P * (B*|b n|) * (E*((G n)^2*(b n)^2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hSum hP) hFirst' (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring

theorem ResponseEntryJet.drift {c : Constants} {W : Windows} {L b : ℕ → ℝ}
    {x v : ℕ → Amp} {u : Amp} (h : ResponseEntryJet c W L b x u v)
    (A : Shear c) (hs : SmallSignal L b)
    (hsmall : Tendsto (fun n => (b n)^2 * (1 + (W.stage ((L n)^5) : ℝ))) atTop (𝓝 0)) :
    BroadEntry c L b (fun n => scaleKickCentre A (L n) (x n)) ∧
      MiddleInput (broadJetCost W L) (fun n => broadFreeDrift A (L n) u) ∧
      MiddleInput (fun n => (b n)^2 * ((broadJetCost W L n)^2 * |b n|))
        (fun n => scaleKickCentre A (L n) (x n) - x n - (b n)^2 • broadFreeDrift A (L n) u) :=
  response_weighted_drift A hs (broad_jet_cost W L) h.entry h.linear (h.first hsmall)

end QG.Scalar.Fields
