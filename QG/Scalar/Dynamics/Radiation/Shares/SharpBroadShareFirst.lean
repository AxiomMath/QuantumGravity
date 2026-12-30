import QG.Scalar.Dynamics.Radiation.Shares.BroadShareArc
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadShareRemainder

/-! The first order-two weighted drift of an opening arc with a shared profile. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)
open private middle_speed_zero middle_norm_of_ae from QG.Scalar.Dynamics.Einstein.Rotations.MiddleSpeedPrice

set_option autoImplicit false
set_option synthInstance.maxSize 4096

theorem broad_share_first {c : Constants} {N j₀ : ℕ} {W : Windows} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {δ a A : ℝ} {j : ℕ → ℕ} {z : Bool} {L b : ℕ → ℝ}
    {x : ℕ → Amp} {f : ℕ → ℝ → Amp} (h : OpeningArc C w δ a j z L x f)
    (hw : Scheduled W j₀ w) (hW : TrialOnsets W) (hδ : 0 < δ) (ha : 0 < a)
    (hs : SmallSignal L b) (hA : 0 < A) (hTop : ∀ᶠ n in atTop, r (j n) ≤ A*L n)
    (hm : ∀ᶠ n in atTop, r (j n)^(2/3:ℝ) ≤ (L n)^(98/100:ℝ))
    (hx : BroadEntry c L b x) :
    ∃ K ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc (-1:ℝ) 1,
      normAmp (weightAmp (labelWeight 2) (f n t - f n 0)) ≤
        K * (broadShareCost W δ a L b n * (b n)^2) := by
  obtain ⟨B, hB, hSize⟩ := hx.input.size 2
  let K := 1+(2*B)^2
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  filter_upwards [broad_share_arc h hw hW hδ ha hs hA hTop hm hx 2 one_pos,
    hs.1.eventually (broad_share_remainder C hw hW 2), h.growth 2, hSize]
    with n ⟨hl, hArc⟩ hRemainder hGrowth hSize
  let I := broadJetIndices w.d z (L n)
  let q := broadShare W δ a (L n) (b n)
  let S := (broadShareStage W (L n))^(1/128:ℝ)
  let M := (2*B)*|b n|
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hq : 0 ≤ q := (broad_share_unit W δ a (L n) (b n)).1
  have hS : 0 ≤ S := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hBand (i : ℕ) (hi : i ∈ I) :
      (L n)^(98/100:ℝ) ≤ r (w.d+i) ∧ r (w.d+i) ≤ (L n)^32 :=
    ((broad_jet_indices w.d z hl i).mp hi).2
  have hZeroW (m : ℕ) : Amplitude (weightAmp (labelWeight m) (0 : Amp)) := by
    have hZero : weightAmp (labelWeight m) (0 : Amp) = 0 := by
      funext k
      exact smul_zero _
    rw [hZero]
    exact zero_amplitude
  have hNorm (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      normAmp (weightAmp (labelWeight 2) (f n t)) ≤ M :=
    (hGrowth t ht).trans (by
      dsimp only [M]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hSize (by norm_num))
  have hBound := hRemainder hl I hBand (D := M) (e := M) (ε := (b n)^2) (k := q)
    hM hM (sq_nonneg _) hq (f n) (h.valid n) (h.weighted n) zero_amplitude hZeroW
    (fun t ht => by
      refine ⟨?_, ?_, ?_⟩
      · simpa only [add_zero] using hNorm t ht
      · simpa only [sub_zero] using hNorm t ht
      · simpa only [one_mul] using hArc t ht)
  intro t ht
  have hAe : f n t - f n 0 - (t/L n) • (q • middleSpeed C w I hl zero_amplitude)
      =ᵐ[volume] f n t - f n 0 := by
    filter_upwards [middle_speed_zero C w I hl] with k hk
    simp only [Pi.sub_apply, Pi.smul_apply, hk, Pi.zero_apply, smul_zero, sub_zero]
  rw [← middle_norm_of_ae 2 hAe]
  calc
    _ ≤ (b n)^2 + (q*S)*M*M := hBound t ht
    _ = (b n)^2 + (q*S)*(2*B)^2*|b n|^2 := by dsimp only [M]; ring
    _ = (1+(q*S)*(2*B)^2)*(b n)^2 := by rw [sq_abs]; ring
    _ ≤ (K*(1+q*S))*(b n)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      dsimp only [K]
      nlinarith only [mul_nonneg hq hS, sq_nonneg (2*B)]
    _ = _ := by change _ = K*((1+q*S)*(b n)^2); ring

end QG.Scalar.Dynamics.Radiation
