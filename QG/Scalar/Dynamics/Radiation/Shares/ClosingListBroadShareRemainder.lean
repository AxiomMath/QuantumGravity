import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadSharePolar
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadArcIntegral
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleSpeedPrice

/-! The signed arc estimate with a scaled frozen speed and a derivative error. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)
open private middle_speed_polar_sub middle_norm_of_ae
  from QG.Scalar.Dynamics.Einstein.Rotations.MiddleSpeedPrice
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The error of the frozen-speed line is bounded by the derivative error
and the change in the scaled middle speed along the arc. -/
theorem broad_share_remainder {c : Constants} {N j₀ : ℕ} {W : Windows}
    (C : WickVertexCubeFamily N) {w : SplittingWindows N c}
    (hw : Scheduled W j₀ w) (hW : TrialOnsets W) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ (hl : 1 ≤ l) (I : Finset ℕ)
      (_hI : ∀ i ∈ I, l^(98/100 : ℝ) ≤ r (w.d+i) ∧ r (w.d+i) ≤ l^32)
      {D e ε k : ℝ}, 0 ≤ D → 0 ≤ e → 0 ≤ ε → 0 ≤ k →
      ∀ (f : ℝ → Amp) (hf : ∀ t, Amplitude (f t))
        (_hfW : ∀ t k, Amplitude (weightAmp (labelWeight k) (f t)))
        {x : Amp} (hx : Amplitude x) (_hxW : ∀ k, Amplitude (weightAmp (labelWeight k) x)),
        (∀ t ∈ Icc (-1 : ℝ) 1, normAmp (weightAmp (labelWeight m) (f t + x)) ≤ D ∧
          normAmp (weightAmp (labelWeight 2) (f t - x)) ≤ e ∧
          ∃ v : Amp, Amplitude (weightAmp (labelWeight m) v) ∧
            HasDerivAt (fun u => ampLp (weightAmp (labelWeight m) (l • f u)))
              (ampLp (weightAmp (labelWeight m) v)) t ∧
            normAmp (weightAmp (labelWeight m) (v - k • middleSpeed C w I hl (hf t))) ≤ l*ε) →
        ∀ t ∈ Icc (-1 : ℝ) 1,
          normAmp (weightAmp (labelWeight m) (f t - f 0 - (t/l) • (k • middleSpeed C w I hl hx))) ≤
            ε + (k * (broadShareStage W l)^(1/128 : ℝ)) * D * e := by
  filter_upwards [broad_share_polar C hw hW m] with l hPolar
  intro hl I hI D e ε k hD he hε hk f hf hfW x hx hxW h
  let A := (broadShareStage W l)^(1/128 : ℝ)
  let u₀ := middleSpeed C w I hl hx
  have hl₀ := zero_lt_one.trans_le hl
  have hA : 0 ≤ A := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hu₀ : Amplitude (weightAmp (labelWeight m) u₀) := (middle_support C w I hl hx).2.1 m
  have hFrozen : Amplitude (weightAmp (labelWeight m) (k • u₀)) := by
    rw [weightAmp_real_smul]
    exact line_valid hu₀ k
  refine broad_arc_integral m hl₀ (show 0 ≤ ε + (k*A)*D*e by positivity) f
    hFrozen (fun t => hfW t m) ?_
  intro t ht
  obtain ⟨hSum, hDiff, v, hv, hDeriv, hError⟩ := h t ht
  refine ⟨v, hv, hDeriv, ?_⟩
  let u := middleSpeed C w I hl (hf t)
  have hu : Amplitude (weightAmp (labelWeight m) u) := (middle_support C w I hl (hf t)).2.1 m
  have hp := amplitude_add (hf t) hx
  have hq := amplitude_sub (hf t) hx
  have hpW : Amplitude (weightAmp (labelWeight m) (f t + x)) := by
    rw [weighted_amp_add]
    exact amplitude_add (hfW t m) (hxW m)
  have hqW : Amplitude (weightAmp (labelWeight 2) (f t - x)) := by
    rw [weightAmp_sub]
    exact amplitude_sub (hfW t 2) (hxW 2)
  have hSpeed : normAmp (weightAmp (labelWeight m) (u - u₀)) ≤ l*A*D*e := by
    rw [← middle_norm_of_ae m (middle_speed_polar_sub C w I hl (hf t) hx hp hq rfl rfl)]
    calc
      _ ≤ l*A*normAmp (weightAmp (labelWeight m) (f t + x)) *
          normAmp (weightAmp (labelWeight 2) (f t - x)) := hPolar I hI hl hp hq hpW hqW
      _ ≤ l*A*D*e := mul_le_mul (mul_le_mul_of_nonneg_left hSum (mul_nonneg hl₀.le hA))
        hDiff (Real.sqrt_nonneg _) (by positivity)
  have hValidErr : Amplitude (weightAmp (labelWeight m) (v - k • u)) := by
    rw [weightAmp_sub, weightAmp_real_smul]
    exact amplitude_sub hv (line_valid hu k)
  have hValidDiff : Amplitude (weightAmp (labelWeight m) (u - u₀)) := by
    rw [weightAmp_sub]
    exact amplitude_sub hu hu₀
  have hSplit : v - k • u₀ = (v - k • u) + k • (u - u₀) := by
    rw [smul_sub]
    abel
  rw [hSplit, weighted_amp_add, weightAmp_real_smul]
  calc
    _ ≤ normAmp (weightAmp (labelWeight m) (v - k • u)) +
        normAmp (k • weightAmp (labelWeight m) (u - u₀)) :=
      normAmp_add_bound hValidErr (line_valid hValidDiff k)
    _ = normAmp (weightAmp (labelWeight m) (v - k • u)) +
        k * normAmp (weightAmp (labelWeight m) (u - u₀)) := by
      rw [normAmp_real_smul k hValidDiff, abs_of_nonneg hk]
    _ ≤ l*ε + k*(l*A*D*e) := add_le_add hError (mul_le_mul_of_nonneg_left hSpeed hk)
    _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
