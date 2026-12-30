import QG.Scalar.Fields.Newton.Cubic.NewtonCubicLocal
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileSeparation
import QG.Scalar.Fields.Newton.Profiles.NewtonChargeScaling

/-! The active cubic shells have a vanishing scaled price. The charge
label is admissible and its weighted norms are bounded by those of the input. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.RadialDelay QG.Scalar.Dynamics.Radiation
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open private newton_cubic_dyadic_sum from QG.Scalar.Fields.Newton.Cubic.NewtonCubicLocal
open private newtonChargeWeight_abs_le_cap from QG.Scalar.Fields.Newton.Profiles.NewtonChargeScaling
open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

/-- The scaled stage-weighted shell price tends to zero uniformly over
finite subsets of the active shells. -/
theorem newton_cubic_gain {N j₀ : ℕ} {c : Constants} {W : Windows} {w : SplittingWindows N c}
    (hw : Scheduled W j₀ w) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ z (s : Finset ℕ), (∀ i ∈ s, newtonProfileRegion w z L i) →
      (∑ i ∈ s, (L/idealColourCutRadius w i)*(w.J i)^4) ≤ ε := by
  let M := (1 - (1/2:ℝ)^(1/2:ℝ))⁻¹
  have hM : 0 < M := inv_pos.mpr (sub_pos.mpr
    (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)))
  let δ := ε/M
  have hδ := div_pos hε hM
  filter_upwards [newton_profile_separation hw δ⁻¹ zero_lt_one, eventually_gt_atTop (0:ℝ)]
    with L hSep hL z s hs
  have hJ (i : ℕ) : 1 ≤ w.J i := (by norm_num : (1:ℝ) ≤ 3).trans (w.stage i).1
  have hR (i : ℕ) (hi : i ∈ s) : L ≤ idealColourCutRadius w i :=
    (le_mul_of_one_le_right hL.le (one_le_pow₀ (hJ i))).trans (hs i hi).2.1
  calc
    _ ≤ ∑ i ∈ s, δ * (L/idealColourCutRadius w i)^(1/2:ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      let j := w.J i
      let R := idealColourCutRadius w i
      let x := L/R
      have hj : 1 ≤ j := hJ i
      have hj₀ : 0 < j := zero_lt_one.trans_le hj
      have hR₀ : 0 < R := hL.trans_le (hR i hi)
      have hx : 0 ≤ x := div_nonneg hL.le hR₀.le
      have hδj : 1 ≤ δ*j := by
        have h := mul_le_mul_of_nonneg_left (hSep z i (hs i hi)).1 hδ.le
        rwa [mul_inv_cancel₀ hδ.ne'] at h
      have hProduct : x*j^32 ≤ 1 := calc
        _ = (L*j^32)/R := by dsimp only [x]; ring
        _ ≤ 1 := (div_le_one hR₀).mpr (hs i hi).2.1
      have hDecay : Real.sqrt x * j^5 ≤ 1 := by
        apply (sq_le_sq₀ (by positivity) zero_le_one).mp
        calc
          (Real.sqrt x * j^5)^2 = x*j^10 := by
            rw [mul_pow, Real.sq_sqrt hx, ← pow_mul]
          _ ≤ x*j^32 := mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hj (by decide : 10 ≤ 32)) hx
          _ ≤ 1^2 := by simpa only [one_pow] using hProduct
      have hSmall : Real.sqrt x * j^4 ≤ δ := by
        apply le_of_mul_le_mul_right _ hj₀
        calc
          (Real.sqrt x * j^4)*j = Real.sqrt x*j^5 := by ring
          _ ≤ 1 := hDecay
          _ ≤ δ*j := hδj
      change x*j^4 ≤ δ*x^(1/2:ℝ)
      rw [← Real.sqrt_eq_rpow]
      calc
        x*j^4 = (Real.sqrt x)^2*j^4 := by rw [Real.sq_sqrt hx]
        _ = (Real.sqrt x*j^4)*Real.sqrt x := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hSmall (Real.sqrt_nonneg x)
    _ = δ*(∑ i ∈ s, (L/idealColourCutRadius w i)^(1/2:ℝ)) := (Finset.mul_sum ..).symm
    _ ≤ δ*M := mul_le_mul_of_nonneg_left (newton_cubic_dyadic_sum w hL s hR) hδ.le
    _ = ε := div_mul_cancel₀ ε hM.ne'

/-- At the active charge scale the linear Stone label is admissible and
each weighted norm is bounded by the corresponding input norm. -/
theorem newton_cubic_charge_label {c : Constants} {L B t : ℝ} (ht : |L*t| ≤ 1)
    {f : Amp} (hf : Amplitude f) (hw : ∀ m, Amplitude (weightAmp (labelWeight m) f)) :
    let a := Complex.I • weightAmp (newtonChargeWeight c L B t) f
    Amplitude a ∧ ∀ m, Amplitude (weightAmp (labelWeight m) a) ∧
      normAmp (weightAmp (labelWeight m) a) ≤ normAmp (weightAmp (labelWeight m) f) := by
  intro a
  let b := newtonChargeWeight c L B t
  have hb : Measurable b := newtonChargeWeight_measurable c L B t
  have hCap (k : Space3) : |b k| ≤ 1 := calc
    _ ≤ (L*t)^2 := newtonChargeWeight_abs_le_cap c L B t k
    _ = |L*t|^2 := (sq_abs _).symm
    _ ≤ 1^2 := pow_le_pow_left₀ (abs_nonneg _) ht 2
    _ = 1 := one_pow _
  have hWeighted (g : Amp) (hg : Amplitude g) :
      Amplitude (weightAmp b g) ∧ normAmp (weightAmp b g) ≤ normAmp g := by
    have hOne : weightAmp (fun _ => 1) g = g := by
      funext k i
      simp [weightAmp]
    have hValid : Amplitude (weightAmp (fun _ => 1) g) := hOne.symm ▸ hg
    simpa only [hOne, one_mul] using
      weightAmp_budget hg hb hValid zero_le_one fun k => by
        simpa only [abs_one, one_mul] using hCap k
  refine ⟨amplitude_smul Complex.I (hWeighted f hf).1, ?_⟩
  intro m
  let g := weightAmp (labelWeight m) f
  have h := hWeighted g (hw m)
  have hEq : weightAmp (labelWeight m) a = Complex.I • weightAmp b g := by
    funext k i
    simp only [a, b, g, weightAmp, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hEq]
  have ha := amplitude_smul Complex.I h.1
  refine ⟨ha, ?_⟩
  rw [← ampLp_norm ha, ampLp_smul _ h.1, norm_smul, Complex.norm_I, one_mul, ampLp_norm h.1]
  exact h.2

end QG.Scalar.Fields
