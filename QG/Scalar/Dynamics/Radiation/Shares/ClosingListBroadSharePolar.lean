import QG.Scalar.Dynamics.Einstein.Rotations.MiddlePolarSum
import QG.Scalar.Dynamics.Radiation.Shares.BroadShareStage
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadShareDyads

/-! The logarithmic dyadic estimate bounds the polar speed at comparable stages. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)
open private normAmp_finset_le from QG.Scalar.Fields.Newton.Cubic.NewtonArcSpeed

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {c : Constants} {N j₀ : ℕ} {W : Windows}

private theorem share_sqrt_log_le {s j : ℝ} (hs : 0 ≤ s) (hj : 0 ≤ j) (hjs : j ≤ 2*s) :
    Real.sqrt (Real.log j) ≤ 16*s^(1/128 : ℝ) := by
  have hTwo : (2 : ℝ)^(1/64 : ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (1/64 : ℝ) ≤ 1))
  have hLog : Real.log j ≤ 128*s^(1/64 : ℝ) := calc
    _ ≤ j^(1/64 : ℝ)/(1/64) := Real.log_le_rpow_div hj (by norm_num)
    _ ≤ (2*s)^(1/64 : ℝ)/(1/64) := div_le_div_of_nonneg_right
      (Real.rpow_le_rpow hj hjs (by norm_num)) (by norm_num)
    _ = (2 : ℝ)^(1/64 : ℝ)*s^(1/64 : ℝ)/(1/64) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hs]
    _ ≤ 2*s^(1/64 : ℝ)/(1/64) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg hs _)) (by norm_num)
    _ = _ := by ring
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) (Real.rpow_nonneg hs _), hLog.trans ?_⟩
  rw [mul_pow, ← Real.rpow_mul_natCast hs,
    show (1/128 : ℝ) * (2 : ℕ) = 1/64 by norm_num]
  exact mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hs _)

private theorem share_polar_dyadic_price {w : SplittingWindows N c} (hw : Scheduled W j₀ w)
    (hW : TrialOnsets W) (p : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ I : Finset ℕ,
      (∀ i ∈ I, L^(98/100 : ℝ) ≤ r (w.d+i) ∧ r (w.d+i) ≤ L^32) →
      (∑ i ∈ I, wickVertexDyadicStageLength (w.J i)^p *
        min (L / idealColourCutRadius w i) (idealColourCutRadius w i / L)) ≤
          η * (W.stage (L^(98/100 : ℝ)) : ℝ)^(1/128 : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), broad_share_stages hW hw,
    broad_share_dyads hw p (show 0 < η/16 by positivity)] with L hL hStage hDyads I hI
  let s := broadShareStage W L
  let d (i : ℕ) := min (L / idealColourCutRadius w i) (idealColourCutRadius w i / L)
  let u (i : ℕ) := wickVertexDyadicStageLength (w.J i)
  let g (i : ℕ) := u i^p / Real.sqrt (Real.log (w.J i)) * (d i)^(1/2 : ℝ)
  have hs : 0 ≤ s := (by norm_num : (0 : ℝ) ≤ 2).trans hStage.1
  have hEach (i : ℕ) (hi : i ∈ I) : u i^p*d i ≤ g i*(16*s^(1/128 : ℝ)) := by
    have hRadius := hI i hi
    have hCompar := hStage.2 i hRadius.1 hRadius.2
    have hj : 2 ≤ w.J i := hStage.1.trans hCompar.1
    have hLog : 0 < Real.log (w.J i) := Real.log_pos (lt_of_lt_of_le (by norm_num) hj)
    have hR : 0 < idealColourCutRadius w i :=
      zero_lt_one.trans_le (idealColourCut_radius_one w i)
    have hL₀ := zero_lt_one.trans_le hL
    have hd : 0 < d i := lt_min (div_pos hL₀ hR) (div_pos hR hL₀)
    have hd₁ : d i ≤ 1 := by
      rcases le_total L (idealColourCutRadius w i) with h | h
      · exact (min_le_left _ _).trans ((div_le_one hR).mpr h)
      · exact (min_le_right _ _).trans ((div_le_one hL₀).mpr h)
    have hu : 0 ≤ u i := zero_le_one.trans (idealColourCut_stage w i).1
    have hg : 0 ≤ g i := mul_nonneg (div_nonneg (pow_nonneg hu _) (Real.sqrt_nonneg _))
      (Real.rpow_nonneg hd.le _)
    calc
      _ ≤ u i^p*(d i)^(1/2 : ℝ) := mul_le_mul_of_nonneg_left
        (by nth_rw 1 [← Real.rpow_one (d i)]
            exact Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num)) (pow_nonneg hu _)
      _ = g i*Real.sqrt (Real.log (w.J i)) := by
        dsimp only [g]
        rw [mul_right_comm, div_mul_cancel₀ _ (Real.sqrt_pos.2 hLog).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (share_sqrt_log_le hs (zero_le_two.trans hj) hCompar.2) hg
  change (∑ i ∈ I, u i^p*d i) ≤ η*s^(1/128 : ℝ)
  calc
    _ ≤ ∑ i ∈ I, g i*(16*s^(1/128 : ℝ)) := Finset.sum_le_sum hEach
    _ = (∑ i ∈ I, g i)*(16*s^(1/128 : ℝ)) := (Finset.sum_mul ..).symm
    _ ≤ (η/16)*(16*s^(1/128 : ℝ)) := mul_le_mul_of_nonneg_right
      (hDyads I fun i hi => (hI i hi).1) (mul_nonneg (by norm_num) (Real.rpow_nonneg hs _))
    _ = _ := by ring

/-- The unprofiled polar velocity has a one-over-128 stage power on the retained radii. -/
theorem broad_share_polar (C : WickVertexCubeFamily N) {w : SplittingWindows N c}
    (hw : Scheduled W j₀ w) (hW : TrialOnsets W) (m : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (I : Finset ℕ),
      (∀ i ∈ I, L^(98/100 : ℝ) ≤ r (w.d+i) ∧ r (w.d+i) ≤ L^32) → ∀ (hL : 1 ≤ L)
      {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
      Amplitude (weightAmp (labelWeight m) f) → Amplitude (weightAmp (labelWeight 2) g) →
      normAmp (weightAmp (labelWeight m) (middlePolarSpeed C w I hL hf hg)) ≤
        (L * (W.stage (L^(98/100 : ℝ)) : ℝ)^(1/128 : ℝ)) *
          normAmp (weightAmp (labelWeight m) f) * normAmp (weightAmp (labelWeight 2) g) := by
  obtain ⟨K, hK, hShell⟩ := middle_polar C w m
  let η := (1 + K)⁻¹
  have hη : 0 < η := by dsimp only [η]; positivity
  have hSmall : K * η ≤ 1 := by
    dsimp only [η]
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  filter_upwards [share_polar_dyadic_price hw hW (125+m) hη] with L hPrice
  intro I hI hL f g hf hg hfW hgW
  let v (i : ℕ) := weightAmp (labelWeight m) (middlePolar C w i hL hf hg)
  let a (i : ℕ) := wickVertexDyadicStageLength (w.J i)^(125+m) *
    min (L/idealColourCutRadius w i) (idealColourCutRadius w i/L)
  let F := normAmp (weightAmp (labelWeight m) f)
  let G := normAmp (weightAmp (labelWeight 2) g)
  let S := (W.stage (L^(98/100 : ℝ)) : ℝ)^(1/128 : ℝ)
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hEach (i : ℕ) : Amplitude (v i) ∧ normAmp (v i) ≤ K*L*F*G*a i := by
    obtain ⟨hi, hvi⟩ := hShell hL i hf hg hfW hgW
    exact ⟨hi, hvi.trans_eq (by dsimp only [a,F,G]; ac_rfl)⟩
  have hSum : weightAmp (labelWeight m) (middlePolarSpeed C w I hL hf hg) = ∑ i ∈ I, v i := by
    funext k
    simp only [v, middlePolarSpeed, weightAmp, Finset.sum_apply, Finset.smul_sum]
  rw [hSum]
  calc
    _ ≤ ∑ i ∈ I, normAmp (v i) := normAmp_finset_le I v (fun i _ => (hEach i).1)
    _ ≤ ∑ i ∈ I, K*L*F*G*a i := Finset.sum_le_sum (fun i _ => (hEach i).2)
    _ = K*L*F*G*(∑ i ∈ I, a i) := (Finset.mul_sum ..).symm
    _ ≤ K*L*F*G*(η*S) := mul_le_mul_of_nonneg_left (hPrice I hI) (by positivity)
    _ = L * (K*η) * S * F * G := by ring
    _ ≤ L * 1 * S * F * G := by gcongr
    _ = _ := by rw [mul_one]

end QG.Scalar.Dynamics.Radiation
