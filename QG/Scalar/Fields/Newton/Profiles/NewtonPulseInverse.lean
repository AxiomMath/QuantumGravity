import QG.Scalar.Fields.Newton.Profiles.NewtonBandTail
import QG.Scalar.Fields.Newton.Profiles.NewtonBandScaling
import QG.Boson.JointFlight
import QG.Canonical.RadialDelay

/-! Sixth inverse free-energy control for a scaled displacement. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Canonical.RadialDelay
open private Sectors.energy_bounded_wave from QG.Boson.JointFlight

set_option autoImplicit false

/-- A positive lower margin for the displaced energy gives a uniform
inverse sixth-power bound on the scaled vector. -/
theorem newton_pulse_inverse {H : Hilbert} (c : Constants) (S : Sectors H)
    {b : ℝ} (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
      2 * b ≤ (pairAmp f (weightAmp (legEnergy c) f)).re →
      normAmp (weightAmp (labelWeight 17) f) ≤ L ^ (1 / 4 : ℝ) →
      ∀ {v z : H.E}, Graph ((S.fock c.hbar).energy.power 16) v z →
      let u := S.scaling L (S.displacement (L • f) v)
      ∃ y, Graph ((S.fock c.hbar).energy.mult fun e => (((1 + e)^6)⁻¹ : ℝ)) u y ∧
        ‖y‖ ≤ (L^5)⁻¹ * ‖z‖ := by
  have hMass : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  let κ := c.mass⁻¹
  have hκ : 0 ≤ κ := inv_nonneg.mpr hMass.le
  obtain ⟨C, hC, hTail⟩ := newton_band_tail (c := c) S hκ 16
  let K := (b^16)⁻¹ * (κ + C)^16
  let M := ((b * c.mass)^6)⁻¹
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (K + M)] with L hL hLarge
  intro f hf hfW ha hN v z hz u
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  let A := (S.fock c.hbar).energy
  let u₀ := S.displacement (L • f) v
  let a := (pairAmp f (weightAmp (legEnergy c) f)).re
  let D := Icc (L^2 * (a - b)) (L^2 * (a + b))
  have hD : MeasurableSet D := measurableSet_Icc
  have hw : Measurable (legEnergy c) := (measurable_const.mul measurable_norm).div_const _
  have hWeight (k : Space3) : |legEnergy c k| ≤ κ * (c.hbar * ‖k‖) := by
    change |c.hbar * ‖k‖ / c.mass| ≤ _
    rw [abs_of_nonneg (div_nonneg (mul_nonneg c.quantum.le (norm_nonneg _)) hMass.le)]
    exact (div_eq_mul_inv _ _).trans (mul_comm _ _) |>.le
  have hwL : Measurable (fun k : Space3 => legEnergy c (L • k)) := hw.comp (by fun_prop)
  let W := sharpAdditiveObservable (fun k => legEnergy c (L • k)) hwL
  let q := (W.spectral S).P D u
  have hBandScaling : q =
      S.scaling L (((sharpAdditiveObservable (legEnergy c) hw).spectral S).P D u₀) :=
    newton_band_scaling S hw hLpos hD u₀
  let r := L ^ (1 / 4 : ℝ)
  let N := normAmp (weightAmp (labelWeight 17) f)
  have hTailScaled : ‖u - q‖ ≤ ((L * b)^16)⁻¹ * ((κ + C * N)^16 * ‖z‖) := by
    rw [hBandScaling]
    change ‖S.scaling L u₀ -
      S.scaling L (((sharpAdditiveObservable (legEnergy c) hw).spectral S).P D u₀)‖ ≤ _
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    exact hTail hw hWeight hL hf hfW hz b hb
  have hr : 1 ≤ r := Real.one_le_rpow hL (by norm_num)
  have hrPow : r^16 = L^4 := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
    norm_num [Real.rpow_natCast]
  have hBase : κ + C * N ≤ (κ + C) * r := by
    have hκr : κ ≤ κ * r := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hr hκ
    rw [add_mul]
    exact add_le_add hκr (mul_le_mul_of_nonneg_left hN hC)
  have hCoeff :
      ((L * b)^16)⁻¹ * (((κ + C) * r)^16 * ‖z‖) = K * (L^12)⁻¹ * ‖z‖ := by
    dsimp only [K]
    rw [mul_pow (κ + C) r, hrPow, show (L * b)^16 = b^16 * (L^4 * L^12) by ring,
      mul_inv_rev, mul_inv_rev]
    calc
      _ = (b^16)⁻¹ * (κ + C)^16 * (L^12)⁻¹ * ((L^4)⁻¹ * L^4) * ‖z‖ := by ring
      _ = _ := by rw [inv_mul_cancel₀ (pow_pos hLpos 4).ne', mul_one]
  have hTailBound : ‖u - q‖ ≤ K * (L^6)⁻¹ * ‖z‖ := by
    calc
      _ ≤ ((L * b)^16)⁻¹ * ((κ + C * N)^16 * ‖z‖) := hTailScaled
      _ ≤ ((L * b)^16)⁻¹ * (((κ + C) * r)^16 * ‖z‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (add_nonneg hκ (mul_nonneg hC (Real.sqrt_nonneg _))) hBase 16)
          (norm_nonneg _)) (by positivity)
      _ = K * (L^12)⁻¹ * ‖z‖ := hCoeff
      _ ≤ K * (L^6)⁻¹ * ‖z‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (inv_anti₀ (pow_pos hLpos 6) (pow_le_pow_right₀ hL (by decide))) (by positivity))
        (norm_nonneg _)
  let d := L * (b * c.mass)
  have hd : 0 < d := mul_pos hLpos (mul_pos hb hMass)
  have hValue (n : ℕ) (k : Shell n) :
      W.value n k = (L * (freeTotal c.hbar k).1) / c.mass := by
    change (∑ j, legEnergy c (L • k j)) = _
    rw [freeTotal_time, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [legEnergy, norm_smul, Real.norm_of_nonneg hLpos.le]
    ring
  have hSupport (n : ℕ) :
      ∀ᵐ k ∂volume, S.wave n q k ≠ 0 → d ≤ (freeTotal c.hbar k).1 := by
    filter_upwards [W.spectral_event S D hD n u] with k hk
    intro hNonzero
    have hInside : W.value n k ∈ D := by
      by_contra hOutside
      exact hNonzero (hk.trans (ite_eq_right hOutside))
    have ha' : 2 * b ≤ a := ha
    have hLow : L^2 * b ≤ W.value n k :=
      (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg L)).trans hInside.1
    rw [hValue n k] at hLow
    apply le_of_mul_le_mul_left _ hLpos
    simpa only [d, pow_two, mul_assoc] using (le_div_iff₀ hMass).mp hLow
  have hqFix : A.P (Ici d) q = q := by
    rw [← boundedInd A measurableSet_Ici]
    apply S.ext
    intro n
    filter_upwards [Sectors.energy_bounded_wave S (h := c.hbar)
      (indBB (measurableSet_Ici (a := d))) n q, hSupport n] with k hk hkv
    rw [hk]
    by_cases h : (freeTotal c.hbar k).1 ∈ Ici d
    · simp only [ind, indicator_of_mem h, Pi.one_apply, one_smul]
    · have hzero : S.wave n q k = 0 := by
        by_contra hNonzero
        exact h (hkv hNonzero)
      rw [hzero, smul_zero]
  have hqLaw : ∀ᵐ e ∂A.law q, d ≤ e := by
    rw [← hqFix, projLaw A measurableSet_Ici]
    exact ae_restrict_mem measurableSet_Ici
  have hA : A.nonnegative := (freeOrbit (S.fock c.hbar) c.quantum).positive
  have hqNorm : ‖q‖ ≤ ‖z‖ := calc
    _ ≤ ‖u‖ := (fromSpectral (W.spectral S)).toEvents.contract hD u
    _ = ‖v‖ := by simp only [u, LinearIsometryEquiv.norm_map]
    _ ≤ ‖z‖ := powerExpansive hA (by norm_num) hz
  let g (e : ℝ) : ℂ := (((1 + e)^6)⁻¹ : ℝ)
  have hg : Measurable g := by unfold g; fun_prop
  have hGraph {p : H.E} {s : ℝ} (hs : 0 ≤ s) (hp : ∀ᵐ e ∂A.law p, s ≤ e) :
      ∃ y, Graph (A.mult g) p y ∧ ‖y‖ ≤ ((1 + s)^6)⁻¹ * ‖p‖ := by
    refine graphOfDomination hg bbOne.1 (graphOne A p) (by positivity) ?_
    filter_upwards [hp] with e he
    have he' : 0 ≤ 1 + e := by linarith
    simp only [g, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg he' 6)),
      Pi.one_apply, norm_one, mul_one]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 6)
  obtain ⟨yLo, hyLo, hLo⟩ := hGraph (s := 0) le_rfl (positiveAE hA (u - q))
  obtain ⟨yHi, hyHi, hHi⟩ := hGraph hd.le hqLaw
  have hyLoN : ‖yLo‖ ≤ K * (L^6)⁻¹ * ‖z‖ := by
    have hLo' : ‖yLo‖ ≤ ‖u - q‖ := by
      simpa only [add_zero, one_pow, inv_one, one_mul] using hLo
    exact hLo'.trans hTailBound
  have hHiCoeff : ((1 + d)^6)⁻¹ ≤ M * (L^6)⁻¹ := by
    calc
      _ ≤ (d^6)⁻¹ := inv_anti₀ (pow_pos hd 6)
        (pow_le_pow_left₀ hd.le (le_add_of_nonneg_left zero_le_one) 6)
      _ = _ := by rw [show d = L * (b * c.mass) from rfl, mul_pow, mul_inv_rev]
  have hyHiN : ‖yHi‖ ≤ M * (L^6)⁻¹ * ‖z‖ :=
    hHi.trans (mul_le_mul hHiCoeff hqNorm (norm_nonneg _) (by positivity))
  refine ⟨yLo + yHi, ?_, ?_⟩
  · have hSum : Graph (A.mult g) (u - q + q) (yLo + yHi) :=
      graphMem.mpr ((A.mult g).graph.add_mem (graphMem.mp hyLo) (graphMem.mp hyHi))
    simpa only [sub_add_cancel] using hSum
  · calc
      _ ≤ ‖yLo‖ + ‖yHi‖ := norm_add_le _ _
      _ ≤ K * (L^6)⁻¹ * ‖z‖ + M * (L^6)⁻¹ * ‖z‖ := add_le_add hyLoN hyHiN
      _ = (K + M) * (L^6)⁻¹ * ‖z‖ := by ring
      _ ≤ L * (L^6)⁻¹ * ‖z‖ := by gcongr
      _ = _ := by
        rw [show L^6 = L * L^5 by ring, mul_inv_rev]
        calc
          _ = (L * L⁻¹) * (L^5)⁻¹ * ‖z‖ := by ring
          _ = _ := by rw [mul_inv_cancel₀ hLpos.ne', one_mul]

end QG.Scalar.Fields
