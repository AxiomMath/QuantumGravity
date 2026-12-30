import QG.Scalar.Fields.Newton.Profiles.NewtonFarShell
import QG.Scalar.Fields.Newton.Profiles.NewtonFarWeight
import QG.Scalar.Fields.Newton.Profiles.NewtonFreeDeviation
import QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli

/-! The bounded near list in `sp:II:dy:high`. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Spectral
open private window_weight_pair energy_annuli_density_norm from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli

set_option autoImplicit false

private theorem free_center_energy (c : Constants) (f : Amp) (hy : Amplitude (toEnergy c f)) :
    (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖) f)).re = normAmp (toEnergy c f)^2 := by
  rw [window_weight_pair, ← energy_annuli_density_norm _ hy]
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  simp only [toEnergy, weightedAmp, ScalarModel.sq, Pi.smul_apply, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (mul_nonneg c.quantum.le (norm_nonneg k)), Finset.mul_sum]

private theorem far_shell_rate {b C ζ : ℝ} (hb : 0 < b) (hC : 0 ≤ C) (hζ : 0 ≤ ζ) :
    ∀ᶠ L : ℝ in atTop, ∀ e ≥ b, ∀ N : ℝ, 0 ≤ N → N ≤ L^(1/4 : ℝ) →
      ∀ M ≥ (0:ℝ), ζ * (2 * (((L * e / 2)^15)⁻¹) * ((1 + C*N)^16 * M)) ≤ (L^6)⁻¹ * M := by
  let K := ζ * 2 * ((b/2)^15)⁻¹ * (1+C)^16
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop K] with L hL hLarge
  intro e he N hN hN' M hM
  have hL₀ := zero_lt_one.trans_le hL
  have hInv : ((L * e / 2)^15)⁻¹ ≤ ((b/2)^15)⁻¹ * (L^15)⁻¹ := by
    rw [← mul_inv_rev, ← mul_pow, ← mul_div_assoc]
    exact inv_anti₀ (by positivity) (by gcongr)
  have hPow : (1 + C*N)^16 ≤ (1+C)^16 * L^4 := by
    have hBase : 1 + C*N ≤ (1+C) * L^(1/4:ℝ) := by
      rw [add_mul, one_mul]
      exact add_le_add (Real.one_le_rpow hL (by norm_num)) (mul_le_mul_of_nonneg_left hN' hC)
    refine (pow_le_pow_left₀ (by positivity) hBase 16).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (x := L^(1/4:ℝ)), ← Real.rpow_mul hL₀.le]
    norm_num [Real.rpow_natCast]
  calc
    _ ≤ ζ * (2 * (((b/2)^15)⁻¹ * (L^15)⁻¹) * ((1+C)^16 * L^4 * M)) := by gcongr
    _ = K * (L^11)⁻¹ * M := by
      unfold K
      rw [show L^15 = L^4 * L^11 by ring, mul_inv_rev]
      field_simp
    _ ≤ L * (L^11)⁻¹ * M := by gcongr
    _ = (L^10)⁻¹ * M := by
      rw [pow_succ L 10, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hL₀.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (inv_anti₀ (by positivity) (pow_le_pow_right₀ hL (by decide))) hM

set_option maxHeartbeats 1100000 in
/-- One list of at most five physical dyads suffices for every input at
the given centre. The free graph is retained exactly so the same list
can be used to compare the linear and quadratic coefficients of a wait. -/
theorem newton_near_shell {c : Constants} {H : Hilbert} (S : Sectors H)
    {a ζ : ℝ} {C : ℕ → Op H} (D : TrialShellBounds (S.fock c.hbar).energy C a ζ)
    {b : ℝ} (hb : 0 < b) :
    ∃ M ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ l, Amplitude (weightAmp (labelWeight l) f)) → Amplitude (toEnergy c f) →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
      let e := normAmp (toEnergy c f)^2
      b ≤ e → ∃ I : Finset ℕ, I.card ≤ 5 ∧
        (∀ j, j ∈ I ↔ L*e/4 ≤ a * (2:ℝ)^j ∧ a * (2:ℝ)^j ≤ 4*(L*e)) ∧
        ∀ {v z : H.E}, Graph ((S.fock c.hbar).energy.power 16) v z →
          let u := S.scaling L (S.displacement (L • f) v)
          ∃ y, Graph (S.fock c.hbar).energy.operator u y ∧
            ‖y - (L*e) • u‖ ≤ (1 + M * normAmp (weightAmp (labelWeight 2) f)) * ‖z‖ ∧
            ∃ w, Graph D.operator u w ∧ ‖w - (y + ∑ j ∈ I, C j u)‖ ≤ (L^6)⁻¹ * ‖z‖ := by
  obtain ⟨M,hM,hFree⟩ := newton_free_deviation (c := c) S
  obtain ⟨K,hK,hMoment⟩ := newton_free_moment (c := c) S 16
  refine ⟨M,hM,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), far_shell_rate hb hK D.price_nonneg] with L hL hRate
  intro f hf hfW hE h₁₇ e he
  have hL₀ := zero_lt_one.trans_le hL
  have ht := mul_pos hL₀ (hb.trans_le he)
  obtain ⟨I,hCard,hI,hFar⟩ := newton_far_shell D ht
  refine ⟨I,hCard,hI,?_⟩
  intro v z hz u
  obtain ⟨s,hs,hsN⟩ := powerMono (S.energyScale c.quantum).nonnegative
    (by norm_num : (1:ℝ) ≤ 16) hz
  obtain ⟨y,hy,hyN⟩ := hFree hL hf hfW hs
  obtain ⟨k,hk,hkN⟩ := hMoment hL hf hfW (by simpa only [Nat.cast_ofNat] using hz)
  rw [free_center_energy c f hE] at hyN hk
  refine ⟨y,hy,hyN.trans (mul_le_mul_of_nonneg_left hsN
    (add_nonneg zero_le_one (mul_nonneg hM (Real.sqrt_nonneg _)))), y + ∑' j, C j u,?_,?_⟩
  · exact ⟨hy.choose,congrArg (fun b => b + ∑' j, C j u) hy.choose_spec⟩
  rw [add_sub_add_left_eq_sub]
  have hTail := newton_far_weight ht hy hk
  refine (hFar hy).trans ((mul_le_mul_of_nonneg_left hTail D.price_nonneg).trans ?_)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkN (by positivity))
    D.price_nonneg).trans ?_
  exact hRate e he _ (Real.sqrt_nonneg _) h₁₇ _ (norm_nonneg _)

end QG.Scalar.Fields
