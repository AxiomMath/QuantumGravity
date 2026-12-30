import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseWickContact
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel

/-! To extract a quadratic shell on a laboratory energy cap D/r,
translate by a label of size √D and work at the dilation r/D. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private amp_real_smul from QG.Scalar.Fields.Operators.Continuity
open private normAmp_smul_eq from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget

variable {H : Hilbert} {c : Constants} {S : Sectors H}

private theorem contact_small_label (c : Constants) (m : ℕ) {D : ℝ} (hD : 1 ≤ D)
    {g : Amp} (hg : Amplitude g) (hCap : ∀ k, g k ≠ 0 → ‖k‖ ≤ 6/D)
    (hSize : normAmp g ≤ 2 * Real.sqrt D) :
    Amplitude (weightAmp (softConcentrationWeight c m) g) ∧
      normAmp (weightAmp (softConcentrationWeight c m) g) ≤
        2 * 7^m * Real.sqrt (c.hbar * 6) := by
  let K := (7:ℝ)^m * Real.sqrt (c.hbar*6/D)
  let f := (K : ℂ) • g
  have hD₀ := zero_lt_one.trans_le hD
  have hK : 0 ≤ K := by unfold K; positivity
  have hf : Amplitude f := amplitude_smul _ hg
  have hNorm (k : Space3) (i : Component) :
      ‖weightAmp (softConcentrationWeight c m) g k i‖ ≤ ‖f k i‖ := by
    by_cases hk : g k = 0
    · simp [weightAmp,hk]
    have hk' := hCap _ hk
    have h₁ : ‖k‖ ≤ 6 := hk'.trans (div_le_self (by norm_num) hD)
    have h₂ : c.hbar * ‖k‖ ≤ c.hbar*6/D := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hk' c.quantum.le
    have hWeight : softConcentrationWeight c m k ≤ K := by
      unfold softConcentrationWeight K
      gcongr
      linarith
    simp only [f,weightAmp,Pi.smul_apply,norm_smul,Complex.norm_real,
      Real.norm_of_nonneg hK,Real.norm_of_nonneg (by
        unfold softConcentrationWeight; positivity : 0 ≤ softConcentrationWeight c m k)]
    exact mul_le_mul_of_nonneg_right hWeight (norm_nonneg _)
  have hw : Amplitude (weightAmp (softConcentrationWeight c m) g) := by
    refine ⟨fun i => (hf.1 i).mono ?_ (ae_of_all _ fun k => hNorm k i),?_⟩
    · have hm : Measurable (softConcentrationWeight c m) := by
        unfold softConcentrationWeight; fun_prop
      exact hm.complex_ofReal.aestronglyMeasurable.mul (hg.1 i).aestronglyMeasurable
    · filter_upwards [hg.2] with k hk using screen_smul (softConcentrationWeight c m k : ℂ) hk
  refine ⟨hw,(normAmp_le_of_component_le hw hf hNorm).trans ?_⟩
  rw [show normAmp f = _ from normAmp_smul_eq hg (K:ℂ), Complex.norm_real,Real.norm_of_nonneg hK]
  refine (mul_le_mul_of_nonneg_left hSize hK).trans_eq ?_
  unfold K
  rw [Real.sqrt_div (by positivity [c.quantum])]
  field_simp

private theorem contact_scaled_label (c : Constants) {r D t : ℝ} (hr : 0 < r) (hD : 1 ≤ D)
    {X : Amp} (hX : Amplitude X) (hSupp : ∀ k, X k ≠ 0 → ‖k‖ ≤ 6/r)
    (ht : |t| * normAmp X ≤ 2 * Real.sqrt D) :
    let g := dilate (r/D)⁻¹ (t • X)
    Amplitude g ∧
      (pairAmp g (weightAmp (fun k => c.hbar*‖k‖) g)).re ≤ (2*Real.sqrt (c.hbar*6))^2 ∧
      Amplitude (weightAmp (softConcentrationWeight c 4) g) ∧
      normAmp (weightAmp (softConcentrationWeight c 4) g) ≤ 2 * 7^4 * Real.sqrt (c.hbar*6) := by
  intro g
  have hD₀ := zero_lt_one.trans_le hD
  have hl : 0 < (r/D)⁻¹ := by positivity
  have hg := dilate_valid hl (line_valid hX t)
  have hNorm : normAmp g ≤ 2 * Real.sqrt D := by
    have he : normAmp g = normAmp (t • X) := by simp only [g,normAmp,dilate_pair hl]
    rwa [he,amp_real_smul,normAmp_smul_eq hX,Complex.norm_real,Real.norm_eq_abs]
  have hCap (k : Space3) (hk : g k ≠ 0) : ‖k‖ ≤ 6/D := by
    have hXk : X ((r/D)⁻¹ • k) ≠ 0 := by
      intro h
      apply hk
      funext i
      simp only [g,dilate,Pi.smul_apply,h,Pi.zero_apply,smul_zero,mul_zero]
    have hK := hSupp _ hXk
    rw [norm_smul,Real.norm_of_nonneg hl.le, inv_mul_le_iff₀ (by positivity)] at hK
    exact hK.trans_eq (by field_simp)
  obtain ⟨hw,hwN⟩ := contact_small_label c 0 hD hg hCap hNorm
  refine ⟨hg,?_, contact_small_label c 4 hD hg hCap hNorm⟩
  let W := weightAmp (softConcentrationWeight c 0) g
  have he : pairAmp g (weightAmp (fun k => c.hbar*‖k‖) g) = pairAmp W W := by
    apply integral_congr_ae
    filter_upwards with k
    apply Finset.sum_congr rfl
    intro i _
    simp only [W,weightAmp,softConcentrationWeight,pow_zero,one_mul,Pi.smul_apply,smul_eq_mul,
      map_mul, Complex.conj_ofReal]
    rw [mul_mul_mul_comm _ _ _ (g k i), ← pow_two, ← Complex.ofReal_pow,
      Real.sq_sqrt (mul_nonneg c.quantum.le (norm_nonneg _))]
    ring
  rw [he,pair_norm_sq hw,← Complex.ofReal_pow,Complex.ofReal_re]
  rw [pow_zero,mul_one] at hwN
  exact pow_le_pow_left₀ (show 0 ≤ normAmp W from Real.sqrt_nonneg _) hwN _

/-- Displace within a fixed multiple of the original radius with all
constants independent of r, D and the chosen real translation parameter. -/
theorem contact_displaced_ball (S : Sectors H) (c : Constants) :
    ∃ K ≥ (0:ℝ), ∀ {r D t : ℝ}, 0 < r → 1 ≤ D →
      ∀ {X : Amp}, Amplitude X → (∀ k, X k ≠ 0 → ‖k‖ ≤ 6/r) →
      |t| * normAmp X ≤ 2 * Real.sqrt D →
      ∀ {v : H.E}, (S.fock c.hbar).energy.P (Iic (D/r)) v = v →
      (S.fock (r/D*c.hbar)).energy.graphBound 2 (S.displacement (t • X) v) (K*‖v‖) := by
  let A := Real.sqrt (c.hbar*6)
  let R := 2 + (2*A)^2 + (2*7^4*A)^2
  have hR : 2 ≤ R := by unfold R; linarith [sq_nonneg (2*A),sq_nonneg (2*7^4*A)]
  have hR₁ : 1 ≤ R := by linarith
  obtain ⟨K,hK,hDis⟩ := softBall_displacement (c := c) S 2
  have hK₀ := zero_le_one.trans hK
  refine ⟨K*R^2,by positivity,?_⟩
  intro r D t hr hD X hX hSupp ht v hv
  let l := r/D
  have hl : 0 < l := div_pos hr (zero_lt_one.trans_le hD)
  let g := dilate l⁻¹ (t • X)
  obtain ⟨hg,hgE,hgW,hgN⟩ := contact_scaled_label c hr hD hX hSupp ht
  have hBound : (S.fock (l*c.hbar)).energy.graphBound (↑(2:ℕ)) v (‖v‖*R^2) := by
    rw [Nat.cast_ofNat]
    have hAE : ∀ᵐ e ∂(S.fock c.hbar).energy.law v, e ≤ D/r := by
      have h := projLaw (S.fock c.hbar).energy (measurableSet_Iic (a := D/r)) v
      rw [hv] at h
      rw [h]
      exact ae_restrict_mem measurableSet_Iic
    obtain ⟨z,hz,hn⟩ := graphOfDomination
      (show Measurable fun e : ℝ => powerSymbol 2 (l*e) from (powerMeas 2).comp (by fun_prop))
      bbOne.1 (graphOne (S.fock c.hbar).energy v) (sq_nonneg R) (by
        filter_upwards [hAE,positiveAE (S.energyScale c.quantum).nonnegative v] with e he he₀
        have hLe : l*e ≤ 1 := (mul_le_mul_of_nonneg_left he hl.le).trans_eq
          (by dsimp only [l]; field_simp)
        simp only [powerSymbol,Real.rpow_two,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),
          Pi.one_apply,norm_one,mul_one]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _)
    exact ⟨z,(pulse_scaled_energy_graph S c l 2 _ _).mpr hz,hn.trans_eq (mul_comm _ _)⟩
  have hIn := rareReturn_ordered_scaledPrice S c hl hBound
  have hWeight : normAmp (weightAmp (softConcentrationWeight c 4) g) ≤ Real.sqrt R :=
    hgN.trans (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (by positivity)))
  have hE : 1+(pairAmp g (weightAmp (fun k => c.hbar*‖k‖) g)).re ≤ R := by
    refine (add_le_add le_rfl hgE).trans ?_
    exact (add_le_add (by norm_num : (1:ℝ) ≤ 2) le_rfl).trans (le_add_of_nonneg_right (sq_nonneg _))
  obtain ⟨z,hz,hn⟩ := (hDis hR₁ hg hE hgW hWeight
    ((S.scaling l).symm.norm_map v).le hIn).1
  have hOut : S.scaling l (S.displacement g ((S.scaling l).symm v)) = S.displacement (t • X) v := by
    rw [S.scaling_displacement hl hg, LinearIsometryEquiv.apply_symm_apply, dilate_inverse hl]
  refine ⟨S.scaling l z,(rareReturn_ordered_scaledGraph S c hl 2 _ _).mpr ?_,?_⟩
  · rw [← hOut,LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.symm_apply_apply]
    exact_mod_cast hz
  · rw [LinearIsometryEquiv.norm_map]
    exact hn.trans_eq (by ring)

end QG.Scalar.Dynamics.Radiation
