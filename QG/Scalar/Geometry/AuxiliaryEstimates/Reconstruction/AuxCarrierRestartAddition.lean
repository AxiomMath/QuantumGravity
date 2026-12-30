import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFreeTraces
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import QG.Boson.Labels.Fourier

/-! The additions on the offer slice are exactly the zero harmonic of
the canonical low restart input, independent of the old carrier slope. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical QG.Scalar.Geometry
open scoped ENNReal LineDeriv

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private evalMode_rapid_harmonic evalMode_modulationD from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFreeTraces
open private evalMode_zero' from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFreeTraces

private theorem harmonic_phaseIndependent_zero {f : Periodic} (hf : ∀ t, f t = f 0)
    {l : ℤ} (hl : l ≠ 0) (k : Space3) :
    ScalarModel.harmonic f l k = 0 := by
  have hc : ((-l : ℤ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast neg_ne_zero.mpr hl) Complex.I_ne_zero
  unfold ScalarModel.harmonic cis
  simp_rw [hf, show ∀ t : ℝ, Complex.I * (↑(-(l : ℝ) * t) : ℂ) =
      (((-l : ℤ) : ℂ) * Complex.I) * (t : ℂ) from fun t => by push_cast; ring]
  rw [intervalIntegral.integral_mul_const, integral_exp_mul_complex hc]
  have hexp : Complex.exp ((((-l : ℤ) : ℂ) * Complex.I) * (↑(2 * Real.pi) : ℂ)) = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I (-l) using 2; push_cast; ring
  rw [hexp]
  simp

private theorem evalMode_zeroHarmonic (f : ModeDensity)
    (h : ∀ l, l ≠ 0 → ∀ k, f l k = 0) (Q θ : ℝ) (x : Space3) :
    evalMode Q f θ x = evalMode 0 f 0 x := by
  unfold evalMode auxFourierMode
  congr 1
  apply tsum_congr
  intro l
  by_cases hl : l = 0
  · subst l
    simp [cis]
  · simp [h l hl]

/-- All added densities live in the zero harmonic, including the
spatial derivatives read at zero carrier slope. -/
theorem RestartInput_freeModes_zeroHarmonic (c : Constants) {S δ : ℝ} {u : CarrierData}
    (hu : RestartInput S δ u) :
    (∀ i l, l ≠ 0 → ∀ k, carrierFreeValues c u i l k = 0) ∧
    (∀ i l, l ≠ 0 → ∀ k, carrierFreeRates c 0 u i l k = 0) := by
  have hq (i : Component) (t : ℝ) : u.q i t = u.q i 0 := (hu.1.2.2.1 i t).1
  have hp (i : Component) (t : ℝ) : u.p i t = u.p i 0 := (hu.1.2.2.1 i t).2
  have hd (i : Component) (j : Axis) (t : ℝ) :
      modulationD 0 (u.q i) j t = modulationD 0 (u.q i) j 0 := by
    funext x
    simp only [modulationD, mul_zero, zero_mul, add_zero, hq i t]
  constructor
  · rintro (⟨i,j⟩ | i) l hl k
    · simp [carrierFreeValues, harmonic_phaseIndependent_zero (hq (tt i j)) hl]
    · rfl
  · rintro (⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩) l hl x
    · simp [carrierFreeRates, harmonic_phaseIndependent_zero (hd (tt i j) k) hl]
    · simp [carrierFreeRates, harmonic_phaseIndependent_zero (hp (tt i j)) hl]
    · exact harmonic_phaseIndependent_zero (hp sc) hl x
    · exact harmonic_phaseIndependent_zero (hd sc i) hl x
    · rfl
    · rfl

/-- The physical values and derivatives of the additions agree with their
zero-harmonic Fourier readouts at every carrier phase. -/
theorem RestartInput_freeModes_physical (c : Constants) {S δ : ℝ} {u : CarrierData}
    (hu : RestartInput S δ u) (Q θ : ℝ) (x : Space3) :
    (∀ i, evalMode Q (carrierFreeValues c u i) θ x =
      (match i with
      | .inl (i,j) => (c.kappa * u.q (tt i j) 0 x : ℝ)
      | .inr _ => 0 : ℝ)) ∧
    (∀ i, evalMode Q (carrierFreeRates c 0 u i) θ x =
      (match i with
      | .inl (k,i,j) => (c.kappa * partialD (u.q (tt i j) 0) k x : ℝ)
      | .inr (.inl (i,j)) => c.kappa⁻¹ * u.p (tt i j) 0 x
      | .inr (.inr (.inl _)) => u.p sc 0 x
      | .inr (.inr (.inr (.inl i))) => partialD (u.q sc 0) i x
      | .inr (.inr (.inr (.inr _))) => 0 : ℝ)) := by
  obtain ⟨hVh, hWh⟩ := RestartInput_freeModes_zeroHarmonic c hu
  have hP (i : Component) : modeSourceNorm 25 1 (harmonic (u.p i)) < ∞ :=
    ((modeSourceNorm_harmonic_le_aNorm _ (Or.inl rfl) _).trans
      ((le_add_of_nonneg_right bot_le).trans ((le_add_of_nonneg_right bot_le).trans (hu.1.2.2.2 i)))).trans_lt ENNReal.ofReal_lt_top
  have hV (i : Component) : modeSourceNorm 25 1 (harmonic (u.q i)) < ∞ :=
    ((modeSourceNorm_harmonic_le_aNorm _ (Or.inl rfl) _).trans
      ((le_add_of_nonneg_left bot_le).trans ((le_add_of_nonneg_right bot_le).trans (hu.1.2.2.2 i)))).trans_lt ENNReal.ofReal_lt_top
  have hD (i : Component) (k : Axis) : modeSourceNorm 25 1 (harmonic (modulationD 0 (u.q i) k)) < ∞ :=
    ((modeSourceNorm_harmonic_le_aNorm _ (Or.inl rfl) _).trans
      ((Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ k)).trans
        ((le_add_of_nonneg_left bot_le).trans (hu.1.2.2.2 i)))).trans_lt ENNReal.ofReal_lt_top
  have eqV (i : Component) : evalMode 0 (harmonic (u.q i)) 0 x = (u.q i 0 x : ℂ) := by
    simpa [alongCarrier] using evalMode_rapid_harmonic (u.regular i).1 (hu.2 i).1 (hV i) 0 0 x
  have eqP (i : Component) : evalMode 0 (harmonic (u.p i)) 0 x = (u.p i 0 x : ℂ) := by
    simpa [alongCarrier] using evalMode_rapid_harmonic (u.regular i).2 (hu.2 i).2 (hP i) 0 0 x
  have eqD (i : Component) (k : Axis) :
      evalMode 0 (harmonic (modulationD 0 (u.q i) k)) 0 x = (partialD (u.q i 0) k x : ℂ) := by
    have he : alongCarrier 0 0 (u.q i) = u.q i 0 := by
      funext y
      simp [alongCarrier]
    rw [← he]
    exact evalMode_modulationD (u.regular i).1 (hu.2 i).1 0 0 x k (hD i k)
  constructor
  · intro i
    rw [evalMode_zeroHarmonic _ (hVh i)]
    rcases i with ⟨i,j⟩ | i
    · rw [carrierFreeValues, evalMode_const_mul, eqV, Complex.ofReal_mul]
    · exact evalMode_zero' 0 0 x
  · intro i
    rw [evalMode_zeroHarmonic _ (hWh i)]
    rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩
    · rw [carrierFreeRates, evalMode_const_mul, eqD, Complex.ofReal_mul]
    · rw [carrierFreeRates, evalMode_const_mul, eqP, Complex.ofReal_mul]
    · exact eqP sc
    · exact eqD sc i
    · exact evalMode_zero' 0 0 x
    · exact evalMode_zero' 0 0 x

private theorem harmonic_phaseIndependent_at_zero {f : Periodic} (hf : ∀ t, f t = f 0)
    (k : Space3) : ScalarModel.harmonic f 0 k = transform (f 0) k := by
  unfold ScalarModel.harmonic
  simp only [Int.cast_zero, neg_zero, zero_mul, cis, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul, hf]
  rw [intervalIntegral.integral_const]
  have hπ : (↑(2 * Real.pi) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  simp only [sub_zero, Complex.real_smul]
  field_simp

private theorem harmonic_phaseIndependent_allWeights {f : Periodic}
    (hf : ∀ t, f t = f 0) {g : Test} (hg : (g : Function3) = f 0) (s : ℕ) (p : ℝ≥0∞) :
    modeSourceNorm s p (ScalarModel.harmonic f) < ∞ := by
  let F := QG.Boson.Labels.transformSchwartz g
  let w (k : Space3) := (1 + ‖k‖ ^ 2) ^ ((s : ℝ) / 2)
  have hw : w.HasTemperateGrowth := Function.hasTemperateGrowth_one_add_norm_sq_rpow Space3 _
  let G := SchwartzMap.smulLeftCLM ℂ w F
  have h0 : weightedMode s (ScalarModel.harmonic f) 0 = G := by
    funext k
    rw [SchwartzMap.smulLeftCLM_apply_apply hw, weightedMode, harmonic_phaseIndependent_at_zero hf,
      ← hg, ← QG.Boson.Labels.transformSchwartz_apply]
    have he : auxModeWeight s 0 k = w k := by
      simp only [auxModeWeight, Int.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero,
        Real.one_rpow, one_mul, ScalarModel.bracket, w, Real.sqrt_eq_rpow]
      rw [← Real.rpow_mul_natCast (by positivity)]
      congr 1
      ring
    rw [he, Complex.real_smul]
  unfold modeSourceNorm
  rw [tsum_eq_single (b := 0)]
  · rw [h0]
    exact (G.memLp p volume).eLpNorm_lt_top
  · intro l hl
    have hz : weightedMode s (ScalarModel.harmonic f) l = 0 := by
      funext k
      simp [weightedMode, harmonic_phaseIndependent_zero hf hl]
    rw [hz, eLpNorm_zero]

/-- At a fixed design the additions have every weighted moment in the
specified source norms, by the actual Schwartz slice in RestartInput. -/
theorem RestartInput_freeModes_allWeights (c : Constants) {S δ : ℝ} {u : CarrierData}
    (hu : RestartInput S δ u) (s : ℕ) (p : ℝ≥0∞) :
    (∀ i, modeSourceNorm s p (carrierFreeValues c u i) < ∞) ∧
    (∀ i, modeSourceNorm s p (carrierFreeRates c 0 u i) < ∞) := by
  have hq (i : Component) (t : ℝ) : u.q i t = u.q i 0 := (hu.1.2.2.1 i t).1
  have hp (i : Component) (t : ℝ) : u.p i t = u.p i 0 := (hu.1.2.2.1 i t).2
  have hqN (i : Component) : modeSourceNorm s p (ScalarModel.harmonic (u.q i)) < ∞ := by
    obtain ⟨g,_,hg,_,_⟩ := hu.physical 0 i
    exact harmonic_phaseIndependent_allWeights (hq i) hg s p
  have hpN (i : Component) : modeSourceNorm s p (ScalarModel.harmonic (u.p i)) < ∞ := by
    obtain ⟨_,g,_,hg,_⟩ := hu.physical 0 i
    exact harmonic_phaseIndependent_allWeights (hp i) hg s p
  have hdN (i : Component) (k : Axis) :
      modeSourceNorm s p (ScalarModel.harmonic (modulationD 0 (u.q i) k)) < ∞ := by
    obtain ⟨g,_,hg,_,_⟩ := hu.physical 0 i
    have hd (t : ℝ) : modulationD 0 (u.q i) k t = modulationD 0 (u.q i) k 0 := by
      funext x
      simp only [modulationD, mul_zero, zero_mul, add_zero, hq i t]
    apply harmonic_phaseIndependent_allWeights hd (g := ∂_{axis k} g)
    funext x
    simp only [modulationD, mul_zero, zero_mul, add_zero, ← hg, partialD,
      SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hzero : modeSourceNorm s p 0 < ∞ := by
    have hz (l : ℤ) : weightedMode s 0 l = 0 := by funext k; simp [weightedMode]
    simp only [modeSourceNorm, hz, eLpNorm_zero, tsum_zero, ENNReal.zero_lt_top]
  constructor
  · rintro (⟨i,j⟩ | i)
    · rw [carrierFreeValues, modeSourceNorm_const_mul]
      exact ENNReal.mul_lt_top enorm_lt_top (hqN (tt i j))
    · exact hzero
  · rintro (⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩)
    · rw [carrierFreeRates, modeSourceNorm_const_mul]
      exact ENNReal.mul_lt_top enorm_lt_top (hdN (tt i j) k)
    · rw [carrierFreeRates, modeSourceNorm_const_mul]
      exact ENNReal.mul_lt_top enorm_lt_top (hpN (tt i j))
    · exact hpN sc
    · exact hdN sc i
    · exact hzero
    · exact hzero

end QG.Scalar.Geometry.AuxiliaryPrice
