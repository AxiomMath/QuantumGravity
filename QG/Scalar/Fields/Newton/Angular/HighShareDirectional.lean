import QG.Scalar.Fields.Newton.Angular.HighDirectionalGradient
import QG.Scalar.Fields.Newton.Angular.HighShareFirst

/-! First-variation transfer from scale-dependent directional estimates. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open QG.Scalar.Laboratory Scattering Geometry.Dirichlet
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private weak_norm_of_tests from QG.Scalar.Fields.Newton.Angular.HighDirectionalGradient
open private NewtonFirstLimit.of_pair from QG.Scalar.Laboratory.Newton.Flow.NewtonFirstLimit

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

private abbrev E := ↥freeSpace

private theorem share_directional_bounds {T : ℝ →L[ℝ] E} {ρ D B : ℝ} {f : E → ℝ} {g : E}
    (hD : 1 ≤ D) (hB : 0 ≤ B) (hJets : HighDirectionalJets 0 1 T (D*|ρ|) f B)
    (hPair : HasFDerivAt f (trialWeakPhasePair g) (T 1)) :
    |f (T 1)| ≤ B ∧ weakNorm (ρ • g) ≤ B := by
  have hValue : |f (T 1)| ≤ B := by
    simpa only [Function.comp_apply, Real.norm_eq_abs] using hJets.value.value
  refine ⟨hValue, ?_⟩
  suffices h : weakNorm (ρ • g) ≤ B / 1 by rwa [div_one] at h
  refine weak_norm_of_tests zero_lt_one hB _ ?_
  intro v hv
  have hv' : weakNorm (ρ • v) ≤ D*|ρ| := by
    change ‖weakHilbert (ρ • v)‖ ≤ _
    rw [map_smul, norm_smul, Real.norm_eq_abs]
    exact ((mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans_eq (mul_one _)).trans
      (le_mul_of_one_le_left (abs_nonneg _) hD)
  have hBound := (hJets.first (ρ • v) hv').value
  rw [hPair.fderiv, Real.norm_eq_abs] at hBound
  simpa only [map_smul, smul_apply, smul_eq_mul] using hBound

/-- An inverse-height directional price makes the normalized copy error
and its physical first variation vanish. -/
theorem high_share_directional_copy {u : ℕ → E} {T : ℕ → ℝ →L[ℝ] E}
    {ρ h : ℕ → ℝ} {f m : ℕ → E → ℝ} {D C a : ℝ} {g : E}
    (hD : 1 ≤ D) (hC : 0 < C)
    (hρ : ∀ᶠ n in atTop, ρ n ≠ 0) (hT : ∀ᶠ n in atTop, T n 1 = ρ n • u n)
    (hPair : ∀ᶠ n in atTop, NewtonKernelPair (f n)) (hh : Tendsto h atTop atTop)
    (hm : NewtonFirstLimit u (fun n z => (ρ n)⁻¹ * m n (ρ n • z)) a g)
    (hJets : ∀ᶠ n in atTop, HighDirectionalJets 0 1 (T n) (D*|ρ n|)
      (fun y => f n y - m n y) (C*(D*|ρ n|/h n))) :
    NewtonFirstLimit u (fun n z => (ρ n)⁻¹ * f n (ρ n • z)) a g := by
  let M (n : ℕ) (z : E) := (ρ n)⁻¹ * m n (ρ n • z)
  let e (n : ℕ) (y : E) := f n y - m n y
  let G (n : ℕ) := newtonGradient (f n) (ρ n • u n) - newtonGradient (M n) (u n)
  have he : ∀ᶠ n in atTop, HasFDerivAt (e n) (trialWeakPhasePair (G n)) (T n 1) := by
    filter_upwards [hρ, hT, hPair, hm.derivative] with n hn htn hp hmd
    have hmScaled : HasFDerivAt (M n) (trialWeakPhasePair (newtonGradient (M n) (u n)))
        ((ρ n)⁻¹ • (ρ n • u n)) := by
      rwa [inv_smul_smul₀ hn]
    have hmOriginal := high_share_scale (inv_ne_zero hn) 0 hmScaled
    simp only [Nat.zero_add, pow_one, pow_zero, inv_inv, inv_one, one_smul] at hmOriginal
    have hTransform : (fun z : E => ρ n * M n ((ρ n)⁻¹ • z)) = m n := by
      funext z
      simp only [M, smul_inv_smul₀ hn, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
    rw [hTransform] at hmOriginal
    rw [htn]
    simpa only [e, G, map_sub] using (hp (ρ n • u n)).fun_sub hmOriginal
  have hMajor : Tendsto (fun n => C*D/h n) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp hh).const_mul (C*D)
  have hHeight : ∀ᶠ n in atTop, 0 < h n := hh.eventually_gt_atTop 0
  have hBound : ∀ᶠ n in atTop, ‖(ρ n)⁻¹ * e n (ρ n • u n)‖ ≤ C*D/h n ∧
      weakNorm (G n) ≤ C*D/h n := by
    filter_upwards [hρ, hT, he, hJets, hHeight] with n hn htn hen hj hhₙ
    obtain ⟨hv, hg⟩ := share_directional_bounds hD (mul_nonneg hC.le
      (div_nonneg (mul_nonneg (zero_le_one.trans hD) (abs_nonneg _)) hhₙ.le)) hj hen
    have hCancel : |ρ n|⁻¹ * (C*(D*|ρ n|/h n)) = C*D/h n := by
      field_simp [abs_ne_zero.mpr hn, hhₙ.ne']
    constructor
    · rw [Real.norm_eq_abs, abs_mul, abs_inv, ← htn]
      exact (mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr (abs_nonneg _))).trans_eq hCancel
    · rw [weakNorm, map_smul, norm_smul, Real.norm_eq_abs] at hg
      have hProduct : weakNorm (G n) * |ρ n| ≤ C*(D*|ρ n|/h n) := by
        simpa only [weakNorm, mul_comm] using hg
      exact ((le_div_iff₀ (abs_pos.mpr hn)).mpr hProduct).trans_eq
        (by simpa only [div_eq_inv_mul] using hCancel)
  have hError : NewtonFirstLimit u (fun n z => (ρ n)⁻¹ * e n (ρ n • z)) 0 0 := by
    apply NewtonFirstLimit.of_pair (G := G)
    · exact squeeze_zero_norm' (hBound.mono fun _ hn => hn.1) hMajor
    · rw [map_zero]
      exact squeeze_zero_norm' (hBound.mono fun _ hn => hn.2) hMajor
    · filter_upwards [hρ, hT, he] with n hn htn hen
      rw [htn] at hen
      simpa only [Nat.zero_add, pow_one, pow_zero, inv_one, one_smul] using
        high_share_scale hn 0 hen
  have hSum := hm.add hError
  simp only [add_zero] at hSum
  apply high_share_congr hSum
  exact Eventually.of_forall fun n => Eventually.of_forall fun z => by
    simp only [e, mul_sub]
    ring

/-- A bounded pulled factor preserves a vanishing first variation when
the directional jets also bound the pulled physical gradient. -/
theorem high_share_directional_zero {u : ℕ → E} {T : ℕ → ℝ →L[ℝ] E}
    {ρ : ℕ → ℝ} {f m : ℕ → E → ℝ} {D C : ℝ} (hD : 1 ≤ D) (hC : 0 < C)
    (hρ : ∀ᶠ n in atTop, ρ n ≠ 0) (hT : ∀ᶠ n in atTop, T n 1 = ρ n • u n)
    (hPair : ∀ᶠ n in atTop, NewtonKernelPair (f n)) (hm : NewtonFirstLimit u m 0 0)
    (hJets : ∀ᶠ n in atTop, HighDirectionalJets 0 1 (T n) (D*|ρ n|) (f n) C) :
    NewtonFirstLimit u (fun n z => f n (ρ n • z) * m n z) 0 0 := by
  let a (n : ℕ) := f n (ρ n • u n)
  let G (n : ℕ) := ρ n • newtonGradient (f n) (ρ n • u n)
  let J (n : ℕ) := a n • newtonGradient (m n) (u n) + m n (u n) • G n
  have hBound : ∀ᶠ n in atTop, |a n| ≤ C ∧ weakNorm (G n) ≤ C := by
    filter_upwards [hT, hPair, hJets] with n htn hp hj
    simpa only [a, G, htn] using share_directional_bounds hD hC.le hj (hp (T n 1))
  have hmNorm := hm.value.norm
  have hmGrad := hm.gradient.norm
  simp only [map_zero, norm_zero] at hmNorm hmGrad
  apply NewtonFirstLimit.of_pair (G := J)
  · have hMajor : Tendsto (fun n => C * ‖m n (u n)‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using hmNorm.const_mul C
    refine squeeze_zero_norm' ?_ hMajor
    filter_upwards [hBound] with n hn
    simp only [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hn.1 (abs_nonneg _)
  · rw [map_zero]
    have hMajor : Tendsto (fun n => C * ‖weakHilbert (newtonGradient (m n) (u n))‖ +
        |m n (u n)| * C) atTop (𝓝 0) := by
      simpa only [Real.norm_eq_abs, mul_zero, zero_mul, add_zero] using
        (hmGrad.const_mul C).add (hmNorm.mul_const C)
    refine squeeze_zero_norm' ?_ hMajor
    filter_upwards [hBound] with n hn
    simp only [J, map_add, map_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_right hn.1 (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hn.2 (abs_nonneg _))
  · filter_upwards [hρ, hPair, hm.derivative] with n hn hp hmd
    have hScaled : HasFDerivAt (fun z : E => (ρ n)⁻¹ * f n (ρ n • z))
        (trialWeakPhasePair (newtonGradient (f n) (ρ n • u n))) (u n) := by
      simpa only [Nat.zero_add, pow_one, pow_zero, inv_one, one_smul] using
        high_share_scale hn 0 (hp (ρ n • u n))
    have hPull : HasFDerivAt (fun z : E => f n (ρ n • z)) (trialWeakPhasePair (G n)) (u n) := by
      simpa only [G, map_smul, ← mul_assoc, mul_inv_cancel₀ hn, one_mul] using hScaled.const_mul (ρ n)
    simpa only [J, a, map_add, map_smul] using hPull.fun_mul hmd

end QG.Scalar.Fields
