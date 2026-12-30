import QG.Scalar.Fields.Newton.Angular.HighLowCenter
import QG.Scalar.Fields.Newton.Angular.HighLowDensity
import QG.Scalar.Fields.Newton.Angular.HighLowLine
import QG.Scalar.Fields.Newton.Angular.HighLowTaper
import QG.Scalar.Laboratory.Newton.Flow.NewtonMassLow
import QG.Scalar.Laboratory.Newton.Flow.NewtonMassIncrements
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalEdge

/-! The low-frequency first jet of the biased Taylor mass on the installed edge. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Laboratory Canonical.CellRegion Geometry.Dirichlet
open private weakHilbert weakNorm weakNorm_nonneg
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private weakHilbert_injective from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinLocalizationAdjoint
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private remainderCut remainderGrad strongFree_weakNorm
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private remainder_bounds from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityBounds
open private installed_mass_deriv_integral from QG.Scalar.Laboratory.Newton.Flow.NewtonMassLowIntegral
open private center_increments from QG.Scalar.Laboratory.Newton.Flow.NewtonMassIncrements
open private positionBump_abs_le_one positionBump_compactSupport
  from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private intensity localDensity from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private abbrev E := ↥freeSpace

private theorem low_cut_of_density (c : Constants) (N : ℕ) (z : E) {P t : ℝ}
    (h : |trialEinsteinDensity c N 0 z| ≤ P * t * weakNorm z ^ 4) :
    |remainderCut c N z| ≤ P * t * weakNorm z ^ 2 := by
  by_cases hz : weakNorm z = 0
  · have hz₀ : z = 0 := weakHilbert_injective
      ((norm_eq_zero.mp hz).trans (map_zero weakHilbert).symm)
    obtain ⟨r, B, hr, _, hBound⟩ := remainder_bounds c
    subst z
    have hCut := (hBound N 0 (by simpa only [norm_zero] using hr.le)).1
    simpa only [hz, zero_pow (by decide : 2 ≠ 0), mul_zero] using
      (show |remainderCut c N 0| ≤ 0 by simpa only [norm_zero, zero_pow (by decide : 3 ≠ 0), mul_zero]
        using hCut)
  · apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hz)
    calc
      _ ≤ P * t * weakNorm z ^ 4 := by
        simpa only [trialEinsteinDensity, zero_mul, add_zero, abs_mul, strongFree_weakNorm,
          abs_of_nonneg (sq_nonneg (weakNorm z))] using h
      _ = _ := by ring

/-- The physical Taylor edge has a uniform first line jet at weak radius
zero when the weighted low-frequency tangent has cost at most `d ^ 2`. -/
theorem high_low_edge_mass (c : Constants) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ {a : ℝ} {j : ℕ} (hj : 3 ≤ j) {b : ℝ} (hb : 0 < b) (hbj : b ≤ (j : ℝ) ^ 18)
        {ℓ : ℝ} (hℓ : 0 < ℓ) {q : ℝ}, 1 ≤ q →
      ∀ {s : ℝ} (hs : 1 ≤ s), s ≤ ℓ →
      ∀ {y v : Amp}, X 2 y →
      ∀ {d t I u α : ℝ}, 0 < d → weakNorm (newtonPoint y) ≤ d →
        0 < t → ‖newtonPoint y‖ ≤ t → t ≤ r → t ≤ I →
        trialOrderedStageBeta a j ≤ t → Real.exp (-((j : ℝ) ^ 4) / 2) ≤ t ^ 2 →
        Amplitude (weightAmp newtonInverseFrequency y) →
        normAmp (weightAmp newtonInverseFrequency y) ≤ I →
        u ∈ Ioc (0 : ℝ) 1 → X 2 v → (∀ k, u ≤ ‖k‖ → v k = 0) →
        0 ≤ α → α * I * Real.sqrt u * normAmp v ≤ d ^ 2 →
        let e := fun z => newtonPhysicalEdge c a hj hb hbj hℓ
          (newtonPhaseDilation (zero_lt_one.trans_le hs) z) q
        HighDirectionalJets 1 (0 : ℝ) (highLowDirection (α • newtonPoint v)) 0
          (fun z => (e (newtonPoint y + z)).1) (C * (s * d ^ 2) ^ 3 * t) := by
  obtain ⟨K, hK, window⟩ := high_low_window
  obtain ⟨rD, D, hrD, hD, density⟩ := high_low_density c
  obtain ⟨rT, T, hrT, hT, taper⟩ := high_low_taper c
  obtain ⟨rW, W, hrW, hW, weakDensity⟩ := high_density_weak c
  obtain ⟨H, hH, center⟩ := high_low_center
  have hK₀ := zero_lt_one.trans_le hK
  let J := T * K ^ 2 + (W * K + 2) * T
  let C := max D (J + H * D)
  refine ⟨min rD (min (rT / K) (rW / K)), C,
    lt_min hrD (lt_min (div_pos hrT hK₀) (div_pos hrW hK₀)),
    hD.trans_le (le_max_left _ _), ?_⟩
  intro a j hj b hb hbj ℓ hℓ q hq s hs hsℓ y v hy d t I u α hd hWeak ht hStrong htr htI
    hβ hExp hyW hyPrice hu hv hSupport hα hPrice e
  have hs₀ := zero_lt_one.trans_le hs
  have hWidth : 1 ≤ ℓ / s := (one_le_div hs₀).mpr hsℓ
  let L := highWindowOperators c trialProfiles j hj hq ℓ hℓ hs₀
  obtain ⟨hθ, hθ₁, hθR, hθ', hθ'₁, _⟩ :=
    high_window_taper_hypotheses c trialProfiles j hj hq hs₀
  let N := j ^ 4 - 2
  let β := trialOrderedStageBeta a j
  let z (p : Space3) := L.localize p (newtonPoint y)
  let x (p : Space3) := L.localize p (newtonPoint v)
  let f (p : Space3) := trialEinsteinDensity c N β (z p)
  let test (p : Space3) := trialWeakPhasePair (trialEinsteinDensityGradient c N β (z p)) (x p)
  let mass := trialEinsteinCenterMass L c N β
  have hβ₀ : 0 ≤ β := mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have hV : 0 ≤ normAmp v := Real.sqrt_nonneg _
  have hY : 0 ≤ normAmp (weightAmp newtonInverseFrequency y) := Real.sqrt_nonneg _
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hI : 0 < I := ht.trans_le htI
  have hTK : t ≤ K * t := le_mul_of_one_le_left ht.le hK
  have hKtT : K * t ≤ rT := by
    rw [mul_comm]
    exact (le_div_iff₀ hK₀).mp (htr.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hKtW : K * t ≤ rW := by
    rw [mul_comm]
    exact (le_div_iff₀ hK₀).mp (htr.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hExpK : Real.exp (-((j : ℝ) ^ 4) / 2) ≤ (K * t) ^ 2 :=
    hExp.trans (pow_le_pow_left₀ ht.le hTK 2)
  obtain ⟨_, _, _, _, hWindow⟩ := window L hWidth hθ hθ₁ hθR hθ' hθ'₁ hy
  obtain ⟨hf, hf', hJet, hLocal⟩ := density L hWidth hθ hθ₁ hθR hθ' hθ'₁ N hy hd hWeak
    hStrong (htr.trans (min_le_left _ _)) hβ₀ hβ
  have hRemSize : T * (K * t) ^ 2 ≤ (T * K ^ 2) * t * I := calc
    _ = (T * K ^ 2) * t * t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left htI (by positivity)
  have hTest (p : Space3) : |test p| ≤ (J * d ^ 2 * t * I) * Real.sqrt u * normAmp v := by
    have hz : ‖z p‖ ≤ K * t := (hWindow p).1.trans (mul_le_mul_of_nonneg_left hStrong hK₀.le)
    have hz₀ := weakNorm_nonneg (z p)
    have hd' : weakNorm (z p) ≤ d := (hWindow p).2.1.trans hWeak
    obtain ⟨hRem, hFreePair⟩ := taper trialProfiles j hj hq ℓ hℓ hs hsℓ hu hy hyW hv hSupport p
      (mul_pos hK₀ ht) hKtT hExpK hz
    have hRem' := hRem.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hRemSize (Real.sqrt_nonneg _)) hV)
    have hCut := low_cut_of_density c N (z p)
      (weakDensity N (z p) (β := 0) le_rfl (mul_nonneg hK₀.le ht.le) hz hKtW le_rfl).1
    have hFree₀ : 0 ≤ strongFree (z p) := by rw [strongFree_weakNorm]; positivity
    have hFree : strongFree (z p) ≤ d ^ 2 := by
      rw [strongFree_weakNorm]
      exact pow_le_pow_left₀ (weakNorm_nonneg _) hd' 2
    have hCoeff : |remainderCut c N (z p) + (2 * β) * strongFree (z p)| ≤
        (W * K + 2) * t * d ^ 2 := calc
      _ ≤ |remainderCut c N (z p)| + |(2 * β) * strongFree (z p)| := abs_add_le _ _
      _ ≤ W * (K * t) * d ^ 2 + (2 * t) * d ^ 2 := by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hβ₀) hFree₀)]
        exact add_le_add (hCut.trans (by gcongr)) (by gcongr)
      _ = _ := by ring
    unfold test trialEinsteinDensityGradient
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hFree₀]
    calc
      _ ≤ d ^ 2 * ((T * K ^ 2) * t * I * Real.sqrt u * normAmp v) +
          ((W * K + 2) * t * d ^ 2) * (T * I * Real.sqrt u * normAmp v) :=
        add_le_add (mul_le_mul hFree hRem' (abs_nonneg _) (sq_nonneg _))
          (mul_le_mul hCoeff (hFreePair.trans (by gcongr)) (abs_nonneg _) (by positivity))
      _ = _ := by dsimp only [J]; ring
  have hDerivative : |fderiv ℝ mass (newtonPoint y) (newtonPoint v)| ≤
      (J + H * D) * d ^ 4 * t * I * Real.sqrt u * normAmp v := by
    rw [installed_mass_deriv_integral L hWidth hθ hθ₁ hθR hθ' hθ'₁ c N β]
    have h := center L hWidth hθ hθ₁ hθR hθ' hθ'₁
      (B := D * t * d ^ 4) (M := J * d ^ 2 * t * I) (D := I)
      (by positivity) (by positivity) hu hd hy hWeak hyW hyPrice hv hSupport f test hf hf' hJet hLocal hTest
    refine h.trans_eq ?_
    ring
  have hValue : |mass (newtonPoint y)| ≤ D * d ^ 6 * t := by
    have hWave := trialEinsteinTaperedPosition_pair L hθ (taper_abs hθ₁) hθR
      (newtonPoint y) (newtonPoint y)
    have hIntensity : Integrable (fun p => ‖L.wave p (newtonPoint y)‖ ^ 2) := by
      simpa only [pow_two] using hWave.1
    have hMass : (∫ p, ‖L.wave p (newtonPoint y)‖ ^ 2) ≤ d ^ 2 := by
      simp only [pow_two]
      exact hWave.2.trans (mul_le_mul hWeak hWeak (weakNorm_nonneg _) hd.le)
    rw [← Real.norm_eq_abs]
    change ‖∫ p, trialEinsteinCenterIntegrand L c N β (newtonPoint y) p‖ ≤ _
    refine (norm_integral_le_of_norm_le (hIntensity.mul_const (D * t * d ^ 4))
      (Eventually.of_forall fun p => ?_)).trans ?_
    · rw [trialEinsteinCenterIntegrand, intensity, localDensity, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hJet p).1 (sq_nonneg _)
    · rw [integral_mul_const]
      exact (mul_le_mul_of_nonneg_right hMass (by positivity)).trans_eq (by ring)
  have hCoef := center_increments L c β (trialPositionBump_contDiff 2)
    positionBump_compactSupport positionBump_abs_le_one hWidth hθ hθ₁ hθR hθ' hθ'₁
  have hSmooth : ContDiff ℝ ∞ mass :=
    contDiff_iff_contDiffAt.mpr fun p => (hCoef.analyticAt N p).contDiffAt
  have he (p : E) : (e p).1 = s ^ 3 * mass p := by
    simp only [e, newtonPhysicalEdge, dite_eq_left hq]
    exact high_window_center_mass_dilation c trialProfiles j hj hq ℓ hℓ hs N β p
  simp_rw [he]
  apply (high_low_line (f := fun p : E => s ^ 3 * mass p) (x := newtonPoint y)).mpr
  refine ⟨contDiff_const.mul hSmooth, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos (pow_pos hs₀ _)]
    calc
      _ ≤ s ^ 3 * (D * d ^ 6 * t) := mul_le_mul_of_nonneg_left hValue (by positivity)
      _ = D * (s * d ^ 2) ^ 3 * t := by ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) ht.le
  · rw [fderiv_const_mul (hSmooth.differentiable (by simp) (newtonPoint y)), smul_apply,
      smul_eq_mul, map_smul, smul_eq_mul, abs_mul, abs_mul, abs_of_pos (pow_pos hs₀ _),
      abs_of_nonneg hα]
    calc
      _ ≤ s ^ 3 * (α * ((J + H * D) * d ^ 4 * t * I * Real.sqrt u * normAmp v)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDerivative hα) (by positivity)
      _ = s ^ 3 * (J + H * D) * d ^ 4 * t * (α * I * Real.sqrt u * normAmp v) := by ring
      _ ≤ s ^ 3 * (J + H * D) * d ^ 4 * t * d ^ 2 :=
        mul_le_mul_of_nonneg_left hPrice (by positivity)
      _ = (J + H * D) * (s * d ^ 2) ^ 3 * t := by ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) ht.le

end QG.Scalar.Fields
