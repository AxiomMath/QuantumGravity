import QG.Scalar.Fields.Newton.Angular.HighTestPair
import QG.Scalar.Fields.Newton.Angular.HighTestReading
import QG.Scalar.Fields.Newton.Angular.HighLowEdgeGram
import QG.Scalar.Fields.Newton.Angular.HighLowEdgeMass

/-! The ordered pair on a normalized infrared test. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology Polynomial

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical.CellRegion Canonical.RadialDelay
open private weakNorm weakNorm_nonneg weakPair_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private trialOrderedHeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

private abbrev E := ↥freeSpace

private theorem low_exponential_price {A K : ℝ} (hA : 0 < A) (hK : 0 < K) :
    ∀ᶠ j : ℕ in atTop, ∀ {s d : ℝ}, A ≤ s * d ^ 2 →
      s ≤ K * (j : ℝ) ^ 2 → Real.exp (-((j : ℝ)^4) / 2) ≤ d ^ 2 := by
  have hTop : Tendsto (fun j : ℕ => (j : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hDecay : Tendsto (fun j : ℕ => (j : ℝ)^2 * Real.exp (-(j : ℝ)^2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,pow_one] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hTop
  filter_upwards [hTop.eventually_ge_atTop 2,
    hDecay.eventually_le_const (div_pos hA hK)] with j hj hSmall
  intro s d hClock hScale
  have hLower : A / K ≤ (j : ℝ) ^ 2 * d ^ 2 := by
    apply (div_le_iff₀ hK).mpr
    exact hClock.trans ((mul_le_mul_of_nonneg_right hScale (sq_nonneg d)).trans_eq (by ring))
  refine (Real.exp_le_exp.mpr ?_).trans (le_of_mul_le_mul_left
    (hSmall.trans hLower) (lt_of_lt_of_le (by norm_num) hj))
  nlinarith only [mul_nonneg (sub_nonneg.mpr hj) (sq_nonneg (j:ℝ))]

/-- Both ordered copies and the saturation subtraction are uniformly
bounded on the normalized line, with the full factor of strong size. -/
theorem high_low_pair (c : Constants) {a C₀ b₀ : ℝ}
    (ha : 0 < a) (hC₀ : 0 < C₀) (hb₀ : 0 < b₀) :
    let K := 4*c.length^2/c.mass/(a/8)
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ᶠ j : ℕ in atTop,
    ∀ {M : UpperMesh} (d : Design c M) (F : Profiles) (i : ℕ),
      d.windows.stage (scale i) = j → ∀ {L : ℝ} (hL : 0 < L),
    ∀ (hj : 3 ≤ d.windows.stage (scale i)) {b ℓ : ℝ}
      (hb : 0 < b) (hbj : b ≤ (d.windows.stage (scale i):ℝ)^18) (hℓ : 0 < ℓ), 1 ≤ b →
    ∀ {x : Realized c} {loss : ℝ} {ps : List TrialRealTaylorTerm}
      (W : TrialOrderedGramStageData x F ha C₀ b₀ loss hj hb hbj hℓ ps), W.controls →
    ∀ {y v : Amp} {t I u α : ℝ}, X 2 y →
      let p := newtonPoint y
      let s := L / scale i
      1 ≤ s → s ≤ ℓ → s ≤ K*(j:ℝ)^2 →
      s * weakNorm p^2 ∈ Icc (c.mass*a/2) (2*(c.mass*a)) →
      0 < weakNorm p → weakNorm p ≤ t → ‖p‖ ≤ t → t ≤ ρ → t ≤ I →
      Amplitude (weightAmp newtonInverseFrequency y) →
      normAmp (weightAmp newtonInverseFrequency y) ≤ I → u ∈ Ioc (0:ℝ) 1 →
      X 2 v → (∀ k, u ≤ ‖k‖ → v k = 0) → 0 ≤ α →
      α*I*Real.sqrt u*normAmp v ≤ weakNorm p^2 →
      HighDirectionalJets 1 (0:ℝ) (highLowDirection (α • newtonPoint v)) 0
        (fun z => highPhysicalPair d F a i hL hj hb hbj hℓ W.saturation W.slack (p+z)) (C*t) := by
  intro K
  have hm := planck_pos c
  have hLength : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hA : 0 < c.mass*a/2 := by positivity
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨r,D,hr,hD,hMass⟩ := high_low_edge_mass c
  obtain ⟨G,hG,hGram⟩ := high_low_edge_gram c
  let B := max (4*a) (max D G * (2*(c.mass*a))^3)
  have hB : 0 < B := (by positivity : 0 < 4*a).trans_le (le_max_left _ _)
  obtain ⟨R,C,hR,hC,hPair⟩ := high_test_pair c ha hB hC₀ hb₀
  obtain ⟨_,_,hHeight⟩ := high_height_price ha hA hK 0
  refine ⟨min r R,C,lt_min hr hR,hC,?_⟩
  filter_upwards [hPair,hHeight,low_exponential_price hA hK] with j hP hH hE
  intro M d F i hi L hL hj b ℓ hb hbj hℓ hb₁ x loss ps W hW
    y v t I u α hy p s hs hWidth hSoft hShell hd hdt hp ht htI hw hI hu hv hSupp hα hScale
  subst j
  let j := d.windows.stage (scale i)
  have ht₀ := hd.trans_le hdt
  have hr₀ : 0 < scale i := by unfold scale; positivity
  have hβ := (hH b hb₁ hbj hs hd hShell.1 hSoft).2.2.2.2.trans hdt
  have hExp := (hE hShell.1 hSoft).trans (pow_le_pow_left₀ hd.le hdt 2)
  have htR := ht.trans (min_le_right _ _)
  refine hP d F i rfl hL hj hb hbj hℓ hb₁ W hW (p := p) (hp.trans htR)
    hd hdt htR hs hSoft hShell ?_ ?_
  · intro q _ l
    refine (high_low_reading hy hw hI hu hv hSupp hα hScale hL hr₀
      (show 0 ≤ 1/c.mass by positivity)
      (newtonOrderedLeg_measurable c F j q (scale i) (trialOrderedHeight b) l)
      (abs_newtonOrderedLeg_le c F j q (scale i) (trialOrderedHeight b) l)).mono ?_
    change 2 * (s*(1/c.mass)) * weakNorm p^2 ≤ B
    refine le_trans ?_ (le_max_left _ _)
    rw [show 2 * (s*(1/c.mass)) * weakNorm p^2 = 2 * (s*weakNorm p^2) / c.mass by ring]
    exact (div_le_iff₀ hm).mpr (by linarith only [hShell.2])
  · intro q hq _
    have h₁ := hMass (a := a) hj hb hbj hℓ hq hs hWidth hy hd le_rfl ht₀ hp
      (ht.trans (min_le_left _ _)) htI hβ hExp hw hI hu hv hSupp hα hScale
    obtain ⟨h₂,h₃⟩ := hGram (a := a) hj hb hbj hℓ hq hs hWidth hy hd le_rfl
      hw hI hu hv hSupp hα hScale
    have hPrice {P : ℝ} (h : P ≤ max D G) : P * (s * weakNorm p^2)^3 ≤ B :=
      (mul_le_mul h (pow_le_pow_left₀ (hA.le.trans hShell.1) hShell.2 3)
        (by positivity) (hD.le.trans (le_max_left _ _))).trans (le_max_right _ _)
    have hG' := hPrice (le_max_right _ _)
    refine ⟨h₁.mono (mul_le_mul_of_nonneg_right (hPrice (le_max_left _ _)) ht₀.le),
      h₂.mono hG',h₃.mono ?_⟩
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hG' (inv_nonneg.mpr hb.le)

end QG.Scalar.Fields
