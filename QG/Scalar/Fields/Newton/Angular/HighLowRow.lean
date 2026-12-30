import QG.Scalar.Fields.Newton.Angular.HighLowAngular
import QG.Scalar.Fields.Newton.Angular.HighLowPair
import QG.Scalar.Fields.Newton.Angular.HighPhysicalSplit

/-! Uniform low-frequency test on the full signed row. The line
normalization cancels against the inverse shell scale. -/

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
open private weakHilbert weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private weakHilbert_injective from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinLocalizationAdjoint

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

private abbrev E := ↥freeSpace

private theorem low_profile_test (c : Constants) {a : ℝ} (ha : 0 < a) :
    ∃ C > (0:ℝ), ∀ {p v : E} {s : ℝ}, 0 < s → s * weakNorm p^2 ≤ 2*(c.mass*a) →
      HighDirectionalJets 1 (0:ℝ) (highLowDirection v) 0
        (fun z => strongFree (p+z)) (2 * weakNorm p^2) →
      HighDirectionalJets 1 (0:ℝ) (highLowDirection v) 0
        (fun z => movingOrderedWaitTaylorMassProfile c a (s * strongFree (p+z)) ^ 2) C := by
  let g (p : Fin 1 → ℝ) := movingOrderedWaitTaylorMassProfile c a (p 0) ^ 2
  have hg : ContDiff ℝ ∞ g := by
    simpa only [g, one_mul, Function.comp_def] using
      (high_price_profile_smooth c ha 1).comp (contDiff_apply ℝ ℝ (0 : Fin 1))
  have hm := planck_pos c
  obtain ⟨C,hC,hComp⟩ := high_directional_compact 1 (4*(c.mass*a)) (by positivity) hg
  refine ⟨C,hC,?_⟩
  intro p v s hs hShell h
  refine hComp (f := fun _ : Fin 1 => fun z => s * strongFree (p+z)) (fun _ => ?_)
  refine (h.const_mul s).mono ?_
  rw [abs_of_pos hs]
  linarith only [hShell]

private theorem low_undo_line {v : Amp} (hv : X 2 v) (p : E) {t I u D : ℝ}
    (hd : 0 < weakNorm p) (ht : 0 < t) (hI : 0 < I) (hu : 0 < u) (hD : 0 < D)
    (f : E → ℝ) (hTest : ∀ α : ℝ, 0 ≤ α → α*I*Real.sqrt u*normAmp v ≤ weakNorm p^2 →
      |fderiv ℝ f p (α • newtonPoint v)| ≤ D * weakNorm p^2 * t) :
    |fderiv ℝ f p (newtonPoint v)| ≤ D*t*I*Real.sqrt u*normAmp v := by
  rcases (show 0 ≤ normAmp v from Real.sqrt_nonneg _).eq_or_lt with h | h
  · have h₀ : weakNorm (newtonPoint v) = 0 := by
      rw [newton_point_eq hv,weakNorm_physical,h]
    have hz : newtonPoint v = 0 :=
      weakHilbert_injective ((norm_eq_zero.mp h₀).trans (map_zero weakHilbert).symm)
    rw [hz,map_zero,abs_zero]
    positivity
  let α := weakNorm p^2 / (I*Real.sqrt u*normAmp v)
  have hα : 0 < α := div_pos (pow_pos hd 2) (by positivity)
  have he : α*I*Real.sqrt u*normAmp v = weakNorm p^2 := by
    rw [mul_assoc α I, mul_assoc α]
    exact div_mul_cancel₀ _ (by positivity)
  have h₁ := hTest α hα.le he.le
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos hα] at h₁
  refine le_of_mul_le_mul_left (h₁.trans_eq ?_) hα
  calc
    _ = D * (α*I*Real.sqrt u*normAmp v) * t := by rw [he]
    _ = _ := by ring

/-- Both terms of the physical Hamiltonian have a low-ball price
proportional to the order-two size and the inverse-frequency bound.
The price is uniform in the stage, width and reserve. -/
theorem high_low_row (c : Constants) {a C₀ b₀ : ℝ}
    (ha : 0 < a) (hC₀ : 0 < C₀) (hb₀ : 0 < b₀) :
    let K := 4*c.length^2/c.mass/(a/8)
    ∃ ρ D : ℝ, 0 < ρ ∧ 0 < D ∧ ∀ᶠ j : ℕ in atTop,
    ∀ {M : UpperMesh} (d : Design c M) (F : Profiles) (i : ℕ),
      d.windows.stage (scale i) = j →
      F.step = trialProfiles.step → F.turn = trialProfiles.turn → F.lambda = trialProfiles.lambda →
    ∀ {L : ℝ} (hL : 0 < L) (hj : 3 ≤ d.windows.stage (scale i)) {b ℓ : ℝ}
      (hb : 0 < b) (hbj : b ≤ (d.windows.stage (scale i):ℝ)^18) (hℓ : 0 < ℓ),
      1 ≤ b → 1 ≤ L/scale i → K*(j:ℝ)^2 ≤ ℓ →
    ∀ {x : Realized c} {loss : ℝ} {ps : List TrialRealTaylorTerm}
      (W : TrialOrderedGramStageData x F ha C₀ b₀ loss hj hb hbj hℓ ps), W.controls →
      HighAngularPrice c a hj hb hbj hℓ W.saturation (F.epsilon (d.windows.stage (scale i))) →
      let V := highPhysicalRow d F a i hL hj hb hbj hℓ W.saturation W.slack
      let g := highAngularRow d F a i hL hj hb hbj hℓ W.saturation
      ContDiff ℝ ∞ g →
      ∀ {y : Amp} {t I : ℝ}, X 2 y → weakNorm (newtonPoint y) ≤ t → ‖newtonPoint y‖ ≤ t →
        t ≤ ρ → t ≤ I →
        Amplitude (weightAmp newtonInverseFrequency y) →
        normAmp (weightAmp newtonInverseFrequency y) ≤ I →
        ∀ {u : ℝ}, u ∈ Ioc (0:ℝ) 1 → ∀ {v : Amp}, X 2 v → (∀ k, u ≤ ‖k‖ → v k = 0) →
        |fderiv ℝ V (newtonPoint y) (newtonPoint v)| ≤ D*t*I*Real.sqrt u*normAmp v := by
  intro K
  obtain ⟨r,C,hr,hC,hPair⟩ := high_low_pair c ha hC₀ hb₀
  obtain ⟨B,hB,_,hFactor⟩ := high_physical_split_scale_bound c ha
  obtain ⟨J,hJ,hProfile⟩ := low_profile_test c ha
  obtain ⟨G,hG,hMask⟩ := high_low_mask c ha
  let A := c.mass*a/2
  have hm := planck_pos c
  have hA : 0 < A := by unfold A; positivity
  let p := (high_phase_plateau c ha).choose
  have hp : 0 < p := (high_phase_plateau c ha).choose_spec.1
  let U := 4*(2:ℝ)^1
  let D := U*J*(U*(A⁻¹*G)*C) + U*J*(B*A⁻¹)
  have hD : 0 < D := by dsimp only [D,U]; positivity
  refine ⟨min r (min 1 (p/2)),D,by positivity,hD,?_⟩
  filter_upwards [hPair,high_low_angular c ha] with j hPair hAngular
  intro M d F i hi hStep hTurn hLambda L hL hj b ℓ hb hbj hℓ hb₁ hs hWidth
    x loss ps W hW hPrice V g hg y t I hy hdt hStrong ht htI hw hI u hu v hv hSupp
  subst j
  let j := d.windows.stage (scale i)
  let z := newtonPoint y
  let s := L/scale i
  let R := scale i/L * highAngularFactor c j
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  obtain ⟨htr,ht₁,htp⟩ := (show t ≤ r ∧ t ≤ 1 ∧ t ≤ p/2 by simpa only [le_min_iff] using ht)
  have hz : ‖z‖ < p := (hStrong.trans htp).trans_lt (half_lt_self hp)
  obtain ⟨hSplit,hOff⟩ := high_physical_split d F ha i hL hj hb hbj hℓ W.saturation W.slack
    (F.epsilon_pos j) hPrice z hz
  by_cases h : s * weakNorm z^2 ∉ Icc (c.mass*a/2) (2*(c.mass*a)) ∨ K*(j:ℝ)^2 < s
  · have hZero : V =ᶠ[𝓝 z] fun _ => 0 := hOff h
    have ht₀ : 0 ≤ t := (weakNorm_nonneg z).trans hdt
    have hI₀ : 0 ≤ I := ht₀.trans htI
    change |fderiv ℝ V z (newtonPoint v)| ≤ _
    rw [hZero.fderiv_eq (𝕜 := ℝ), fderiv_const_apply, zero_apply, abs_zero]
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hIn := not_not.mp (not_or.mp h).1
  have hSoft := le_of_not_gt (not_or.mp h).2
  have hd : 0 < weakNorm z := by
    refine lt_of_le_of_ne (weakNorm_nonneg z) ?_
    intro he
    exact (not_le.mpr hA) (by simpa only [← he,zero_pow (by decide : 2 ≠ 0),mul_zero] using hIn.1)
  have ht₀ := hd.trans_le hdt
  have hInv : |scale i/L| ≤ A⁻¹ * weakNorm z^2 := by
    have hr₀ : 0 < scale i := by unfold scale; positivity
    rw [abs_of_pos (div_pos hr₀ hL),← inv_div,← div_eq_inv_mul]
    rw [inv_le_comm₀ hs₀ (div_pos (pow_pos hd _) hA),inv_div]
    exact (div_le_iff₀ (pow_pos hd _)).mpr hIn.1
  have hR : |R| ≤ B * (A⁻¹ * weakNorm z^2) := by
    have h₁ : |s| * |R| ≤ B := by rw [← abs_mul]; exact hFactor j i hL
    rw [abs_of_pos hs₀] at h₁
    calc
      _ ≤ B / s := (le_div_iff₀' hs₀).mpr h₁
      _ = B * |scale i / L| := by
        have hr₀ : 0 < scale i := by unfold scale; positivity
        rw [div_eq_mul_inv B s,show s⁻¹ = scale i/L from inv_div _ _,abs_of_pos (div_pos hr₀ hL)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hInv hB.le
  refine low_undo_line hv z hd ht₀ (ht₀.trans_le htI) hu.1 hD V ?_
  intro α hα hScale
  have h₁ := hProfile hs₀ hIn.2 (high_low_free hy hw hI hu hv hSupp hα hScale)
  have h₂ := hMask hy hw hI hu hv hSupp hα hScale d F i hL hIn.2
  have h₃ := hPair d F i rfl hL hj hb hbj hℓ hb₁ W hW hy hs (hSoft.trans hWidth) hSoft
    hIn hd hdt hStrong htr htI hw hI hu hv hSupp hα hScale
  have hScaleAngular : α*t*Real.sqrt u*normAmp v ≤ weakNorm z^2 := calc
    _ ≤ α*I*Real.sqrt u*normAmp v :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left htI hα) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    _ ≤ _ := hScale
  have h₄ := hAngular d F i rfl hStep hTurn hLambda hL hj hb hbj hℓ W.saturation
    hPrice hg hs (hSoft.trans hWidth) hSoft hd hdt ht₁ hIn.1 hu hv hSupp hα hScaleAngular
  let V₀ := highOrdinaryRow d F a i hL hj hb hbj hℓ W.saturation W.slack
  let f (w : E) := V₀ w + movingOrderedWaitTaylorMassProfile c a (s * strongFree w)^2 * (R * g w)
  have h₀ := h₁.mul (((h₂.const_mul (scale i/L)).mono
    (mul_le_mul_of_nonneg_right hInv hG.le)).mul h₃)
  have h' := h₁.mul ((h₄.const_mul R).mono (mul_le_mul_of_nonneg_right hR ht₀.le))
  have hJet : HighDirectionalJets 1 (0:ℝ) (highLowDirection (α • newtonPoint v)) 0
      (fun w => f (z+w)) (D * weakNorm z^2 * t) :=
    (h₀.add h').mono (le_of_eq (by dsimp only [D,U]; ring))
  have hEq : V =ᶠ[𝓝 z] f := hSplit
  rw [hEq.fderiv_eq (𝕜 := ℝ)]
  exact (high_low_line_bounds (f := f) (x := z) hJet).2

end QG.Scalar.Fields
