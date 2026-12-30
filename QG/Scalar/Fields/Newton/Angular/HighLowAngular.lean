import QG.Scalar.Fields.Newton.Angular.HighLowAngularSupport
import QG.Scalar.Fields.Newton.Angular.HighLowLine
import QG.Scalar.Fields.Newton.Angular.HighAngularPrice
import QG.Scalar.Fields.Newton.Angular.HighAngularWord
import QG.Scalar.Fields.Newton.Angular.HighAngularGradient

/-! The angular price pays a low test above the ramp and the
derivative vanishes below it. No inverse-frequency hypothesis
on the moving state is needed for this part. -/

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
open QG.Scalar.Integration.RegisteredContinuation (coneJetPrice coneJetPrice_pos)
open private weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private weak_multilinear_bound from QG.Scalar.Fields.Newton.Angular.HighAngularGradient

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

private abbrev E := ↥freeSpace

private theorem angular_test_zero {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    {p v : E} (h : ∀ t : ℝ, g (p + t • v) = g p) :
    fderiv ℝ g p v = 0 := by
  have hl : HasDerivAt (fun r : ℝ => p + r • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
  have hd : HasDerivAt (fun r : ℝ => g (p + r • v)) (fderiv ℝ g p v) 0 :=
    (hg.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  simp only [h] at hd
  exact hd.unique (hasDerivAt_const _ _)

theorem high_low_angular (c : Constants) {a : ℝ} (ha : 0 < a) :
    let K := 4*c.length^2/c.mass/(a/8)
    ∀ᶠ j : ℕ in atTop,
    ∀ {M : UpperMesh} (d : Design c M) (F : Profiles) (i : ℕ),
      d.windows.stage (scale i) = j →
      F.step = trialProfiles.step → F.turn = trialProfiles.turn → F.lambda = trialProfiles.lambda →
    ∀ {L : ℝ} (hL : 0 < L) (hj : 3 ≤ d.windows.stage (scale i)) {b ℓ : ℝ}
      (hb : 0 < b) (hbj : b ≤ (d.windows.stage (scale i):ℝ)^18) (hℓ : 0 < ℓ) (P : ℝ[X]),
      HighAngularPrice c a hj hb hbj hℓ P (F.epsilon (d.windows.stage (scale i))) →
      let s := L/scale i
      let g := highAngularRow d F a i hL hj hb hbj hℓ P
      ContDiff ℝ ∞ g → 1 ≤ s → s ≤ ℓ → s ≤ K*(j:ℝ)^2 →
      ∀ {x : E} {t u α : ℝ}, 0 < weakNorm x → weakNorm x ≤ t → t ≤ 1 →
      c.mass*a/2 ≤ s * weakNorm x^2 → u ∈ Ioc (0:ℝ) 1 → ∀ {v : Amp}, X 2 v →
      (∀ k, u ≤ ‖k‖ → v k = 0) → 0 ≤ α → α*t*Real.sqrt u*normAmp v ≤ weakNorm x^2 →
        HighDirectionalJets 1 (0:ℝ) (highLowDirection (α • newtonPoint v)) 0 (fun z => g (x+z)) t := by
  intro K
  have hm := planck_pos c
  have hc : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hK : 0 < K := by unfold K; positivity
  have hA : 0 < c.mass*a/2 := by positivity
  filter_upwards [high_angular_word_absorption hA hK] with j hPay
  intro M d F i hi hStep hTurn hLambda L hL hj b ℓ hb hbj hℓ P hPrice
    s g hg hs hWidth hSoft x t u α hd hdt ht hShell hu v hv hSupp hα hScale
  subst j
  let j := d.windows.stage (scale i)
  have ht₀ : 0 < t := hd.trans_le hdt
  have hd₁ : weakNorm x ≤ 1 := hdt.trans ht
  obtain ⟨N,⟨_,hN⟩,h⟩ := hPrice.2.2
  let q := coneJetPrice j * ((1+(N:ℝ))^(2*j))⁻¹
  have hq : 0 < q := by unfold q; positivity [coneJetPrice_pos j]
  have hTests : ∀ k ≤ 3, ∀ w : Fin k → E, (∀ l, weakNorm (w l) ≤ 1) →
      |iteratedFDeriv ℝ k g x w| ≤ q :=
    (h d F hStep hTurn hLambda i rfl hL hSoft).2 x hd₁
  have hCap : (1+(N:ℝ))*q ≤ weakNorm x^4 := by
    simpa only [pow_one] using hPay (zero_lt_one.trans_le hs) hd hShell hSoft N 1
      (by omega)
  have hPower : weakNorm x^4 ≤ weakNorm x :=
    pow_le_of_le_one hd.le hd₁ (by decide)
  have hValue : |g x| ≤ q := by
    simpa only [iteratedFDeriv_zero_apply] using hTests 0 (by decide) Fin.elim0 (fun l => Fin.elim0 l)
  have hUnit : (1+(N:ℝ))*q ≤ weakNorm x := hCap.trans hPower
  have hSmall : q ≤ t :=
    (le_mul_of_one_le_left hq.le (le_add_of_nonneg_right (Nat.cast_nonneg _))).trans
      (hUnit.trans hdt)
  refine high_low_line.mpr ⟨hg,hValue.trans hSmall,?_⟩
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_nonneg hα]
  rcases lt_or_ge ((1+(N:ℝ))*u) 1 with hLow | hHigh
  · have hTiny := (mul_le_mul_of_nonneg_right
      (hN.trans (le_add_of_nonneg_left zero_le_one)) hu.1.le).trans_lt hLow
    have hZero : fderiv ℝ g x (newtonPoint v) = 0 :=
      angular_test_zero hg (high_low_angular_shift d F a i hL hj hb hbj hℓ P
        hs hWidth hu.1 hTiny hv hSupp x)
    rw [hZero,abs_zero,mul_zero]
    exact ht₀.le
  have hqu : q ≤ u := le_of_mul_le_mul_left ((hUnit.trans hd₁).trans hHigh) (by positivity)
  have hRoot : u ≤ Real.sqrt u :=
    Real.le_sqrt_of_sq_le (by nlinarith only [hu.1,hu.2])
  have hSlope : |fderiv ℝ g x (newtonPoint v)| ≤ q * normAmp v := by
    have hD := weak_multilinear_bound (iteratedFDeriv ℝ 1 g x) hq.le
      (hTests 1 (by decide)) (fun _ => newtonPoint v)
    simpa only [iteratedFDeriv_one_apply, Fin.prod_univ_one, newton_point_eq hv,
      weakNorm_physical] using hD
  refine le_of_mul_le_mul_right ?_ ht₀
  calc
    _ ≤ α * (Real.sqrt u * normAmp v) * t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hSlope.trans
        (mul_le_mul_of_nonneg_right (hqu.trans hRoot) (Real.sqrt_nonneg _))) hα) ht₀.le
    _ = α*t*Real.sqrt u*normAmp v := by ring
    _ ≤ weakNorm x^2 := hScale
    _ ≤ t*t := by simpa only [pow_two] using pow_le_pow_left₀ hd.le hdt 2

end QG.Scalar.Fields
