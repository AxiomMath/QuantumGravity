import QG.Scalar.Fields.Newton.Angular.HighAngularProduct
import QG.Scalar.Fields.Newton.Angular.HighAngularWords
import QG.Scalar.Fields.Newton.Angular.HighPriceCut
import QG.Scalar.Fields.Newton.Angular.HighRowAddition

/-! The contribution of the angular correction to the full symmetrizer.
The mass multiplier costs three normalized derivatives. The angular
price pays for these and for the extra spatial derivative in the equation. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory Scattering Geometry.Dirichlet
open QG.Scalar.Geometry (lower_X xNorm_nonneg)
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakNorm weakNorm_nonneg weakNorm_physical
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private abbrev E := ↥freeSpace

private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

theorem HighPhasePrice.smooth {Z : Set E} {f : E → ℝ} (h : HighPhasePrice Z f) :
    ContDiff ℝ ∞ f := by
  apply contDiff_infty_iff_fderiv.mpr
  refine ⟨fun x => (h.1 x).differentiableAt, ?_⟩
  rw [show fderiv ℝ f = trialWeakPhasePair ∘ newtonGradient f from
    funext fun x => (h.1 x).fderiv]
  exact trialWeakPhasePair.contDiff.comp h.2.1

/-- The same physical angular term supplies the weak Hessian and both
spatial word estimates. All constants are independent of the cutoff. -/
theorem high_angular_estimate (c : Constants) {a B : ℝ} (ha : 0 < a) (hB : 0 < B)
    {m : ℕ} (hm : 6 ≤ m) :
    ∃ D > (0:ℝ), ∀ {s K : ℝ}, 1 ≤ s → |s*K| ≤ B →
      ∀ {r : ℝ}, r ≤ 1 → ∀ {g : E → ℝ},
      HighPhasePrice {z : E | ‖z‖ ≤ r ∧ s * strongFree z ≤ 2*(c.mass*a)} g →
      ∀ {y : Amp}, SmoothEnergy y → 0 < xNorm 0 y → xNorm m y ≤ 1/48 → s * xNorm 0 y ^ 2 ≤ B →
      ∀ N : ℕ, g ∘ newtonCut N = g → ∀ {q : ℝ}, 0 ≤ q →
      (1+(N:ℝ))^(m+1) * q ≤ xNorm 0 y ^ 4 →
      (∀ k ≤ 3, ∀ v : Fin k → E, (∀ i, weakNorm (v i) ≤ 1) →
        |iteratedFDeriv ℝ k g (newtonPoint y) v| ≤ q) →
      ∀ {R : ℝ}, 1 ≤ R →
      let f := fun z => movingOrderedWaitTaylorMassProfile c a (s * strongFree z)^2 * (K * g z)
      HighPhasePrice {z : E | ‖z‖ ≤ r} f ∧ HighRowEstimate m y R D (newtonGradient f) := by
  obtain ⟨A,hA,hWord⟩ := high_angular_words hm ((newton_mass_profile_smooth c ha).pow 2) hB
  obtain ⟨C,hC,hProduct⟩ := high_angular_product c ha hB
  let D := max A C
  have hCD : C ≤ D := le_max_right _ _
  refine ⟨D,hA.trans_le (le_max_left _ _),?_⟩
  intro s K hs hK r hr g hg y hy hd hTop hScale N hCut q hq hBand hTest R hR f
  have hPrice : HighPhasePrice {z : E | ‖z‖ ≤ r} f :=
    high_price_cut c ha s hr (HighPhasePrice.comp
      (show ContDiff ℝ ∞ (fun w : Unit → ℝ => K * w ()) by fun_prop)
      (f := fun _ => g) (fun _ => hg))
  let x := newtonPoint y
  have hWeak : weakNorm x = xNorm 0 y := by
    rw [show x = newtonPoint y from rfl,newton_point_eq (hy 2),weakNorm_physical,xNorm_zero_eq_normAmp]
  have hLow := (lower_X (Nat.zero_le m) (hy m)).2
  have hTest' (k : ℕ) (hk : k ≤ 3) (v : Fin k → E) (hv : ∀ i, weakNorm (v i) ≤ 1) :
      |iteratedFDeriv ℝ k g x v| ≤ weakNorm x ^ 4 := by
    rw [hWeak]
    exact (hTest k hk v hv).trans ((le_mul_of_one_le_left hq
      (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg N)))).trans hBand)
  have hK' : |K| ≤ B := by
    rw [abs_mul,abs_of_nonneg (zero_le_one.trans hs)] at hK
    exact (le_mul_of_one_le_left (abs_nonneg _) hs).trans hK
  have hProd := hProduct hs x (by rw [hWeak]; exact hd)
    (by rw [hWeak]; exact hLow.trans hTop) (by rw [hWeak]; exact hScale) hg.smooth hTest' hK'
  obtain ⟨_,hH,hT⟩ := high_angular_gradient_weak hPrice.1 hPrice.2.1 x
    (mul_nonneg hC.le (weakNorm_nonneg x)) hProd
  have hCoeff : C * weakNorm x ≤ D * xNorm m y := by
    rw [hWeak]
    exact mul_le_mul hCD hLow hd.le (hC.le.trans hCD)
  refine ⟨hPrice,?_,fun v => (hH v).trans
    (mul_le_mul_of_nonneg_right hCoeff (weakNorm_nonneg _)),?_⟩
  · exact (hWord hs hK hy (hTop.trans (by norm_num)) hScale hg.1 hg.2.1 N hCut
      hq hBand hTest).mono (le_max_left _ _)
  intro u v
  rw [iteratedFDeriv_two_apply]
  have hSmall : C * weakNorm x ≤ D :=
    hCoeff.trans (mul_le_of_le_one_right (hC.le.trans hCD) (hTop.trans (by norm_num)))
  have hU : weakNorm u ≤ R^2 * weakNorm u + ‖u‖ :=
    (le_mul_of_one_le_left (weakNorm_nonneg u) (one_le_pow₀ hR)).trans
      (le_add_of_nonneg_right (norm_nonneg _))
  exact (hT u v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hSmall hU (weakNorm_nonneg _) (hC.le.trans hCD)) (weakNorm_nonneg _))

end QG.Scalar.Fields
