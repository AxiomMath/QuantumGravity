import QG.Scalar.Fields.Newton.Angular.HighLowPhysical
import QG.Scalar.Fields.Newton.Angular.HighWindowOperators
import QG.Scalar.Laboratory.Newton.Flow.NewtonTaperTail
import QG.Scalar.Laboratory.Newton.Densities.NewtonTestLocalizer

/-! Quadratic Taylor tests for the rescaled installed window and vanishing
below its lower ramp. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open QG.Scalar.Geometry (dilatedEnergy)
open Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private trialFourierScale from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedFourier
open private weakHilbert weakNorm weakNorm_nonneg weakPair_abs
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private remainderGrad from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- The pulled-back lower taper kills an input below the ramp at every center,
both in screened localization and in inverse Fourier evaluation. -/
theorem high_low_taper_zero (c : Constants) (F : Profiles) {j : ℕ} (hj : 3 ≤ j)
    {q : ℝ} (hq : 1 ≤ q) {ℓ : ℝ} (hℓ : 0 < ℓ) {s : ℝ} (hs : 1 ≤ s) (hsℓ : s ≤ ℓ)
    {u : ℝ} (hEdge : c.length * u * Real.exp ((j : ℝ) ^ 4) < 1)
    {v : Amp} (hv : X 2 v) (hSupport : ∀ k, u ≤ ‖k‖ → v k = 0) (b : Space3) :
    let L := highWindowOperators c F j hj hq ℓ hℓ (zero_lt_one.trans_le hs)
    L.localize b (newtonPoint v) = 0 ∧ L.wave b (newtonPoint v) = 0 := by
  intro L
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  constructor
  · have hvScaled := (dilatedEnergy_X_of_pos hs₀ hv).1
    have hSupportScaled (k : Space3) (hk : u / s ≤ ‖k‖) : dilatedEnergy s v k = 0 := by
      have hsk : u ≤ ‖s • k‖ := by
        rw [norm_smul, Real.norm_of_nonneg hs₀.le, mul_comm]
        exact (div_le_iff₀ hs₀).mp hk
      funext i
      simp only [dilatedEnergy, hSupport _ hsk, Pi.zero_apply, mul_zero]
    have hEdgeScaled : c.length * (u / s) * Real.exp ((j : ℝ) ^ 4) < 1 := calc
      _ = (c.length * u * Real.exp ((j : ℝ) ^ 4)) / s := by ring
      _ < 1 := (div_lt_iff₀ hs₀).mpr (by simpa only [one_mul] using hEdge.trans_le hs)
    have hZero := newton_taper_localize_zero c F hj hq hℓ (hs.trans hsℓ)
      hEdgeScaled hvScaled hSupportScaled (s • b)
    rw [newton_point_eq hvScaled, ← newtonPhaseDilation_apply hs₀ hv, ← newton_point_eq hv,
      high_center_localize_dilation (newtonEdgeOperators c F j hj hq ℓ hℓ) L hs₀,
      inv_smul_smul₀ hs₀.ne'] at hZero
    have hInverse : newtonPhaseDilation (inv_pos.mpr hs₀)
        (newtonPhaseDilation hs₀ (L.localize b (newtonPoint v))) = L.localize b (newtonPoint v) :=
      DFunLike.congr_fun (newtonPhaseDilation_inverse hs₀) _
    simpa only [hZero, map_zero] using hInverse.symm
  · rw [newton_point_eq hv]
    apply PiLp.ext
    intro i
    rw [L.wave_apply b hv i]
    have hIntegrand : (fun k : Space3 => cis ⟪b, k⟫_ℝ *
        ((trialThetaAtLowerEdge F j q (omega c 1 (s⁻¹ • k)) : ℂ) * v k i)) =
        fun _ => 0 := by
      funext k
      by_cases hk : u ≤ ‖k‖
      · simp only [hSupport k hk, Pi.zero_apply, mul_zero]
      · have hScaled : ‖s⁻¹ • k‖ ≤ u := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs₀.le)]
          exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hs)).trans
            (lt_of_not_ge hk).le
        have hArg : omega c 1 (s⁻¹ • k) * Real.exp ((j : ℝ) ^ 4) ≤ q := calc
          _ ≤ c.length * u * Real.exp ((j : ℝ) ^ 4) := by
            rw [omega, one_mul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hScaled (Real.sqrt_nonneg _)) (Real.exp_pos _).le
          _ ≤ q := hEdge.le.trans hq
        rw [trialThetaAtLowerEdge,
          F.stepLower _ ((div_le_iff₀ (zero_lt_one.trans_le hq)).mpr (by rwa [one_mul]))]
        simp only [zero_mul, Complex.ofReal_zero, mul_zero]
    rw [hIntegrand, integral_zero, mul_zero]
    rfl

private theorem low_taper_pair (c : Constants) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ {j : ℕ}, 3 ≤ j →
      ∀ {u S A t : ℝ}, 0 < u → u ≤ S → S ≤ 1 →
      1 ≤ c.length * u * Real.exp ((j : ℝ) ^ 4) →
      0 < t → t ≤ r → Real.exp (-((j : ℝ) ^ 4) / 2) ≤ t ^ 2 →
      ∀ {z x : ↥freeSpace}, ‖z‖ ≤ t → NewtonTestBound u S A x →
        |trialWeakPhasePair (remainderGrad c (j ^ 4 - 2) z) x| ≤
          C * t ^ 2 * Real.sqrt u * A := by
  obtain ⟨r, P, hr, hP, physical⟩ := high_low_physical c
  obtain ⟨δ, D, hδ, hD, tail⟩ := newton_gradient_tail c
  let B := D * Real.sqrt c.length
  let W := ‖weakHilbert‖
  have hB : 0 ≤ B := mul_nonneg hD.le (Real.sqrt_nonneg _)
  have hW : 0 ≤ W := norm_nonneg weakHilbert
  refine ⟨min r δ, 3 * P + 2 * W * B, lt_min hr hδ, by positivity, ?_⟩
  intro j hj u S A t hu hUS hS hEdge ht htr hExp z x hz hx
  let G := (trialEinsteinPhysicalGradient c).gradient
  let R := remainderGrad c (j ^ 4 - 2) z - G z
  let a := (j : ℝ) ^ 4
  have hUndo : Real.exp (-a) * Real.exp a = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hFreq : Real.exp (-a) ≤ c.length * u :=
    le_of_mul_le_mul_right (hUndo.trans_le hEdge) (Real.exp_pos a)
  have hSquare : Real.exp (-a / 2) * Real.exp (-a / 2) = Real.exp (-a) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hRoot : Real.exp (-a / 2) ≤ Real.sqrt c.length * Real.sqrt u := by
    have hLength : 0 ≤ c.length := Real.sqrt_nonneg _
    rw [← Real.sqrt_mul hLength]
    have hSq : Real.exp (-a / 2) ^ 2 ≤ c.length * u := by rwa [pow_two, hSquare]
    simpa only [Real.sqrt_sq (Real.exp_pos _).le] using Real.sqrt_le_sqrt hSq
  have hR : ‖R‖ ≤ B * t ^ 2 * Real.sqrt u := calc
    _ ≤ D * Real.exp (-a) := tail hj z (hz.trans (htr.trans (min_le_right _ _)))
    _ = D * (Real.exp (-a / 2) * Real.exp (-a / 2)) := by rw [hSquare]
    _ ≤ D * (t ^ 2 * (Real.sqrt c.length * Real.sqrt u)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hExp hRoot (Real.exp_pos _).le (sq_nonneg _)) hD.le
    _ = _ := by dsimp only [B]; ring
  have hA : 0 ≤ A := (norm_nonneg _).trans hx.2
  have hWeak : weakNorm x ≤ A :=
    hx.1.trans (mul_le_of_le_one_left hA ((div_le_one (hu.trans_le hUS)).mpr hUS))
  obtain ⟨σ, hσ, hd⟩ := hx.dilate hu hUS hS
  have hG : |trialWeakPhasePair (G z) x| ≤ 3 * P * t ^ 2 * Real.sqrt u * A := calc
    _ ≤ P * ‖z‖ ^ 2 * ‖newtonPhaseDilation hσ x‖ :=
      physical z (hz.trans (htr.trans (min_le_left _ _))) hσ x
    _ ≤ P * t ^ 2 * (3 * Real.sqrt u * A) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) hP.le)
        hd (norm_nonneg _) (mul_nonneg hP.le (sq_nonneg _))
    _ = _ := by ring
  have hRPair : |trialWeakPhasePair R x| ≤ 2 * W * B * t ^ 2 * Real.sqrt u * A := calc
    _ ≤ 2 * (‖weakHilbert R‖ * weakNorm x) := weakPair_abs R x
    _ ≤ 2 * ((W * (B * t ^ 2 * Real.sqrt u)) * A) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul ((weakHilbert.le_opNorm R).trans (mul_le_mul_of_nonneg_left hR hW))
          hWeak (weakNorm_nonneg _) (by positivity)) (by norm_num)
    _ = _ := by ring
  rw [show remainderGrad c (j ^ 4 - 2) z = G z + R by unfold R; abel, map_add, add_apply]
  exact (abs_add_le _ _).trans ((add_le_add hG hRPair).trans_eq (by ring))

/-- The quadratic Taylor bound and the free pairing use the same localized
low-frequency input, uniformly over the rescaled installed widths. -/
theorem high_low_taper (c : Constants) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ (F : Profiles) (j : ℕ) (hj : 3 ≤ j) {q : ℝ} (hq : 1 ≤ q)
        (ℓ : ℝ) (hℓ : 0 < ℓ) {s : ℝ} (hs : 1 ≤ s), s ≤ ℓ →
      let L := highWindowOperators c F j hj hq ℓ hℓ (zero_lt_one.trans_le hs)
      ∀ {u : ℝ}, u ∈ Ioc (0 : ℝ) 1 → ∀ {y v : Amp}, X 2 y →
        Amplitude (weightAmp newtonInverseFrequency y) →
        X 2 v → (∀ k, u ≤ ‖k‖ → v k = 0) →
      ∀ b : Space3,
        let z := L.localize b (newtonPoint y)
        let x := L.localize b (newtonPoint v)
        ∀ {t : ℝ}, 0 < t → t ≤ r → Real.exp (-((j : ℝ) ^ 4) / 2) ≤ t ^ 2 → ‖z‖ ≤ t →
        |trialWeakPhasePair (remainderGrad c (j ^ 4 - 2) z) x| ≤
          C * t ^ 2 * Real.sqrt u * normAmp v ∧
        |trialWeakPhasePair z x| ≤ C * normAmp (weightAmp newtonInverseFrequency y) *
          Real.sqrt u * normAmp v := by
  obtain ⟨r, D, hr, hD, test⟩ := low_taper_pair c
  obtain ⟨K, hK, localize⟩ := newton_test_localizer
  let C := max (D * K) (4 * K ^ 2)
  have hC : 0 < C := (mul_pos hD hK).trans_le (le_max_left _ _)
  refine ⟨r, C, hr, hC, ?_⟩
  intro F j hj q hq ℓ hℓ s hs hsℓ L u hu y v hy hw hv hSupport b z x t ht htr hExp hz
  have hv₀ : 0 ≤ normAmp v := Real.sqrt_nonneg _
  have hw₀ : 0 ≤ normAmp (weightAmp newtonInverseFrequency y) := Real.sqrt_nonneg _
  have hs₀ := zero_lt_one.trans_le hs
  have hWidth : 1 ≤ ℓ / s := (le_div_iff₀ hs₀).mpr (by rwa [one_mul])
  have hS := max_le hu.2 (inv_le_one_of_one_le₀ hWidth)
  have hUS := le_max_left u (ℓ / s)⁻¹
  obtain ⟨hθ, hθ₁, hθR, hθ', hθ'₁, _⟩ := high_window_taper_hypotheses c F j hj hq hs₀
  obtain ⟨loc, adj⟩ := localize L hWidth hθ hθ₁ hθR hθ' hθ'₁ hu b
  have hx := loc hv hSupport
  constructor
  · by_cases h : 1 ≤ c.length * u * Real.exp ((j : ℝ) ^ 4)
    · refine (test hj hu.1 hUS hS h ht htr hExp hz hx).trans ?_
      rw [show D * t ^ 2 * Real.sqrt u * (K * normAmp v) =
        (D * K) * t ^ 2 * Real.sqrt u * normAmp v by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg t)) (Real.sqrt_nonneg _)) hv₀
    · have hzero : x = 0 := (high_low_taper_zero c F hj hq hℓ hs hsℓ
        (lt_of_not_ge h) hv hSupport b).1
      rw [hzero, map_zero, abs_zero]
      positivity
  · obtain ⟨w, hAdj, hBound⟩ := adj hx
    rw [hAdj]
    refine (hBound.pair hu.1 hUS hS hy hw).trans ?_
    calc
      _ = 4 * K ^ 2 * normAmp (weightAmp newtonInverseFrequency y) * Real.sqrt u * normAmp v := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hw₀) (Real.sqrt_nonneg _)) hv₀

end QG.Scalar.Fields
