import QG.Scalar.Laboratory.Newton.Flow.NewtonLowSlope
import QG.Scalar.Laboratory.Newton.Flow.NewtonMassCut

/-! The directional low-frequency bound for the moving mass cut times a row. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Scattering
open QG.Scalar.Geometry.Dirichlet (freeSpace)
open private strongFree strongFree_hasFDerivAt from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- The mass profile and its derivative preserve the row's low-frequency test bound. -/
theorem newton_cut_low (c : Constants) {a K M : ℝ} (ha : 0 < a) (hK : 0 ≤ K) (hM : 0 ≤ M) :
    ∃ C ≥ (0:ℝ), ∀ {u : ℝ}, u ∈ Ioc (0:ℝ) 1 → ∀ {y v : Amp}, X 2 y →
        Amplitude (weightAmp newtonInverseFrequency y) →
        X 2 v → (∀ k, u ≤ ‖k‖ → v k = 0) →
      ∀ {f : ↥freeSpace → ℝ}, |f (newtonPoint y)| ≤ M →
      NewtonLowSlope (newtonPoint y) (newtonPoint v) f (K * newtonLowPrice u y v) →
      NewtonLowSlope (newtonPoint y) (newtonPoint v)
        (fun z => newtonMassCut c a (strongFree z) * f z) (C * newtonLowPrice u y v) := by
  obtain ⟨B₀, hB₀, hValue⟩ := newton_mass_cut_jet_bound c 0
  obtain ⟨B₁, hB₁, hDeriv⟩ := newton_mass_cut_jet_bound c 1
  let P := B₀ / a^2
  let Q := B₁ / a^3
  have hP : 0 ≤ P := div_nonneg hB₀.le (pow_nonneg ha.le _)
  have hQ : 0 ≤ Q := div_nonneg hB₁.le (pow_nonneg ha.le _)
  refine ⟨P * K + M * (2 * Q), add_nonneg (mul_nonneg hP hK) (by positivity), ?_⟩
  intro u hu y v hy hyW hv hSupport f hfVal hf
  let W := normAmp (weightAmp newtonInverseFrequency y)
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have huRoot : u ≤ Real.sqrt u := Real.le_sqrt_self_iff.mpr hu.2
  have hFree : NewtonLowSlope (newtonPoint y) (newtonPoint v) strongFree
      (2 * newtonLowPrice u y v) := by
    have hF := strongFree_hasFDerivAt (newtonPoint y)
    refine ⟨hF.differentiableAt, ?_⟩
    rw [hF.fderiv]
    calc
      _ ≤ 2 * W * u * normAmp v := newton_inverse_low hy hyW hu.1 hv hSupport
      _ ≤ 2 * (1 + W) * Real.sqrt u * normAmp v :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by norm_num))
            huRoot hu.1.le (by positivity)) (Real.sqrt_nonneg _)
      _ = _ := by unfold newtonLowPrice W; ring
  have hAt : DifferentiableAt ℝ (newtonMassCut c a) (strongFree (newtonPoint y)) :=
    (newton_mass_cut_smooth c a 1).contDiffAt.differentiableAt_one
  have hD : |deriv (newtonMassCut c a) (strongFree (newtonPoint y))| ≤ Q := by
    simpa only [iteratedDeriv_one, Real.norm_eq_abs] using hDeriv a ha (strongFree (newtonPoint y))
  have hV : |newtonMassCut c a (strongFree (newtonPoint y))| ≤ P := by
    simpa only [iteratedDeriv_zero, Real.norm_eq_abs] using hValue a ha (strongFree (newtonPoint y))
  refine ((hFree.comp hAt hD).mul hf hV hfVal).mono ?_
  exact le_of_eq (by ring)

end QG.Scalar.Laboratory
