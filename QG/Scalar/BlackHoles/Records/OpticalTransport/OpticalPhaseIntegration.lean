import QG.Scalar.BlackHoles.Barriers.RadialWaves.TrialWaveHighFrequencyOscillation
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Repeated nonstationary integration on the line with a compact
amplitude supported away from the two integration endpoints. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff Interval

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH

/-- One may iterate phase-normalized differentiation while keeping the
same spatial support. -/
def opticalPhaseAmplitude (φ : ℝ → ℝ) (A : Wave) : ℕ → Wave
  | 0 => A
  | n + 1 => deriv (fun x => (deriv φ x)⁻¹ • opticalPhaseAmplitude φ A n x)

private theorem opticalPhaseAmplitude_support (φ : ℝ → ℝ) (A : Wave) (n : ℕ) :
    tsupport (opticalPhaseAmplitude φ A n) ⊆ tsupport A := by
  induction n with
  | zero => exact subset_rfl
  | succ n hn =>
    apply closure_minimal _ isClosed_closure
    intro z hz
    by_contra hnz
    have he : (fun x => (deriv φ x)⁻¹ • opticalPhaseAmplitude φ A n x) =ᶠ[𝓝 z]
        (fun _ => 0) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnz] with x hx
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hn h)), smul_zero]
    exact hz ((hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq he).deriv

private theorem opticalPhaseAmplitude_smooth {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hne : ∀ x, deriv φ x ≠ 0) {A : Wave} (hA : ContDiff ℝ ∞ A) (n : ℕ) :
    ContDiff ℝ ∞ (opticalPhaseAmplitude φ A n) := by
  have hp : ContDiff ℝ ∞ (deriv φ) := ContDiff.deriv' (by simpa using hφ)
  induction n with
  | zero => exact hA
  | succ n hn =>
    have hf : ContDiff ℝ ∞ (fun x => (deriv φ x)⁻¹ • opticalPhaseAmplitude φ A n x) :=
      (hp.inv hne).smul hn
    exact ContDiff.deriv' (by simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using hf)

/-- The exact repeated integration-by-parts estimate has no endpoint
terms. The dependence on the frequency consists of the full inverse power. -/
theorem optical_phase_integral_bound {a b k : ℝ} (hab : a < b) (hk : 0 < k)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hne : ∀ x, deriv φ x ≠ 0)
    {A : Wave} (hA : ContDiff ℝ ∞ A) (hS : tsupport A ⊆ Ioo a b)
    (n : ℕ) {C : ℝ} (hC : ∀ x ∈ Icc a b, ‖opticalPhaseAmplitude φ A n x‖ ≤ C) :
    ‖∫ x in a..b, A x * cis (k * φ x)‖ ≤ C * (b - a) / k ^ n := by
  let J (m : ℕ) := ∫ x in a..b, opticalPhaseAmplitude φ A m x * cis (k * φ x)
  have hstep (m : ℕ) : ‖J m‖ = ‖J (m + 1)‖ / k := by
    let g := fun x => (deriv φ x)⁻¹ • opticalPhaseAmplitude φ A m x
    have hp : ContDiff ℝ ∞ (deriv φ) := ContDiff.deriv' (by simpa using hφ)
    have hg : ContDiff ℝ ∞ g := (hp.inv hne).smul (opticalPhaseAmplitude_smooth hφ hne hA m)
    have hzero {x : ℝ} (hx : x ∉ Ioo a b) : g x = 0 := by
      have hx' : x ∉ tsupport (opticalPhaseAmplitude φ A m) :=
        fun h => hx (hS (opticalPhaseAmplitude_support φ A m h))
      simp only [g, image_eq_zero_of_notMem_tsupport hx', smul_zero]
    have hparts := Barriers.trialWave_phase_integral_parts (a := a) (b := b) hk
      (fun x _ => hφ.contDiffAt (x := x)) (fun x _ => hg.contDiffAt (x := x))
    have hnormalize (x : ℝ) :
        ((deriv φ x : ℝ) : ℂ) * g x = opticalPhaseAmplitude φ A m x := by
      simp only [g, Complex.real_smul]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (hne x), Complex.ofReal_one, one_mul]
    simp only [hnormalize, hzero (x := a) (by simp), hzero (x := b) (by simp),
      zero_mul, sub_zero, zero_sub] at hparts
    change J m = (Complex.I * (k : ℂ))⁻¹ * (-J (m + 1)) at hparts
    rw [hparts, norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul, norm_neg,
      Complex.norm_real, Real.norm_of_nonneg hk.le, div_eq_mul_inv, mul_comm]
  have hresult (m : ℕ) : ‖J 0‖ = ‖J m‖ / k ^ m := by
    induction m with
    | zero => simp
    | succ m hm =>
      rw [hm, hstep m, div_div, pow_succ, mul_comm k]
  change ‖J 0‖ ≤ _
  rw [hresult]
  apply div_le_div_of_nonneg_right _ (pow_nonneg hk.le _)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := fun x => opticalPhaseAmplitude φ A n x * cis (k * φ x)) (C := C) (by
      intro x hx
      rw [norm_mul, cis, Complex.norm_exp_I_mul_ofReal, mul_one]
      exact hC x (by simpa only [uIcc_of_le hab.le] using uIoc_subset_uIcc hx))
  exact hi.trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hab.le)])

end QG.Scalar.Records
