import QG.Scalar.Laboratory.Newton.Flow.NewtonLowTest
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer

/-! The order-two test norm written in the physical Fourier Hilbert space. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Boson Scattering Canonical.BH.RegularFlow Geometry.Dirichlet
open private weakHilbert weakNorm weakNorm_physical from
  QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private weakHilbert_coordinates from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private trialAmplitude_x_zero from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinColumns
open private coordinates_ae from QG.Scalar.Geometry.Flow.CutFlowMultiplier

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

/-- The weak Fourier amplitude weighted by one plus the square of
frequency divided by the test scale. -/
def newtonTestPhase (s : ℝ) (x : ↥freeSpace) : HilbertPhase :=
  (s⁻¹)^2 • phaseEquiv.symm x.val + (1 - (s⁻¹)^2) • weakHilbert x

theorem newton_test_phase_ae (s : ℝ) (x : ↥freeSpace) (i : Component) :
    ⇑((newtonTestPhase s x).ofLp i) =ᵐ[volume]
      fun k => ((1 + (‖k‖/s)^2 : ℝ) : ℂ) * (weakHilbert x).ofLp i k := by
  obtain ⟨v, hv, hCoords⟩ := freeSpace_realize x.property
  rw [← (Subtype.ext hCoords : trialStrongPoint hv = x)]
  let p := weakHilbert (trialStrongPoint hv)
  let q := coordinates 2 v i
  change ⇑((s⁻¹)^2 • q + (1 - (s⁻¹)^2) • p.ofLp i) =ᵐ[volume]
    fun k => ((1 + (‖k‖/s)^2 : ℝ) : ℂ) * p.ofLp i k
  filter_upwards [Lp.coeFn_add ((s⁻¹)^2 • q) ((1 - (s⁻¹)^2) • p.ofLp i),
    Lp.coeFn_smul ((s⁻¹)^2) q, Lp.coeFn_smul (1 - (s⁻¹)^2) (p.ofLp i),
    weakHilbert_coordinates hv i, coordinates_ae hv i] with k hAdd hq hp hWeak hStrong
  change p.ofLp i k = v k i at hWeak
  change q k = xWeight 2 v k i at hStrong
  rw [hAdd, Pi.add_apply, hq, hp]
  simp only [Pi.smul_apply, hWeak, hStrong]
  simp only [xWeight, weightedAmp, Pi.smul_apply, Complex.real_smul, bracket,
    Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖k‖^2), Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_div]
  ring

/-- The scaled Hilbert norm agrees with the physical norm of the
weighted representative. The latter is a genuine amplitude. -/
theorem newton_test_phase_physical (s : ℝ) {v : Amp} (hv : X 2 v) :
    let w := weightedAmp v (fun k => 1 + (‖k‖/s)^2)
    Amplitude w ∧ ‖newtonTestPhase s (newtonPoint v)‖ = normAmp w := by
  intro w
  rw [newton_point_eq hv]
  let p := newtonTestPhase s (trialStrongPoint hv)
  have hRep (i : Component) : ⇑(p.ofLp i) =ᵐ[volume] fun k => w k i := by
    filter_upwards [newton_test_phase_ae s (trialStrongPoint hv) i, weakHilbert_coordinates hv i]
      with k hk hWeak
    rw [hk, hWeak]
    rfl
  have hw : Amplitude w := by
    refine ⟨fun i => (memLp_congr_ae (hRep i)).mp (Lp.memLp _), ?_⟩
    filter_upwards [(amplitude_norm_of_X hv).1.2] with k hk
    simpa only [w, weightedAmp, Complex.coe_smul] using
      screen_smul ((1 + (‖k‖/s)^2 : ℝ) : ℂ) hk
  have hCoords : p = phaseEquiv.symm (coordinates 0 w) := by
    ext i : 1
    apply Lp.ext
    change ⇑(p.ofLp i) =ᵐ[volume] ⇑(coordinates 0 w i)
    refine (hRep i).trans ((coordinates_ae (trialAmplitude_x_zero hw) i).symm.mono ?_)
    intro k hk
    simpa only [xWeight, weightedAmp, pow_zero, one_smul] using hk
  refine ⟨hw, ?_⟩
  change ‖p‖ = normAmp w
  rw [hCoords]
  apply (sq_eq_sq₀ (norm_nonneg _) (show 0 ≤ normAmp w from Real.sqrt_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  change trialFreeColumnEnergy (coordinates 0 w) = _
  rw [trialFreeColumnEnergy_physical hw, pair_norm_sq hw, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- On the ball of radius u, the scale-S order-two test weight is
at most two whenever S is at least u. -/
theorem newton_test_phase_low {u S : ℝ} {v : Amp} (hu : 0 < u) (hUS : u ≤ S)
    (hv : X 2 v) (hSupport : ∀ k : Space3, u ≤ ‖k‖ → v k = 0) :
    ‖newtonTestPhase S (newtonPoint v)‖ ≤ 2 * normAmp v := by
  rw [newton_point_eq hv, ← weakNorm_physical hv]
  let x := trialStrongPoint hv
  let p := newtonTestPhase S x
  let q := weakHilbert x
  change ‖p‖ ≤ 2 * ‖q‖
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [newton_test_phase_ae S x i, weakHilbert_coordinates hv i] with k hp hq
  change q.ofLp i k = v k i at hq
  rw [hp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hq]
  by_cases hk : u ≤ ‖k‖
  · simp [hSupport k hk]
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hRatio : ‖k‖/S ≤ 1 := (div_le_iff₀ (hu.trans_le hUS)).mpr
      (by simpa only [one_mul] using (lt_of_not_ge hk).le.trans hUS)
    have hNonneg : 0 ≤ ‖k‖/S := div_nonneg (norm_nonneg _) (hu.trans_le hUS).le
    nlinarith only [pow_le_pow_left₀ hNonneg hRatio 2]

end QG.Scalar.Laboratory
