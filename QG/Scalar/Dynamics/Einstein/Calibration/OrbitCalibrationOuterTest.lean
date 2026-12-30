import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationOuterLimit

/-! A weighted Cauchy–Schwarz estimate for the open exterior slot. -/

noncomputable section

open MeasureTheory
open scoped BigOperators Classical ComplexConjugate

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Scattering Scattering.ParticleCalibration
open private orbit_outer_pair_self from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationOuterLimit

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem orbit_outer_pair_nonneg {j : ℕ} (t : Index j) (z : Amp) (p : Space3) :
    0 ≤ orbitOuterPair t z z p := by
  rw [orbit_outer_pair_self]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem orbit_outer_pair_cauchy {j : ℕ} (t : Index j) (v z : Amp) (p : Space3) :
    |orbitOuterPair t v z p| ≤
      Real.sqrt (orbitOuterPair t v v p) * Real.sqrt (orbitOuterPair t z z p) := by
  rw [orbit_outer_pair_self t v, orbit_outer_pair_self t z]
  calc
    _ ≤ ∑ a : Component, ‖orbitOuterFourier t v a p‖ * ‖orbitOuterFourier t z a p‖ := by
      unfold orbitOuterPair
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      simpa only [norm_mul, Complex.norm_conj] using
        Complex.abs_re_le_norm (conj (orbitOuterFourier t v a p) * orbitOuterFourier t z a p)
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _

theorem orbit_outer_sum_cauchy (j : ℕ) (v z : Amp) (p : Space3) :
    |orbitOuterSum j v z p| ≤ Real.sqrt (orbitOuterSum j v v p) * Real.sqrt (orbitOuterSum j z z p) := by
  calc
    _ ≤ ∑ t : Index j, |orbitOuterPair t v z p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t : Index j, Real.sqrt (orbitOuterPair t v v p) * Real.sqrt (orbitOuterPair t z z p) :=
      Finset.sum_le_sum fun t _ => orbit_outer_pair_cauchy t v z p
    _ ≤ Real.sqrt (∑ t : Index j, Real.sqrt (orbitOuterPair t v v p) ^ 2) *
        Real.sqrt (∑ t : Index j, Real.sqrt (orbitOuterPair t z z p) ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
    _ = _ := by
      simp only [orbitOuterSum, Real.sq_sqrt (orbit_outer_pair_nonneg _ _ _)]

/-- The exterior mixed density tested against a bounded measurable function is integrable
and costs the square root of the diagonal second moment. -/
theorem orbit_outer_sum_test_bound (j : ℕ) {v z : Amp} (hv : Amplitude v) (hz : Amplitude z)
    {g : Space3 → ℝ} (hgm : AEStronglyMeasurable g volume) {G : ℝ} (hg : ∀ᵐ p ∂volume, |g p| ≤ G) :
    Integrable (fun p => |orbitOuterSum j v z p| * |g p|) ∧
      (∫ p, |orbitOuterSum j v z p| * |g p|) ≤
        normAmp v * Real.sqrt (∫ p, orbitOuterSum j z z p * (g p)^2) := by
  let a (p : Space3) := Real.sqrt (orbitOuterSum j v v p)
  let b (p : Space3) := Real.sqrt (orbitOuterSum j z z p) * |g p|
  have ha₀ (p : Space3) : 0 ≤ a p := Real.sqrt_nonneg _
  have hb₀ (p : Space3) : 0 ≤ b p := mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  have hZ := orbit_outer_sum_integrable j hz hz
  have hV := orbit_outer_sum_integrable j hv hv
  have hCross := orbit_outer_sum_integrable j hv hz
  have hGAbs : AEStronglyMeasurable (fun p => |g p|) volume := by
    simpa only [Real.norm_eq_abs] using hgm.norm
  have hASq (p : Space3) : a p ^ 2 = orbitOuterSum j v v p :=
    Real.sq_sqrt (orbit_outer_sum_nonneg j v p)
  have hBSq (p : Space3) : b p ^ 2 = orbitOuterSum j z z p * (g p)^2 := by
    simp only [b, mul_pow, sq_abs, Real.sq_sqrt (orbit_outer_sum_nonneg j z p)]
  have hBInt : Integrable (fun p => orbitOuterSum j z z p * (g p)^2) := by
    let M := max 0 G
    refine (hZ.mul_const (M^2)).mono' (hZ.aestronglyMeasurable.mul (hgm.pow 2)) ?_
    filter_upwards [hg] with p hp
    rw [Real.norm_of_nonneg (mul_nonneg (orbit_outer_sum_nonneg j z p) (sq_nonneg _))]
    apply mul_le_mul_of_nonneg_left _ (orbit_outer_sum_nonneg j z p)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (g p)) (hp.trans (le_max_right 0 G)) 2
  have ha : MemLp a 2 volume := by
    have hMa : AEStronglyMeasurable a volume :=
      Real.continuous_sqrt.comp_aestronglyMeasurable hV.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hMa).mpr (hV.congr (ae_of_all _ fun p => ?_))
    change orbitOuterSum j v v p = ‖a p‖ ^ 2
    rw [Real.norm_of_nonneg (ha₀ p), hASq]
  have hb : MemLp b 2 volume := by
    have hMb : AEStronglyMeasurable b volume :=
      (Real.continuous_sqrt.comp_aestronglyMeasurable hZ.aestronglyMeasurable).mul hGAbs
    refine (memLp_two_iff_integrable_sq_norm hMb).mpr (hBInt.congr (ae_of_all _ fun p => ?_))
    change orbitOuterSum j z z p * (g p)^2 = ‖b p‖ ^ 2
    rw [Real.norm_of_nonneg (hb₀ p), hBSq]
  have hDom (p : Space3) : |orbitOuterSum j v z p| * |g p| ≤ a p * b p := by
    rw [show a p * b p = (Real.sqrt (orbitOuterSum j v v p) *
      Real.sqrt (orbitOuterSum j z z p)) * |g p| by simp only [a, b, mul_assoc]]
    exact mul_le_mul_of_nonneg_right (orbit_outer_sum_cauchy j v z p) (abs_nonneg _)
  have hCrossAbs : AEStronglyMeasurable (fun p => |orbitOuterSum j v z p|) volume := by
    simpa only [Real.norm_eq_abs] using hCross.aestronglyMeasurable.norm
  have hMeas : AEStronglyMeasurable (fun p => |orbitOuterSum j v z p| * |g p|) volume :=
    hCrossAbs.mul hGAbs
  have hAB := ha.integrable_mul hb
  have hInt : Integrable (fun p => |orbitOuterSum j v z p| * |g p|) :=
    hAB.mono' hMeas <| ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      exact hDom p
  refine ⟨hInt, ?_⟩
  calc
    _ ≤ ∫ p, a p * b p := integral_mono_ae hInt hAB (ae_of_all _ hDom)
    _ ≤ Real.sqrt (∫ p, a p ^ 2) * Real.sqrt (∫ p, b p ^ 2) :=
      integral_mul_le_sqrt_integral_sq_mul ha hb ha₀ hb₀
    _ ≤ _ := by
      simp only [hASq, hBSq]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      exact (Real.sqrt_le_sqrt (orbit_outer_sum_mass_le j hv)).trans_eq
        (Real.sqrt_sq (Real.sqrt_nonneg _))

end QG.Scalar.Dynamics.Einstein
