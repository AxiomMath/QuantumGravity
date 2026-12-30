import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupolePlanePairing
import QG.Scalar.Measurements.Area.Multipoles.QuadrupoleEnergy

/-! The square-integrable Fourier line of the odd degree-two inverse. -/

noncomputable section
open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped ComplexConjugate ContDiff Topology

namespace QG.Scalar.Laboratory

open private quadrupole_profile_div_continuous from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleRadial
open private cutConeLine cutConeLine_integrable cutConeLine_fourier_deriv
  transform1_sq_integrable from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleEnergy
open private positive_fourier_integral from QG.Scalar.Measurements.Area.Multipoles.DipolePairing

private def oddQuadrupoleCutProfile (T : ℝ) (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  g r - 4 * r^2 * ∫ s in r..T, g s / s^3

/-- The positive-radius Fourier line, continued by zero past the same mark. -/
def oddQuadrupoleLine (I : Band) (g : ℝ → ℝ) : ℝ → ℝ :=
  cutConeLine (2 * I.center) (oddQuadrupoleCutProfile (2 * I.center) g)

private theorem oddQuadrupoleCutProfile_contDiff (I : Band) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hs : tsupport g ⊆ I.range) :
    ContDiff ℝ 1 (oddQuadrupoleCutProfile (2 * I.center) g) := by
  let T := 2 * I.center
  let f (r : ℝ) := g r / r ^ 3
  let J (r : ℝ) := ∫ s in r..T, f s
  have hf : Continuous f := quadrupole_profile_div_continuous hg.continuous hs 3
  have hJ (r : ℝ) : HasDerivAt J (-f r) r :=
    intervalIntegral.integral_hasDerivAt_left (hf.intervalIntegrable r T)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hJ₁ : ContDiff ℝ 1 J := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun r => (hJ r).differentiableAt, ?_⟩
    have he : deriv J = fun r => -f r := funext fun r => (hJ r).deriv
    rw [he]
    exact hf.neg
  change ContDiff ℝ 1 (fun r => g r - 4 * r^2 * J r)
  exact hg.sub ((contDiff_const.mul (contDiff_id.pow 2)).mul hJ₁)

private theorem oddQuadrupoleLine_fourier_data (I : Band) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hs : tsupport g ⊆ I.range) :
    Integrable (oddQuadrupoleLine I g) ∧
      Integrable (fun ξ => ξ^2 * ‖transform1 (oddQuadrupoleLine I g) ξ‖^2) ∧
      Integrable (fun ξ => ‖transform1 (oddQuadrupoleLine I g) ξ‖^2) := by
  let T := 2 * I.center
  let u := oddQuadrupoleCutProfile T g
  have hu : ContDiff ℝ 1 u := oddQuadrupoleCutProfile_contDiff I hg hs
  have hA : 0 < I.A := by unfold Band.A; linarith [I.inside.2]
  have hB : I.B < T := by unfold Band.B T; linarith [I.inside.2]
  have hT : 0 ≤ T := by dsimp [T]; linarith [I.inside.1, I.inside.2]
  have hu0 : u 0 = 0 := by
    have hg0 : g 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h => hA.not_gt (hs h).1)
    simp [u, oddQuadrupoleCutProfile, hg0]
  have huT : u T = 0 := by
    have hgT : g T = 0 := image_eq_zero_of_notMem_tsupport (fun h => hB.not_gt (hs h).2)
    simp [u, oddQuadrupoleCutProfile, hgT]
  obtain ⟨h1,h2⟩ := cutConeLine_integrable T hu.continuous
  obtain ⟨hd1,hd2⟩ := cutConeLine_integrable T (hu.continuous_deriv (by decide))
  refine ⟨h1, ?_, transform1_sq_integrable h1 h2⟩
  apply (transform1_sq_integrable hd1 hd2).congr
  exact ae_of_all _ fun ξ => by
    change ‖transform1 (cutConeLine T (deriv u)) ξ‖^2 =
      ξ^2 * ‖transform1 (cutConeLine T u) ξ‖^2
    rw [cutConeLine_fourier_deriv hT hu huT, hu0]
    simp only [Complex.ofReal_zero, neg_zero, zero_div, zero_add, norm_mul, mul_pow,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem oddQuadrupoleLine_weighted_integrable (I : Band) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hs : tsupport g ⊆ I.range) :
    Integrable (oddQuadrupoleLine I g) ∧
      IntegrableOn (fun ξ : ℝ => ξ * ‖transform1 (oddQuadrupoleLine I g) ξ‖^2) (Ioi 0) := by
  obtain ⟨h1,h2,h0⟩ := oddQuadrupoleLine_fourier_data I hg hs
  refine ⟨h1, (h2.add h0).integrableOn.mono' ?_ ?_⟩
  · exact (aestronglyMeasurable_id.mul (h0.aestronglyMeasurable.mono_measure
      Measure.restrict_le_self))
  · apply (ae_restrict_iff' measurableSet_Ioi).2
    exact ae_of_all _ fun ξ hξ => by
      have hp : 0 ≤ ‖transform1 (oddQuadrupoleLine I g) ξ‖^2 := sq_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hξ.le hp)]
      have h : ξ ≤ ξ^2 + 1 := by nlinarith [sq_nonneg (ξ - 1/2)]
      simpa only [Pi.add_apply, add_mul, one_mul] using mul_le_mul_of_nonneg_right h hp

theorem oddQuadrupolePositiveTransform_eq_line (I : Band) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hs : tsupport g ⊆ I.range) (k : Space3) :
    oddQuadrupolePositiveTransform g k =
      (Real.sqrt (2 * Real.pi) : ℂ) * conj (transform1 (oddQuadrupoleLine I g) (2 * ‖k‖)) := by
  let T := 2 * I.center
  have hB : I.B < T := by unfold Band.B T; linarith [I.inside.2]
  have hT : 0 ≤ T := by dsimp [T]; linarith [I.inside.1, I.inside.2]
  have hzero (r : ℝ) (hr : T ≤ r) : g r = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => ((hs h).2.trans (hB.trans_le hr)).false)
  rw [← oddQuadrupolePositiveTransform_eq_of_cutoff k hT le_rfl hzero,
    intervalIntegral.integral_of_le hT,
    ← positive_fourier_integral (oddQuadrupoleLine_weighted_integrable I hg hs).1,
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  exact ae_of_all _ fun r => by
    have he : ‖k‖ * (2 * r) = 2 * ‖k‖ * r := by ring
    by_cases hr : r ∈ Ioc (0 : ℝ) T <;>
      simp [oddQuadrupoleLine, cutConeLine, oddQuadrupoleCutProfile, hr, T, he]

end QG.Scalar.Laboratory
