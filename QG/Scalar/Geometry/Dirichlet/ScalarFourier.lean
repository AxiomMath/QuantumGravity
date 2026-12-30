import QG.Scalar.Geometry.Dirichlet.FourierTest

/-! The real canonical momentum pairing in one Fourier component. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Boson.Labels

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

theorem velocity_test_pair {g : Amp} (hg : SmoothEnergy g) (i : Component) (q : Test) :
    (∫ x, velocity g i x * q x) =
      2 * (∫ k, conj (g k i) * (Complex.I * transform q k / Real.sqrt 2)).re := by
  let A (k : Space3) : ℂ := conj (g k i) * (Complex.I * transform q k / Real.sqrt 2)
  let w (k : Space3) : ℂ := velocityFourierWeight k * (g k i + (-1 : ℝ) • realMate g k i)
  obtain ⟨hw, hvelocity⟩ := velocityDerivative_spectrum (m := 2) (a := []) (by decide) hg i
  change velocity g i = inverseReal w at hvelocity
  have hwint : Integrable w := spectrum_integrable (hg 2) hw (-1) i
  rw [hvelocity, inverseReal_test_pair hwint q]
  change (∫ k, w k * conj (transform q k)).re = 2 * (∫ k, A k).re
  have hs (k : Space3) : w k * conj (transform q k) = conj (A k) + A (-k) := by
    simp only [w, A, velocityFourierWeight, realMate, neg_smul, one_smul, map_mul,
      Complex.conj_conj, map_div₀, Complex.conj_I, Complex.conj_ofReal, test_transform_neg]
    ring
  have hg0 : MemLp (fun k => g k i) 2 volume := by
    simpa only [xWeight, weightedAmp, pow_zero, one_smul] using (hg 0).1 i
  have hq : MemLp (fun k => transform q k) 2 volume := by
    have he : (fun k => transform q k) = ⇑(transformSchwartz q) :=
      funext fun k => (transformSchwartz_apply q k).symm
    rw [he]
    exact (transformSchwartz q).memLp 2 volume
  have hA : Integrable A := by
    have h := (hg0.star.integrable_mul hq).const_mul (Complex.I / Real.sqrt 2)
    convert h using 1
    funext k
    change _ = (Complex.I / Real.sqrt 2) * (conj (g k i) * transform q k)
    unfold A
    ring
  have hconj : Integrable (fun k => conj (A k)) :=
    hA.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hA.aestronglyMeasurable)
      (ae_of_all _ fun k => by rw [Complex.norm_conj])
  have hneg : Integrable (fun k => A (-k)) :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hA
  simp_rw [hs]
  rw [integral_add hconj hneg, integral_conj, integral_neg_eq_self, Complex.add_re, Complex.conj_re]
  ring

end QG.Scalar.Geometry.Dirichlet
