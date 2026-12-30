import QG.Scalar.BlackHoles.Barriers.RadialWaves.HarmonicNormalization
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Green

/-! Real scalar harmonics with solid-angle normalization in every degree. -/

noncomputable section

open QG.ScalarModel MeasureTheory

namespace QG.Scalar.Barriers

/-- The real homogeneous harmonic polynomials used by the null-profile mode lists. -/
def modes : Null.Harmonics where
  Y l j := harmonicFunction (normalizedHarmonicPolynomial l j)
  smooth l j m := harmonicFunction_contDiff (normalizedHarmonicPolynomial l j) m
  homogeneous l j := harmonicFunction_homogeneous (normalizedHarmonicPolynomial l j)
  harmonic l j := harmonicFunction_harmonic (normalizedHarmonicPolynomial l j)
  orthogonal l k i j := by
    by_cases h : l = k
    · subst k
      simpa only [eq_self, true_and, Fin.val_inj] using normalizedHarmonicPolynomial_orthonormal l i j
    · let p := normalizedHarmonicPolynomial l i
      let q := normalizedHarmonicPolynomial k j
      rw [ite_eq_right (fun he => h he.1)]
      exact solid_orthogonal (harmonicFunction_contDiff p 2) (harmonicFunction_contDiff q 2)
        (harmonicFunction_harmonic p) (harmonicFunction_harmonic q)
        (harmonicFunction_homogeneous p) (harmonicFunction_homogeneous q) h

theorem modes_polynomial (l : ℕ) (j : Fin (2 * l + 1)) :
    modes.Y l j = polynomialFunction (normalizedHarmonicPolynomial l j).val.val :=
  rfl

end QG.Scalar.Barriers
