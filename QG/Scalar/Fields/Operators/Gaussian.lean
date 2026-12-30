import QG.Scalar.Fields.Operators.Ordinary
import QG.Scalar.Fields.Operators.Translate
import Mathlib.Probability.Distributions.Gaussian.Real

/-! The spectral law of an ordinary field in vacuum and displaced vacuum. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate InnerProductSpace ProbabilityTheory

namespace QG.Scalar.Fields
open ScalarModel Boson

variable {H : Hilbert} (S : Sectors H) {A : Spectrum H} {f g : Amp}

/-- The ordinary displacement changes the mean of the spectral law by the Weyl scalar. -/
theorem ordinary_displaced_gaussian (hf : Amplitude f) (hg : Amplitude g)
    (hstone : Stone A (fun t => S.displacement (t • f))) :
    A.law (S.displacement g S.vac) =
      gaussianReal (2 * (pairAmp g f).im) (normAmp f ^ 2).toNNReal := by
  let := A.finite (S.displacement g S.vac)
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_gaussianReal, ← Recognition.waveChar,
    ← Recognition.boundedDiag A (Recognition.waveBB t)]
  unfold Recognition.wave
  rw [← hstone.1]
  change ⟪S.displacement g (S.expVec 0),
    S.displacement (t • f) (S.displacement g (S.expVec 0))⟫_ℂ = _
  have ht : Amplitude (t • f) := amplitude_smul (t : ℂ) hf
  have htf : pairAmp (t • f) (t • f) = (t : ℂ) ^ 2 * (normAmp f : ℂ) ^ 2 := by
    change pairAmp ((t : ℂ) • f) ((t : ℂ) • f) = _
    rw [pair_smul_left, pair_smul_right, Complex.conj_ofReal, pair_norm_sq hf]
    ring
  have him : (pairAmp (t • f) g).im = -(t * (pairAmp g f).im) := by
    change (pairAmp ((t : ℂ) • f) g).im = _
    rw [pair_smul_left, Complex.conj_ofReal, ← pair_conj g f]
    simp [Complex.mul_im]
  have hconj : conj (-pairAmp g g / 2) = -pairAmp g g / 2 := by
    rw [map_div₀, map_neg, pair_conj, map_ofNat]
  rw [S.displacement_vac hg, map_smul, inner_smul_left, inner_smul_right,
    S.displacement_diagonal ht hg]
  change conj (Complex.exp (-pairAmp g g / 2)) * _ = _
  rw [← Complex.exp_conj, hconj, ← Complex.exp_add, ← Complex.exp_add, htf, him]
  congr 1
  push_cast [Real.coe_toNNReal _ (sq_nonneg (normAmp f))]
  ring

/-- The ordinary field has a centered Gaussian spectral law in the vacuum. -/
theorem ordinary_gaussian (hf : Amplitude f)
    (hstone : Stone A (fun t => S.displacement (t • f))) :
    A.law S.vac = gaussianReal 0 (normAmp f ^ 2).toNNReal := by
  simpa [S.displacement_zero, pairAmp] using
    ordinary_displaced_gaussian S hf zero_amplitude hstone

theorem ordinary_rawMean (hf : Amplitude f)
    (hstone : Stone A (fun t => S.displacement (t • f))) :
    rawMean A S.vac = 0 := by
  simp [rawMean, firstMoment, ordinary_gaussian S hf hstone]

theorem ordinary_displaced_rawMean (hf : Amplitude f) (hg : Amplitude g)
    (hstone : Stone A (fun t => S.displacement (t • f))) :
    rawMean A (S.displacement g S.vac) = 2 * (pairAmp g f).im := by
  simp [rawMean, firstMoment, ordinary_displaced_gaussian S hf hg hstone]

theorem ordinary_variance (hf : Amplitude f)
    (hstone : Stone A (fun t => S.displacement (t • f))) :
    Var[id; A.law S.vac] = normAmp f ^ 2 := by
  rw [ordinary_gaussian S hf hstone, variance_id_gaussianReal]
  exact Real.coe_toNNReal _ (sq_nonneg _)

theorem ordinary_displaced_variance (hf : Amplitude f) (hg : Amplitude g)
    (hstone : Stone A (fun t => S.displacement (t • f))) :
    Var[id; A.law (S.displacement g S.vac)] = normAmp f ^ 2 := by
  rw [ordinary_displaced_gaussian S hf hg hstone, variance_id_gaussianReal]
  exact Real.coe_toNNReal _ (sq_nonneg _)

theorem ordinary_displaced_domain_mean (hf : Amplitude f) (hg : Amplitude g)
    (hstone : Stone A (fun t => S.displacement (t • f))) :
    S.displacement g S.vac ∈ A.operator.domain ∧
      rawMean A (S.displacement g S.vac) = 2 * (pairAmp g f).im := by
  obtain ⟨y, hy, _⟩ := ordinary_vacuum_graph S hf hstone
  have hd := weyl_graph (fun ha hb u => S.displacement_mul ha hb u)
    S.displacement_zero hstone hf hg hy
  exact ⟨hd.choose, ordinary_displaced_rawMean S hf hg hstone⟩

end QG.Scalar.Fields
