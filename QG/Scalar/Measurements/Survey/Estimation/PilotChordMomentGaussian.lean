import QG.Scalar.Fields.Operators.Gaussian
import QG.Spectral.Calculus
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Derivatives along one ordinary displacement axis have exactly the
vacuum Gaussian moments of its Stone generator. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Scalar.Fields

set_option autoImplicit false

variable {H : Hilbert}

/-- The norm scale from the twice-order moment of the standard Gaussian. -/
def pilotGaussianJet (j : ℕ) : ℝ :=
  Real.sqrt (∫ r, (‖r‖ ^ j) ^ 2 ∂gaussianReal 0 1)

private theorem pilot_gaussian_graph (S : Sectors H) {d : Amp} (hd : Amplitude d)
    {A : Spectrum H} (hstone : Stone A (fun t => S.displacement (t • d))) (j : ℕ) :
    ∃ y, Graph (A.mult (freq ^ j)) S.vac y := by
  apply graphExists.mp ((A.domain _ (freqMeas.pow_const j) _).mpr ?_)
  rw [ordinary_gaussian S hd hstone]
  have hm := (memLp_id_gaussianReal' (μ := 0) (v := (normAmp d ^ 2).toNNReal)
    (↑(j * 2) : ℝ≥0∞) (ENNReal.natCast_ne_top _)).integrable_norm_pow'
  simpa only [Pi.pow_apply, norm_pow, freq, Complex.norm_real, ← pow_mul, id_eq] using hm

private theorem pilot_gaussian_graph_norm (S : Sectors H) {d : Amp} (hd : Amplitude d)
    {A : Spectrum H} (hstone : Stone A (fun t => S.displacement (t • d))) (j : ℕ)
    {y : H.E} (hy : Graph (A.mult (freq ^ j)) S.vac y) :
    ‖y‖ = pilotGaussianJet j * normAmp d ^ j := by
  have hd₀ : 0 ≤ normAmp d := Real.sqrt_nonneg _
  have hmap : Measure.map (fun r : ℝ => normAmp d * r) (gaussianReal 0 1) =
      gaussianReal 0 (normAmp d ^ 2).toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _)).symm
  have hsq : ‖y‖ ^ 2 = (normAmp d ^ j) ^ 2 *
      ∫ r, (‖r‖ ^ j) ^ 2 ∂gaussianReal 0 1 := by
    rw [graphNorm A (freqMeas.pow_const j) hy, ordinary_gaussian S hd hstone, ← hmap]
    simp only [norm_pow, freq, Complex.norm_real]
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp only [norm_mul, Real.norm_of_nonneg hd₀, mul_pow]
    rw [integral_const_mul]
  have hi : 0 ≤ ∫ r, (‖r‖ ^ j) ^ 2 ∂gaussianReal 0 1 :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hsq' : ‖y‖ ^ 2 = (pilotGaussianJet j * normAmp d ^ j) ^ 2 := by
    rw [hsq, pilotGaussianJet, mul_pow, Real.sq_sqrt hi, mul_comm]
  have hnonneg : 0 ≤ pilotGaussianJet j * normAmp d ^ j :=
    mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hd₀ _)
  exact (pow_left_inj₀ (norm_nonneg y) hnonneg (by decide : (2 : ℕ) ≠ 0)).mp hsq'

private theorem pilot_ordinary_hasDerivAt (S : Sectors H) {d : Amp} (hd : Amplitude d)
    {A : Spectrum H} (hstone : Stone A (fun t => S.displacement (t • d)))
    {v y : H.E} (hy : Graph A.operator v y) (t : ℝ) :
    HasDerivAt (fun s => S.displacement (s • d) v)
      (Complex.I • S.displacement (t • d) y) t := by
  let U := S.displacement (t • d)
  have h0 := (hstone.2 v y).mpr hy
  have ht := HasDerivAt.comp_sub_const t t
    (show HasDerivAt (fun s => S.displacement (s • d) v) (Complex.I • y) (t - t) by
      rwa [sub_self])
  have h := (U.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt
    |>.comp_hasDerivAt t ht
  change HasDerivAt (fun s => U (S.displacement ((s - t) • d) v)) (U (Complex.I • y)) t at h
  rw [map_smul] at h
  convert h using 1
  funext s
  rw [show U = S.displacement (t • d) by rfl, ordinary_line S hd, add_sub_cancel]

/-- Along one amplitude line, every vacuum derivative is continuous and
its norm is the standard Gaussian moment factor times the corresponding
power of the one-particle norm. -/
theorem pilot_ordinary_vacuum_jet (S : Sectors H) {d : Amp} (hd : Amplitude d)
    {A : Spectrum H} (hstone : Stone A (fun t => S.displacement (t • d))) :
    (∀ j : ℕ, ContDiff ℝ j (fun t : ℝ => S.displacement (t • d) S.vac)) ∧
      ∀ (j : ℕ) (t : ℝ), ‖iteratedDeriv j (fun s : ℝ => S.displacement (s • d) S.vac) t‖ =
        pilotGaussianJet j * normAmp d ^ j := by
  choose y hy using fun j => pilot_gaussian_graph S hd hstone j
  have hy0 : y 0 = S.vac := graphUnique (by simpa only [pow_zero] using hy 0) (graphOne A S.vac)
  have hyStep (j : ℕ) : Graph A.operator (y j) (y (j + 1)) := by
    apply (graphProduct (freqMeas.pow_const j) freqMeas (hy j)).mpr
    have hEq : (freq * (fun r => freq r ^ j)) = freq ^ (j + 1) := by
      ext r
      exact (pow_succ' (freq r) j).symm
    rw [hEq]
    exact hy (j + 1)
  have hder (j : ℕ) (t : ℝ) :
      HasDerivAt (fun s => Complex.I ^ j • S.displacement (s • d) (y j))
        (Complex.I ^ (j + 1) • S.displacement (t • d) (y (j + 1))) t := by
    simpa only [smul_smul, pow_succ, Pi.smul_def] using
      (pilot_ordinary_hasDerivAt S hd hstone (hyStep j) t).const_smul (Complex.I ^ j)
  have hiter (j : ℕ) :
      iteratedDeriv j (fun t : ℝ => S.displacement (t • d) S.vac) =
        fun t => Complex.I ^ j • S.displacement (t • d) (y j) := by
    induction j with
    | zero => simp [hy0]
    | succ j ih =>
      rw [iteratedDeriv_succ, ih]
      exact funext fun t => (hder j t).deriv
  constructor
  · intro j
    apply contDiff_nat_iff_iteratedDeriv.mpr
    have hAll (i : ℕ) : Differentiable ℝ (iteratedDeriv i
        (fun t : ℝ => S.displacement (t • d) S.vac)) := by
      rw [hiter i]
      exact fun t => (hder i t).differentiableAt
    exact ⟨fun i _ => (hAll i).continuous, fun i _ => hAll i⟩
  · intro j t
    rw [hiter, norm_smul, norm_pow, Complex.norm_I, one_pow, one_mul,
      LinearIsometryEquiv.norm_map]
    exact pilot_gaussian_graph_norm S hd hstone j (hy j)

end QG.Scalar.Measurements.Stations
