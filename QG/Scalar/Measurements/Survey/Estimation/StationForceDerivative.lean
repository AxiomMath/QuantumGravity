import QG.Scalar.Fields.Operators.Ordinary
import QG.Scalar.Measurements.Stations.Writing.StationCountVacuum

/-! The left Stone derivative for an unweighted force path on vacuum. -/

noncomputable section

open Filter QG.ScalarModel QG.Boson QG.Recognition QG.Scalar.Fields
open QG.Scalar.Binding.ReceiptPrecursorSwapComparison
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open private ampLp_real_smul ordinary_displacement_add
  from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private coherent_vacuum_distance from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorSwapComparison

set_option autoImplicit false

/-- The velocity generator acts on the actual coherent state. The left Weyl
factor contributes the positive imaginary pairing with the current amplitude. -/
theorem stationForceDerivative {H : Hilbert} (S : Sectors H) {A : Spectrum H}
    {g : Amp} (hg : Amplitude g) (hA : Stone A (fun s : ℝ => S.displacement (s • g)))
    {f : ℝ → Amp} (hf : ∀ t, Amplitude (f t)) {r t : ℝ}
    (hd : HasDerivAt (fun u => ampLp (f u)) (r • ampLp g) t) :
    let v := S.displacement (f t) S.vac
    ∃ z, Graph A.operator v z ∧ HasDerivAt (fun u => S.displacement (f u) S.vac)
      ((Complex.I*(r:ℂ)) • (z + (pairAmp g (f t)).im • v)) t := by
  intro v
  obtain ⟨w, hw, _⟩ := ordinary_graph S hg (hf t) hA
  let c := shiftCoeff (f t) 0
  have hv : v = c • S.expVec (f t) := by
    dsimp only [v, Sectors.vac, c]
    rw [S.ordinary (hf t) zero_amplitude, add_zero]
  let z := c • w
  have hz : Graph A.operator v z := by
    rw [hv]
    exact graphMem.mpr (A.operator.graph.smul_mem c (graphMem.mp hw))
  refine ⟨z, hz, ?_⟩
  let step (u : ℝ) := (u - t) * r
  let a (u : ℝ) : Amp := step u • g + f t
  let p := (pairAmp g (f t)).im
  have hStepZero : step t = 0 := by simp [step]
  have hStep : HasDerivAt step r t := by
    simpa only [step, one_mul] using ((hasDerivAt_id' t).sub_const t).mul_const r
  have hLine (u : ℝ) : Amplitude (step u • g) := amplitude_smul (step u : ℂ) hg
  have ha (u : ℝ) : Amplitude (a u) := amplitude_add (hLine u) (hf t)
  have haZero : a t = f t := by simp [a, hStepZero]
  have hOrbit : HasDerivAt (fun u => S.displacement (step u • g) v) (r • (Complex.I • z)) t :=
    ((hA.2 v z).mpr hz).scomp_of_eq t hStep hStepZero.symm
  have hPair (u : ℝ) : (pairAmp (step u • g) (f t)).im = step u * p := by
    change (pairAmp ((step u : ℂ) • g) (f t)).im = step u * p
    rw [pair_smul_left, Complex.conj_ofReal, Complex.mul_im]
    simp [p]
  have hPhase : HasDerivAt (fun u => Complex.exp ((step u : ℂ) * (Complex.I * (p : ℂ))))
      ((r : ℂ) * (Complex.I * (p : ℂ))) t := by
    simpa only [hStepZero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, mul_one]
      using (hStep.ofReal_comp.mul_const (Complex.I * (p : ℂ))).cexp
  have hWeyl (u : ℝ) :
      Complex.exp ((step u : ℂ) * (Complex.I * (p : ℂ))) • S.displacement (step u • g) v =
        S.displacement (a u) S.vac := by
    rw [ordinary_displacement_add S (hLine u) (hf t), hPair]
    congr 2
    push_cast
    ring
  have hAffine : HasDerivAt (fun u => S.displacement (a u) S.vac)
      ((Complex.I * (r : ℂ)) • (z + p • v)) t := by
    have hProduct := hPhase.smul hOrbit
    change HasDerivAt (fun u =>
      Complex.exp ((step u : ℂ) * (Complex.I * (p : ℂ))) • S.displacement (step u • g) v)
      _ t at hProduct
    have hCoeff :
        r • (Complex.I • z) + ((r : ℂ) * (Complex.I * (p : ℂ))) • v =
          (Complex.I * (r : ℂ)) • (z + p • v) := by
      simp only [← Complex.coe_smul, smul_add, smul_smul]
      congr 2 <;> ring
    simpa only [hWeyl, hStepZero, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, one_smul, zero_smul, S.displacement_zero, hCoeff] using hProduct
  have hAffineAmp : HasDerivAt (fun u => ampLp (a u)) (r • ampLp g) t := by
    simpa only [a, ampLp_add (hLine _) (hf t), ampLp_real_smul hg] using
      (hStep.smul_const (ampLp g)).add_const (ampLp (f t))
  have hError : HasDerivAt (fun u => ampLp (f u - a u)) 0 t := by
    have h := hd.sub hAffineAmp
    change HasDerivAt (fun u => ampLp (f u) - ampLp (a u)) _ t at h
    simpa only [← ampLp_sub (hf _) (ha _), sub_self] using h
  have hErrorZero : ampLp (f t - a t) = 0 := by rw [haZero, sub_self, ampLp_zero]
  have hErrorLimit := hError.tendsto_slope_zero
  simp only [hErrorZero, sub_zero] at hErrorLimit
  have hOffset : Tendsto (fun b : ℝ => t + b) (𝓝[≠] 0) (𝓝 t) := by
    have hCont : Continuous (fun b : ℝ => t + b) := by fun_prop
    simpa only [add_zero] using (hCont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hNorm : Tendsto (fun b => 1 + normAmp (a (t + b))) (𝓝[≠] 0)
      (𝓝 (1 + normAmp (f t))) := by
    simpa only [Function.comp_apply, haZero, ampLp_norm (ha _), ampLp_norm (hf t)] using
      ((hAffineAmp.continuousAt.tendsto.comp hOffset).norm.const_add 1)
  have hVacuumError : HasDerivAt
      (fun u => S.displacement (f u) S.vac - S.displacement (a u) S.vac) 0 t := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [haZero, sub_self, sub_zero]
    have hLimit := hNorm.mul hErrorLimit.norm
    simp only [norm_zero, mul_zero] at hLimit
    refine squeeze_zero_norm (fun b => ?_) hLimit
    rw [norm_smul, norm_smul, ampLp_norm (amplitude_sub (hf _) (ha _)), mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hBound := ordinaryWeyl_difference S (hf (t + b)) (ha (t + b)) S.vac
    rw [S.vac_norm, mul_one] at hBound
    exact hBound.trans (by
      rw [add_mul, one_mul]
      exact add_le_add_left (coherent_vacuum_distance S (amplitude_sub (hf _) (ha _))) _)
  have hSum := hVacuumError.add hAffine
  change HasDerivAt (fun u => S.displacement (f u) S.vac -
    S.displacement (a u) S.vac + S.displacement (a u) S.vac) _ t at hSum
  simpa only [sub_add_cancel, zero_add] using hSum

end QG.Scalar.Measurements.Stations
