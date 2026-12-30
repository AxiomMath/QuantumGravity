import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitLocalSupport
import QG.Scalar.Fields.Probes.Moments.ResponseWeightedClockComparison

/-! Strength integration of the compensated physical kick in a maximal graph. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Interval

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private response_uniform_cuts_graph from QG.Scalar.Fields.Probes.Moments.ResponseWeightedClockComparison

variable {H : Hilbert} {c : Constants}

private theorem strength_cut_norm_le {E : Spectrum H} {p : ℝ} {k : ℕ}
    {v z : H.E} (hz : Graph (E.power p) v z) :
    ‖E.bounded (cut (powerSymbol p) k) v‖ ≤ ‖z‖ := by
  rw [(graphBandIff E (powerMeas p)).mp hz k, ← boundedInd E (bandMeas (powerMeas p) k)]
  have h := boundedNorm E (indBB (bandMeas (powerMeas p) k)) zero_le_one
    (fun e => by
      by_cases he : e ∈ band (powerSymbol p) k <;> simp [ind, he])
  simpa only [one_mul] using (E.bounded _).le_of_opNorm_le h z

/-- Integrate the derivative of the physical kick after removing its vacuum
and true first jet. Bounded cuts justify the integral in the maximal graph
using only a pointwise bound on the weighted derivative. -/
theorem rareReturn_closing_incident_strength_integral (A : Shear c) (S : Sectors H)
    (B : WhiteBasis) (E : Spectrum H) (p b : ℝ) {g : Amp} (hg : Amplitude g)
    {opening : H.E} (hOpening : HasDerivAt
      (fun a : ℝ => A.W S B ((a : ℂ) • g) S.vac) opening 0)
    {M : ℝ} (hM : 0 ≤ M)
    (hMom : ∀ s ∈ Icc (0 : ℝ) 1,
      E.graphBound p (A.W S B (((b*s : ℝ) : ℂ) • g) opening) M) :
    E.graphBound p (A.W S B ((b : ℂ) • g) S.vac - S.vac - (b : ℂ) • opening)
      (2*M*|b|) := by
  let U (s : ℝ) := A.W S B ((s : ℂ) • g)
  have hU₀ (v : H.E) : U 0 v = v := by simpa [U] using A.W_zero S B v
  obtain ⟨P, _, hP, _⟩ := lines A S B hg
  have hGen : Graph P.operator S.vac ((-Complex.I) • opening) := by
    apply (hP.2 _ _).mp
    change HasDerivAt (fun t : ℝ => U t S.vac) (Complex.I • ((-Complex.I) • opening)) 0
    simpa only [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] using hOpening
  have hDeriv (s : ℝ) : HasDerivAt (fun a => U a S.vac) (U s opening) s := by
    have h := (stoneAlong hP hGen s).2
    change HasDerivAt (fun a => U a S.vac) (Complex.I • U s ((-Complex.I) • opening)) s at h
    simpa only [map_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] using h
  have hOpenMom := hMom 0 (left_mem_Icc.mpr zero_le_one)
  change E.graphBound p (U (b*0) opening) M at hOpenMom
  rw [mul_zero, hU₀] at hOpenMom
  let u (s : ℝ) := U (b*s) S.vac - S.vac - (b*s : ℝ) • opening
  let du (s : ℝ) := U (b*s) opening - opening
  have hU' (s : ℝ) : HasDerivAt u (b • du s) s := by
    have hσ : HasDerivAt (fun t : ℝ => b*t) b s := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul b
    have h := ((hDeriv (b*s)).scomp s hσ).sub_const S.vac
    have hLin := hσ.smul_const opening
    rw [smul_sub]
    exact h.sub hLin
  have hCont : Continuous du := ((cut_continuous A S B hg opening).comp
    (continuous_const.mul continuous_id)).sub continuous_const
  have hAtZero : u 0 = 0 := by simp [u, hU₀]
  apply response_uniform_cuts_graph E (powerMeas p) _ (by positivity)
  intro k
  let C := E.bounded (cut (powerSymbol p) k)
  have hCut (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖C (du s)‖ ≤ 2*M := by
    obtain ⟨z, hz, hzN⟩ := hMom s hs
    obtain ⟨z₀, hz₀, hz₀N⟩ := hOpenMom
    rw [show C (du s) = C (U (b*s) opening) - C opening from map_sub _ _ _]
    exact (norm_sub_le _ _).trans ((add_le_add
      ((strength_cut_norm_le (k := k) hz).trans hzN)
      ((strength_cut_norm_le (k := k) hz₀).trans hz₀N)).trans_eq (by ring))
  have hD (s : ℝ) : HasDerivAt (fun t => C (u t)) (b • C (du s)) s := by
    have h := (C.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hU' s)
    change HasDerivAt (fun t => C (u t)) (C (b • du s)) s at h
    rwa [map_real_smul C C.continuous] at h
  have hInt : IntervalIntegrable (fun s : ℝ => b • C (du s)) volume 0 1 :=
    ((C.continuous.comp hCont).const_smul b).intervalIntegrable _ _
  have hIntegral := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hD s) hInt
  rw [hAtZero, map_zero, sub_zero] at hIntegral
  have hNorm : ∀ s ∈ Ι (0 : ℝ) 1, ‖b • C (du s)‖ ≤ 2*M*|b| := by
    intro s hs
    rw [uIoc_of_le zero_le_one] at hs
    rw [norm_smul, Real.norm_eq_abs, mul_comm (2*M)]
    exact mul_le_mul_of_nonneg_left (hCut s (Ioc_subset_Icc_self hs)) (abs_nonneg _)
  have hResult := intervalIntegral.norm_integral_le_of_norm_le_const hNorm
  rw [hIntegral, sub_zero, abs_one, mul_one] at hResult
  simpa only [u, U, mul_one, ← Complex.coe_smul] using hResult

end QG.Scalar.Fields
