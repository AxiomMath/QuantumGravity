import QG.Scalar.Measurements.Survey.Estimation.StationForceOrbit
import QG.Scalar.Measurements.Stations.Writing.StationJointProduct
import QG.Scalar.Fields.Operators.StrongUnitaryComparison

/-! Comparison of the installed bounded evolution with the ideal force column. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Recognition MeasureTheory
open scoped Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- A uniform graph residual on the unmodulated coherent columns gives the
stopped error by integration against the absolute force. -/
theorem stationForceCompare {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}
    (a : QG.Canonical.Stations.Arm w L) (V : Sectors x.H) (g : ℝ → Amp)
    (hg : ∀ t, Amplitude (g t)) (hc : Continuous (stationForceVector g a.h))
    (hA : ∀ t, Stone (w.freeΦ (g t)) (fun s : ℝ => V.displacement (s • g t)))
    (B : ℝ → Op x.H) (j : Fin a.P) (U : ℝ → Unitary x.H x.H)
    (hU : StationSolution (fun t => (Complex.I * ((Real.sqrt j.val * a.h t : ℝ) : ℂ)) • B t)
      a.start U) {ε : ℝ} (hε : 0 ≤ ε) :
    let d := fun t => frameRep (stationForcePrefix g a.h a.start t)
    let v := fun t => V.displacement (Real.sqrt j.val • d t) V.vac
    (∀ t ∈ tsupport a.h, ∀ z, Graph (w.freeΦ (g t)).operator (v t) z →
      ‖z - B t (v t)‖ ≤ ε) →
    ∀ t ∈ Set.Icc a.start a.stop,
      ‖U t V.vac - pilotIdealArmColumn a V (stationForcePhase g a.h a.start t) (d t) j‖ ≤
        Real.sqrt j.val * ε * (∫ s in a.start..t, |a.h s|) := by
  classical
  intro d v hResidual
  let k : ℝ := Real.sqrt j.val
  let p (s : ℝ) := cis (-(j.val : ℝ) * stationForcePhase g a.h a.start s)
  let W (s : ℝ) := pilotIdealArmColumn a V (stationForcePhase g a.h a.start s) (d s) j
  let γ (s : ℝ) : ℂ := Complex.I * ((k * a.h s : ℝ) : ℂ)
  let G (s : ℝ) := γ s • B s
  have hW (s : ℝ) : W s = p s • v s := rfl
  have hp (s : ℝ) : ‖p s‖ = 1 := by simp [p, cis, Complex.norm_exp, Complex.mul_re]
  have hγ (s : ℝ) : ‖γ s‖ = k * |a.h s| := by
    simp only [γ, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), k]
  obtain ⟨_, _, hOrbit⟩ := stationForceOrbit a V g hg hc hA
  obtain ⟨hStart, _, hGraph⟩ := hOrbit j
  change W a.start = V.vac at hStart
  change ∀ s, ∃ z, Graph (w.freeΦ (g s)).operator (W s) z ∧
    HasDerivAt W (γ s • z) s at hGraph
  choose Z hZ hDeriv using hGraph
  have hRes (s : ℝ) : ‖γ s • Z s - G s (W s)‖ ≤ k * ε * |a.h s| := by
    by_cases hs : s ∈ tsupport a.h
    · let A := (w.freeΦ (g s)).operator
      have hpNe : p s ≠ 0 := Complex.exp_ne_zero _
      have hPull : (p s)⁻¹ • W s = v s := by
        rw [hW, smul_smul, inv_mul_cancel₀ hpNe, one_smul]
      have hPulledGraph : Graph A (v s) ((p s)⁻¹ • Z s) := by
        rw [← hPull]
        exact graphMem.mpr (A.graph.smul_mem (p s)⁻¹ (graphMem.mp (hZ s)))
      let y := A ⟨v s, hPulledGraph.1⟩
      have hy : Graph A (v s) y := ⟨hPulledGraph.1, rfl⟩
      have hyScaled : Graph A (W s) (p s • y) := by
        rw [hW]
        exact graphMem.mpr (A.graph.smul_mem (p s) (graphMem.mp hy))
      have hEq : Z s = p s • y := QG.Spectral.graphUnique (hZ s) hyScaled
      have hDiff : γ s • Z s - G s (W s) = γ s • (p s • (y - B s (v s))) := by
        rw [hEq, hW]
        change γ s • (p s • y) - γ s • B s (p s • v s) = _
        rw [map_smul, ← smul_sub, ← smul_sub]
      rw [hDiff, norm_smul, norm_smul, hp, one_mul, hγ]
      exact (mul_le_mul_of_nonneg_left (hResidual s hs y hy)
        (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))).trans_eq (by ring)
    · have hZero : a.h s = 0 := image_eq_zero_of_notMem_tsupport hs
      have hZeroγ : γ s = 0 := by simp [γ, hZero]
      simpa only [G, hZeroγ, zero_smul, zero_apply, sub_self, norm_zero] using
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hε) (abs_nonneg (a.h s))
  let q (s : ℝ) := (U s).symm (W s) - V.vac
  let R (s : ℝ) := (U s).symm (γ s • Z s - G s (W s))
  have hInstalled (s : ℝ) (z : x.H.E) :
      HasDerivAt (fun u => U u z) (G s (U s z)) s := hU.2 s z
  have hq (s : ℝ) : HasDerivAt q (R s) s := by
    have hColumn : HasDerivAt (fun u => U u ((U s).symm (W s))) (G s (W s)) s := by
      simpa only [LinearIsometryEquiv.apply_symm_apply] using
        hInstalled s ((U s).symm (W s))
    exact (Fields.inverse_unitary_column_deriv (fun z => (hInstalled s z).continuousAt)
      hColumn (hDeriv s)).sub_const V.vac
  have hqStart : q a.start = 0 := by
    change (U a.start).symm (W a.start) - V.vac = 0
    rw [hStart, sub_eq_zero]
    exact (U a.start).symm_apply_eq.mpr (hU.1 V.vac).symm
  let F (t : ℝ) := ∫ s in a.start..t, k * ε * |a.h s|
  have hRate : Continuous (fun s => k * ε * |a.h s|) :=
    continuous_const.mul (a.valid.1 0).continuous.abs
  have hF (s : ℝ) : HasDerivAt F (k * ε * |a.h s|) s :=
    intervalIntegral.integral_hasDerivAt_right (hRate.intervalIntegrable a.start s)
      hRate.stronglyMeasurable.stronglyMeasurableAtFilter hRate.continuousAt
  intro t ht
  have hBound : ‖q t‖ ≤ F t :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := q) (f' := R)
      (fun s _ => (hq s).continuousAt.continuousWithinAt)
      (fun s _ => (hq s).hasDerivWithinAt)
      (by simp [F, hqStart]) hF
      (fun s _ => by simpa only [R, LinearIsometryEquiv.norm_map] using hRes s) ht
  calc
    ‖U t V.vac - W t‖ = ‖q t‖ := by
      change _ = ‖(U t).symm (W t) - V.vac‖
      rw [← (U t).norm_map ((U t).symm (W t) - V.vac), map_sub,
        LinearIsometryEquiv.apply_symm_apply, norm_sub_rev]
    _ ≤ F t := hBound
    _ = _ := intervalIntegral.integral_const_mul (k * ε) (fun s => |a.h s|)

end QG.Scalar.Measurements.Stations
