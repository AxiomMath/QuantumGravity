import QG.Scalar.Integration.Splitting.RegisteredGroupRead
import QG.Scalar.Integration.Splitting.RegisteredGroupWeak
import QG.Scalar.Scattering.Delay.DelayGeneratorSandwich
import QG.Scalar.Scattering.Radial.RadialPositionLimit

/-! Strong decay of a signed group input under compact relative operators. -/

noncomputable section

open Filter MeasureTheory TopologicalSpace
open scoped Topology

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Boson.Removal Scattering
open private times_le_cocompact from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich
open private compactOperator_tendsto_zero_of_weak from QG.Scalar.Scattering.Radial.RadialPositionLimit

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- With joint absolute continuity of total momentum and the signed phase, a
uniformly bounded row acting compactly in almost every relative fibre sends
the phased input to zero in norm at either time end. -/
theorem groupActive_compact_decay (c : Constants) {k l n : ℕ}
    (A : Lp ℂ 2 (dm (k+1)) →L[ℂ] Lp ℂ 2 (dm (l+1)))
    (D : Space3 → Lp ℂ 2 (groupMeasure k) →L[ℂ] Lp ℂ 2 (groupMeasure l))
    (hD : ∀ u, ∀ᵐ P ∂trialSpatialMeasure c,
      groupChart c l (A u) P = D P (groupChart c k u P))
    {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ᵐ P ∂trialSpatialMeasure c, ‖D P‖ ≤ C)
    (hCompact : ∀ᵐ P ∂trialSpatialMeasure c, IsCompactOperator (D P))
    (π : SignedPhasePartition (k+1+n)) (w : Shell n)
    (hac : (volume : Measure (Shell (k+1))).map (fun u =>
      ((total u).2, signedPhaseEnergy c π (Fin.append (c.hbar⁻¹ • u) w))) ≪
        (volume : Measure Space3).prod (volume : Measure ℝ))
    (out : Bool) (u : Lp ℂ 2 (dm (k+1))) :
    Tendsto (fun t => A (groupActivePhase c w π t u)) (times out) (𝓝 0) := by
  let : (times out).IsCountablyGenerated := by unfold times; split <;> infer_instance
  apply tendsto_iff_seq_tendsto.mpr
  intro t ht
  let σ := trialSpatialMeasure c
  let V := groupChart c k u
  let v (j : ℕ) := groupChart c k (groupActivePhase c w π (t j) u)
  let y (j : ℕ) := groupChart c l (A (groupActivePhase c w π (t j) u))
  have hWeak := groupPhase_weak c w π hac (ht.mono_right (times_le_cocompact out))
  have hPoint : ∀ᵐ P ∂σ, Tendsto (fun j => y j P) atTop (𝓝 0) ∧
      ∀ j, ‖y j P‖ ≤ C * ‖V P‖ := by
    filter_upwards [hWeak, hBound, hCompact,
      ae_all_iff.mpr (fun j => groupChart_phase c w π (t j) u),
      ae_all_iff.mpr (fun j => hD (groupActivePhase c w π (t j) u))]
      with P hP hNorm hComp hPhase hRead
    obtain ⟨hFibreBound, hFibreWeak⟩ := hP (V P) (fun j => v j P) hPhase
    have hEq (j : ℕ) : y j P = D P (v j P) := hRead j
    constructor
    · simpa only [hEq] using
        compactOperator_tendsto_zero_of_weak (D P) hComp
          (Eventually.of_forall hFibreBound) hFibreWeak
    · intro j
      rw [hEq]
      exact ((D P).le_opNorm _).trans
        (mul_le_mul hNorm (hFibreBound j) (norm_nonneg _) hC)
  have hInt : Integrable (fun P => (C * ‖V P‖) ^ 2) σ := by
    simp only [mul_pow]
    exact ((Lp.memLp V).integrable_norm_pow (by norm_num)).const_mul _
  have hDom (j : ℕ) : ∀ᵐ P ∂σ, ‖‖y j P‖ ^ 2‖ ≤ (C * ‖V P‖) ^ 2 := by
    filter_upwards [hPoint] with P hP
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hP.2 j) 2
  have hZero : ∀ᵐ P ∂σ, Tendsto (fun j => ‖y j P‖ ^ 2) atTop (𝓝 0) := by
    filter_upwards [hPoint] with P hP
    simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hP.1.norm.pow 2
  have hSq (z : Lp (Lp ℂ 2 (groupMeasure l)) 2 σ) : ‖z‖ ^ 2 = ∫ P, ‖z P‖ ^ 2 ∂σ := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
      ← integral_re (L2.integrable_inner (𝕜 := ℂ) z z)]
    exact integral_congr_ae (Eventually.of_forall fun P =>
      (norm_sq_eq_re_inner (𝕜 := ℂ) (z P)).symm)
  have hIntLimit := tendsto_integral_of_dominated_convergence _
    (fun j => (Lp.aestronglyMeasurable (y j)).norm.pow 2) hInt hDom hZero
  have hNormLimit : Tendsto (fun j => ‖y j‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simp_rw [hSq]
    simpa only [Pi.pow_apply, integral_zero] using hIntLimit
  have hLimit : Tendsto y atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hNormLimit.sqrt
  have hPull := ((groupChart c l).symm.continuous.tendsto 0).comp hLimit
  simpa only [Function.comp_def, map_zero, y, LinearIsometryEquiv.symm_apply_apply] using hPull

end QG.Scalar.Integration.RegisteredSplitting
