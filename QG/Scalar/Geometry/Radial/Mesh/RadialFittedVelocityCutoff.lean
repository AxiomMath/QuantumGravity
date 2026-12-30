import QG.Scalar.Geometry.Radial.Evolution.RadialScalarVelocityInfrared
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshScalarOperator
import QG.Scalar.Geometry.Normalization.Vacuum

/-! The native fitted scalar compression on a low Fourier ball and the
normal window multiplier in the physical amplitude norm. -/

noncomputable section
open MeasureTheory Metric Set
open scoped ENNReal

namespace QG.Scalar.Geometry
open ScalarModel ScalarModel.BH

private theorem radialMeshRadius_add_two (a : ℝ) :
    radialMeshRadius (a + 2) = 4 * radialMeshRadius a := by
  unfold radialMeshRadius
  rw [mul_add, Real.exp_add]
  have h : Real.exp (Real.log 2 * 2) = 4 := by
    rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_two]
    norm_num
  rw [h, mul_comm]

/-- On a low output ball the actual scalar mesh reads only the enlarged low input ball. All
retained windows use the same period-two log charts. -/
theorem nativeRadialMeshScalar_low_restrict (s : Schedule) (j : ℕ) (ρ : ℝ) (f : Space3 → ℂ) :
    let W := nativeRadialMeshWindows s j
    (closedBall (0 : Space3) ρ).indicator (radialMeshScalarOperator W f) =
      (closedBall (0 : Space3) ρ).indicator
        (radialMeshScalarOperator W ((closedBall (0 : Space3) (4 * ρ)).indicator f)) := by
  dsimp only
  let W := nativeRadialMeshWindows s j
  funext k
  by_cases hk : k ∈ closedBall (0 : Space3) ρ
  · rw [indicator_of_mem hk, indicator_of_mem hk]
    unfold radialMeshScalarOperator
    apply Finset.sum_congr rfl
    intro i _
    change W.window i k • _ = W.window i k • _
    by_cases hi : W.window i k = 0
    · simp only [hi, zero_smul]
    have hin : (fun p => W.window i p • f p) =
        (fun p => W.window i p • (closedBall (0 : Space3) (4 * ρ)).indicator f p) := by
      funext p
      by_cases hp : p ∈ closedBall (0 : Space3) (4 * ρ)
      · rw [indicator_of_mem hp]
      have hZero : W.window i p = 0 := by
        by_contra h
        have hk' := not_not.mp (mt (W.supported i k) hi)
        have hp' := not_not.mp (mt (W.supported i p) h)
        have hkρ : ‖k‖ ≤ ρ := by simpa only [mem_closedBall, dist_zero_right] using hk
        apply hp
        rw [mem_closedBall, dist_zero_right]
        have hp'' : ‖p‖ ≤ radialMeshRadius (W.left i + 2) := hp'.2
        rw [radialMeshRadius_add_two] at hp''
        exact hp''.trans (mul_le_mul_of_nonneg_left (hk'.1.le.trans hkρ) (by norm_num))
      simp only [hZero, zero_smul]
    rw [hin]
  · simp only [indicator_of_notMem hk]

/-- A scalar test supported below `ρ` stays below `4 * ρ`
after the native mesh. In particular it has no overlap with any
localizing probe supported above that enlarged ball. -/
theorem nativeRadialMeshScalar_zero_above_of_low (s : Schedule) (j : ℕ)
    {ρ : ℝ} {f : Space3 → ℂ} (hf : ∀ p, ρ < ‖p‖ → f p = 0)
    {k : Space3} (hk : 4 * ρ < ‖k‖) :
    radialMeshScalarOperator (nativeRadialMeshWindows s j) f k = 0 := by
  let W := nativeRadialMeshWindows s j
  change radialMeshScalarOperator W f k = 0
  unfold radialMeshScalarOperator
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : W.window i k = 0
  · simp only [hi, zero_smul]
  have hk' := not_not.mp (mt (W.supported i k) hi)
  have hWin : (fun p => W.window i p • f p) = 0 := by
    funext p
    by_cases hp : W.window i p = 0
    · simp only [hp, zero_smul, Pi.zero_apply]
    have hp' := not_not.mp (mt (W.supported i p) hp)
    have hk'' : ‖k‖ ≤ radialMeshRadius (W.left i + 2) := hk'.2
    rw [radialMeshRadius_add_two] at hk''
    have hP : ρ < ‖p‖ := by linarith [hp'.1.le]
    simp only [hf p hP, smul_zero, Pi.zero_apply]
  rw [hWin]
  simp [radialMeshLocalReconstruction, radialMeshCoefficient]

/-- The low output of the scalar fitted compression obeys its L² contraction
bound with only a fourfold enlargement of the low input radius. -/
theorem nativeRadialMeshScalar_low_norm_le (s : Schedule) (j : ℕ) (ρ : ℝ) {f : Space3 → ℂ}
    (hf : MemLp ((closedBall (0 : Space3) (4 * ρ)).indicator f) 2 volume) :
    lpNorm ((closedBall (0 : Space3) ρ).indicator
      (radialMeshScalarOperator (nativeRadialMeshWindows s j) f)) 2 volume ≤
      lpNorm ((closedBall (0 : Space3) (4 * ρ)).indicator f) 2 volume := by
  rw [nativeRadialMeshScalar_low_restrict s j ρ f]
  let W := nativeRadialMeshWindows s j
  let g := (closedBall (0 : Space3) (4 * ρ)).indicator f
  let : Fact (0 < W.period) := ⟨W.period_pos⟩
  have hP : MemLp (radialMeshScalarOperator W g) 2 volume := by
    unfold radialMeshScalarOperator
    refine memLp_finsetSum _ fun i _ => ?_
    have hR := radialMeshLocalReconstruction_memLp
      (T := W.period) (a := W.left i) (radialMeshCutoff ⌈s.band j ^ (32 : ℕ)⌉₊)
      (fun p => W.window i p • g p)
    exact hR.of_le_mul (c := 1) ((W.measurable i).aestronglyMeasurable.smul hR.aestronglyMeasurable)
      (.of_forall fun k => by
        rw [one_mul, norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (W.window_abs_le_one i k))
  refine le_trans ?_ (radialMeshScalarOperator_norm_le W hf)
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toNNReal_mono hP.eLpNorm_ne_top
    (eLpNorm_indicator_le _ measurableSet_closedBall.nullMeasurableSet)

/-- The actual scalar mesh preserves the quadratic low-frequency estimate for
any localized physical configuration and current terms. -/
theorem nativeRadialMeshScalar_low_velocity (s : Schedule) (j : ℕ) {ρ ħ : ℝ}
    (hρ : 0 ≤ ρ) (hħ : 0 < ħ) {U : Function3} {J : Vector3}
    (hU : Integrable U) (hJ : ∀ i, Integrable (J i)) :
    lpNorm ((closedBall (0 : Space3) ρ).indicator
      (radialMeshScalarOperator (nativeRadialMeshWindows s j) (scalarVelocitySpectrum ħ U J)))
      2 volume ≤
      (16 * (Real.sqrt (4 * Real.pi / 3) * scalarVelocityFourierFactor / Real.sqrt (2 * ħ))) *
        scalarVelocityL1 U J * ρ ^ 2 := by
  obtain ⟨hM, h⟩ := scalarVelocitySpectrum_low hħ hU hJ (show 0 ≤ 4 * ρ by positivity)
  exact ((nativeRadialMeshScalar_low_norm_le s j ρ hM).trans h).trans_eq (by ring)

/-- A window-normal velocity term `u ω z` in energy coordinates has a
positive half-power in physical amplitude. Its bound applies to both the
actual path and any energy-coordinate difference. -/
theorem normalWindowVelocity_toAmp (c : Constants) (u : ℝ) {y : Amp} (hy : X 1 y) :
    let v := toAmp c (weightedAmp y (fun k => u * (c.hbar * ‖k‖)))
    Amplitude v ∧ normAmp v ≤ |u| * Real.sqrt c.hbar * xNorm 1 y := by
  have he : toAmp c (weightedAmp y (fun k => u * (c.hbar * ‖k‖))) =
      weightedAmp y (fun k => u * Real.sqrt (c.hbar * ‖k‖)) := by
    funext k
    simp only [toAmp, weightedAmp, smul_smul]
    congr 1
    have hp : 0 ≤ c.hbar * ‖k‖ := mul_nonneg c.quantum.le (norm_nonneg _)
    by_cases h : c.hbar * ‖k‖ = 0
    · simp [h]
    have hs : Real.sqrt (c.hbar * ‖k‖) ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne hp (Ne.symm h))).ne'
    calc
      _ = u * ((c.hbar * ‖k‖) / Real.sqrt (c.hbar * ‖k‖)) := by ring
      _ = _ := congrArg (u * ·) ((div_eq_iff hs).mpr (by rw [← pow_two, Real.sq_sqrt hp]))
  dsimp only
  rw [he]
  apply weighted_amplitude_of_X hy (by fun_prop)
  intro k
  rw [pow_one, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul c.quantum.le, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  unfold bracket
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (‖k‖ - 1 / 2)])

end QG.Scalar.Geometry
