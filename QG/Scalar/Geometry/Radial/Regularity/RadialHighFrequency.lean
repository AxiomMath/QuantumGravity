import QG.Scalar.Geometry.Flow.ScaleCalculus
import QG.Scalar.Geometry.Flow.ScaleLimit

/-! The upper frequency cutoff and its one-spare-derivative defect. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Canonical.BH.RegularFlow
open private cutSymbol cutSymbol_bound cutSymbol_measurable coordinates_ae
  from QG.Scalar.Geometry.Flow.CutFlowMultiplier
open private phaseRatio phaseRatio_measurable phaseRatio_bound bracket_one_le
  from QG.Scalar.Geometry.Flow.ScaleCalculus

private theorem radial_bracket_pos (x : Space3) : 0 < bracket x := by
  unfold bracket
  positivity

private theorem radial_norm_le_bracket (x : Space3) : ‖x‖ ≤ bracket x := by
  rw [bracket]
  exact Real.le_sqrt_of_sq_le (by linarith)

private def radialHighLiftSymbol (n : ℕ) : Space3 → ℂ :=
  (Metric.ball (0 : Space3) (n : ℝ)).indicator (fun k => (bracket k : ℂ))

private theorem radialHighLift_measurable (n : ℕ) : Measurable (radialHighLiftSymbol n) :=
  (show Measurable (fun k : Space3 => (bracket k : ℂ)) by unfold bracket; fun_prop).indicator
    measurableSet_ball

private theorem radialHighLift_bound (n : ℕ) (x : Space3) :
    ‖radialHighLiftSymbol n x‖ ≤ Real.sqrt (1 + (n : ℝ)^2) := by
  by_cases hx : x ∈ Metric.ball (0 : Space3) (n : ℝ)
  · have hn := (mem_ball_zero_iff.mp hx).le
    rw [radialHighLiftSymbol, indicator_of_mem hx, Complex.norm_real,
      Real.norm_of_nonneg (radial_bracket_pos x).le, bracket]
    exact Real.sqrt_le_sqrt (by gcongr)
  · rw [radialHighLiftSymbol, indicator_of_notMem hx, norm_zero]
    positivity

/-- Raising the Sobolev order by one is bounded after the upper cutoff.
The multiplier equals the full bracket at all frequencies below the cutoff. -/
def radialHighLift (n : ℕ) : Phase →L[ℝ] Phase :=
  mulPhase (radialHighLift_measurable n) (radialHighLift_bound n)

theorem radialHighLift_opNorm (n : ℕ) :
    ‖radialHighLift n‖ ≤ Real.sqrt (1 + (n : ℝ)^2) :=
  mulPhase_opNorm (radialHighLift_measurable n) (radialHighLift_bound n)

private theorem radial_energyCutoff_smooth {y : Amp} (hy : X 0 y) (n : ℕ) :
    SmoothEnergy (energyCutoff n y) := by
  intro m
  let S := Metric.ball (0 : Space3) (n : ℝ)
  let w := S.indicator fun k => bracket k ^ m
  have hw : Measurable w := ((show Measurable bracket by unfold bracket; fun_prop).pow_const m).indicator
    measurableSet_ball
  have hBound (k : Space3) : |w k| ≤ Real.sqrt (1 + (n : ℝ)^2) ^ m * bracket k ^ (0 : ℕ) := by
    rw [pow_zero, mul_one]
    by_cases hk : k ∈ S
    · rw [show w k = bracket k ^ m from indicator_of_mem hk _, abs_of_nonneg (pow_nonneg (radial_bracket_pos k).le _)]
      have hn : ‖k‖ ≤ n := (mem_ball_zero_iff.mp hk).le
      exact pow_le_pow_left₀ (radial_bracket_pos k).le
        (Real.sqrt_le_sqrt (by gcongr)) m
    · rw [show w k = 0 from indicator_of_notMem hk _, abs_zero]
      positivity
  have hEq : xWeight m (energyCutoff n y) = weightedAmp y w := by
    funext k
    by_cases hk : k ∈ S <;> simp [energyCutoff, xWeight, weightedAmp, w, S, hk]
  change Amplitude (xWeight m (energyCutoff n y))
  rw [hEq]
  exact (weighted_amplitude_of_X hy hw hBound).1

/-- The one-order bounded transfer computes the actual weight on a cut amplitude. -/
theorem radialHighLift_coordinates (n m : ℕ) {y : Amp} (hy : X m y) :
    radialHighLift n (coordinates m y) = coordinates (m+1) (energyCutoff n y) := by
  funext i
  apply Lp.ext
  have hy₀ := (lower_X (Nat.zero_le _) hy).1
  filter_upwards [mulPhase_ae (radialHighLift_measurable n) (radialHighLift_bound n)
      (coordinates m y) i, coordinates_ae hy i,
      coordinates_ae (radial_energyCutoff_smooth hy₀ n (m+1)) i] with k h₁ h₂ h₃
  unfold radialHighLift
  rw [h₁,h₂,h₃]
  by_cases hk : k ∈ Metric.ball (0 : Space3) (n : ℝ)
  · simp only [radialHighLiftSymbol, energyCutoff, indicator_of_mem hk, xWeight,
      weightedAmp, Pi.smul_apply, Complex.real_smul, pow_succ, Complex.ofReal_mul]
    ring
  · simp [radialHighLiftSymbol, energyCutoff, xWeight, weightedAmp, hk]

/-- Removing the upper cutoff on already lowered coordinates costs
one reciprocal cutoff radius in physical Fourier Lebesgue L². -/
theorem radialHighCut_tail (n : ℕ) (p : Phase) :
    ‖cutP n (scaleBase p) - scaleBase p‖ ≤ (2 * ((n : ℝ)+1)⁻¹) * ‖p‖ := by
  let w := phaseRatio (fun _ => 1) 1
  have hW : Measurable w := phaseRatio_measurable measurable_const 1
  have hw (k : Space3) : ‖w k‖ ≤ 1 :=
    phaseRatio_bound (fun x => by rw [abs_one]; exact bracket_one_le x) (by simp) k
  have hC : 0 ≤ 2 * ((n : ℝ)+1)⁻¹ := by positivity
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg _))).mpr
  intro i
  refine (Lp.norm_le_mul_norm_of_ae_le_mul
    (f := (cutP n (scaleBase p) - scaleBase p) i) (g := p i) ?_).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm p i) hC)
  filter_upwards [Lp.coeFn_sub (cutP n (scaleBase p) i) (scaleBase p i),
    mulPhase_ae (cutSymbol_measurable n) (cutSymbol_bound n) (scaleBase p) i,
    mulPhase_ae hW hw p i] with k hsub hcut hscale
  change ‖(cutP n (scaleBase p) - scaleBase p) i k‖ ≤ _
  change (scaleBase p i) k = _ at hscale
  rw [show (cutP n (scaleBase p) - scaleBase p) i k = _ from hsub, Pi.sub_apply, show cutP n (scaleBase p) i k = _ from hcut, hscale]
  by_cases hk : k ∈ Metric.ball (0 : Space3) (n : ℝ)
  · simp only [cutSymbol, indicator_of_mem hk, one_mul, sub_self, norm_zero]
    positivity
  · have hn : (n : ℝ) ≤ ‖k‖ := le_of_not_gt (fun h => hk (mem_ball_zero_iff.mpr h))
    have hb : 1 ≤ bracket k := bracket_one_le k
    have hden : (n : ℝ) + 1 ≤ 2 * bracket k := by linarith [radial_norm_le_bracket k]
    have hwk : ‖w k‖ ≤ 2 * ((n : ℝ)+1)⁻¹ := by
      dsimp only [w,phaseRatio]
      rw [one_mul, Complex.norm_real, one_div, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (radial_bracket_pos k).le), ← div_eq_mul_inv]
      exact (le_div_iff₀ (by positivity)).2
        ((inv_mul_le_iff₀ (radial_bracket_pos k)).2 (by simpa [mul_comm] using hden))
    simp only [cutSymbol, indicator_of_notMem hk, zero_mul, zero_sub, norm_neg, norm_mul]
    exact mul_le_mul_of_nonneg_right hwk (norm_nonneg _)

/-- The upper cutoff discards only the high tail of an order-m state. -/
theorem radialHighCut_coordinates_tail (n m : ℕ) {y : Amp} (hy : X (m+1) y) :
    ‖cutP n (coordinates m y) - coordinates m y‖ ≤
      (2 * ((n : ℝ)+1)⁻¹) * ‖coordinates (m+1) y‖ := by
  rw [coordinates_lower hy]
  exact radialHighCut_tail n _

end QG.Scalar.Geometry.Dirichlet
