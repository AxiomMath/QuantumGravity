import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourExtract
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickTransfer
import QG.Scalar.Fields.Operators.Lines
import QG.Scalar.Integration.Calibration.WeightedAnnihilationParseval

/-! Graph continuity of the displaced ket for the quadratic energy transfer. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields
open private weightAmp_of_bound from QG.Scalar.Integration.Calibration.WeightedAnnihilationParseval
open private reached_wait_capped_power
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false

variable {H : Hilbert} {c : Constants} {S : Sectors H}

theorem idealColour_capped_graph (S : Sectors H) (c : Constants)
    {D : ℝ} {v : H.E} (hv : (S.fock c.hbar).energy.P (Iic D) v = v) {p : ℝ}
    (hp : 0 ≤ p) :
    (S.fock c.hbar).energy.graphBound p v ((1 + max D 0)^p * ‖v‖) := by
  let E := (S.fock c.hbar).energy
  have hWide : E.P (Iic (max D 0)) v = v := by
    conv_lhs => rw [← hv]
    change (E.P (Iic (max D 0)) * E.P (Iic D)) v = v
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic,
      inter_eq_right.mpr (Iic_subset_Iic.mpr (le_max_left _ _))]
    exact hv
  exact reached_wait_capped_power E (S.energyScale c.quantum).nonnegative (le_max_right _ _) hp hWide

/-- The displaced ket regarded as a vector of the laboratory graph domain. -/
def idealColour_displacedKet (S : Sectors H) (c : Constants) {X : Amp} (hX : Amplitude X)
    (hW : Amplitude (weightAmp (softConcentrationWeight c 255) X))
    (v : (idealColourEnergyPower S c).domain) (t : ℝ) : (idealColourEnergyPower S c).domain :=
  ⟨S.displacement (t • X) (v : H.E),
    ((idealColourDisplacement_graph S c hX hW t).choose_spec.2 v).choose⟩

theorem idealColour_displacedKet_zero {X : Amp} (hX : Amplitude X)
    (hW : Amplitude (weightAmp (softConcentrationWeight c 255) X))
    (v : (idealColourEnergyPower S c).domain) :
    idealColour_displacedKet S c hX hW v 0 = v := by
  apply Subtype.ext
  simp [idealColour_displacedKet, S.displacement_zero]

private theorem weight_on_radial_interval {X : Amp} (hX : Amplitude X) {r R : ℝ}
    (hSupp : ∀ k, X k ≠ 0 → ‖k‖ ∈ Icc r R) {w : Space3 → ℝ} (hw : Measurable w)
    (hCont : ContinuousOn w {k | ‖k‖ ∈ Icc r R}) :
    Amplitude (weightAmp w X) := by
  let J : Set Space3 := {k | ‖k‖ ∈ Icc r R}
  have hJ : IsClosed J := isClosed_Icc.preimage continuous_norm
  have hK : IsCompact J := (isCompact_closedBall (0 : Space3) R).of_isClosed_subset hJ (by
    intro k hk
    simpa only [Metric.mem_closedBall, dist_zero_right] using hk.2)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hCont
  have hEq : weightAmp w X = weightAmp (J.indicator w) X := by
    funext k
    by_cases hk : k ∈ J
    · simp [weightAmp, indicator_of_mem hk]
    · have hz : X k = 0 := by
        by_contra hn
        exact hk (hSupp k hn)
      simp [weightAmp, hz]
  rw [hEq]
  refine weightAmp_of_bound hX (hw.indicator hJ.measurableSet) (le_max_right M 0) (fun k => ?_)
  by_cases hk : k ∈ J
  · rw [indicator_of_mem hk, ← Real.norm_eq_abs]
    exact (hM k hk).trans (le_max_left M 0)
  · rw [indicator_of_notMem hk, abs_zero]
    exact le_max_right M 0

/-- A label supported on a compact positive radial interval has the ordinary
one-mode weight and every positive polynomial graph weight. -/
theorem idealColour_radial_interval_weights (c : Constants) {X : Amp} (hX : Amplitude X)
    {r R : ℝ} (hr : 0 < r) (hSupp : ∀ k, X k ≠ 0 → ‖k‖ ∈ Icc r R) :
    Amplitude (weightAmp (labelWeight 1) X) ∧
      ∀ m : ℕ, Amplitude (weightAmp (softConcentrationWeight c m) X) := by
  constructor
  · apply weight_on_radial_interval hX hSupp (LabelBounds.measurable_labelWeight 1)
    unfold labelWeight
    apply (continuousOn_const.add continuous_norm.continuousOn |>.pow 1).mul
    apply continuousOn_const.add
    exact continuous_norm.continuousOn.rpow_const (fun k hk => Or.inl (hr.trans_le hk.1).ne')
  · intro m
    have hCont : Continuous (softConcentrationWeight c m) := by
      unfold softConcentrationWeight
      fun_prop
    exact weight_on_radial_interval hX hSupp hCont.measurable hCont.continuousOn

private theorem uniform_displaced_high_graph {X : Amp} (hX : Amplitude X)
    (hWX : Amplitude (weightAmp (softConcentrationWeight c 508) X))
    {D : ℝ} {v : H.E} (hv : (S.fock c.hbar).energy.P (Iic D) v = v) :
    ∃ C ≥ (0 : ℝ), ∀ t : ℝ, |t| ≤ 1 →
      (S.fock c.hbar).energy.graphBound 506 (S.displacement (t • X) v) C := by
  let E := (S.fock c.hbar).energy
  let ω (k : Space3) := c.hbar * ‖k‖
  let W := softConcentrationWeight c 508
  let A := (pairAmp X (weightAmp ω X)).re
  let R := max (1 + max 0 A) (max (1 + max D 0) (normAmp (weightAmp W X)^2))
  have hR : 1 ≤ R := le_trans (le_add_of_nonneg_right (le_max_left 0 A)) (le_max_left _ _)
  have hRcap : 1 + max D 0 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRweight : normAmp (weightAmp W X)^2 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨K, hK, hBall⟩ := softBall_displacement (c := c) S 506
  have hTop : E.graphBound 506 v (‖v‖ * R^506) := by
    obtain ⟨z, hz, hNorm⟩ := idealColour_capped_graph S c hv (by norm_num : (0 : ℝ) ≤ 506)
    refine ⟨z, hz, hNorm.trans ?_⟩
    rw [show (506 : ℝ) = ((506 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_comm ‖v‖]
    gcongr
  refine ⟨K * ‖v‖ * R^506, by positivity [zero_le_one.trans hK, zero_le_one.trans hR], ?_⟩
  intro t ht
  have htSq : t^2 ≤ 1 := by
    have h : t^2 ≤ (1 : ℝ)^2 := sq_le_sq.2 (by simpa only [abs_one] using ht)
    simpa only [one_pow] using h
  have hRad : 1 + (pairAmp (t • X) (weightAmp ω (t • X))).re ≤ R := by
    rw [weightAmp_real_smul]
    change 1 + (pairAmp ((t : ℂ) • X) ((t : ℂ) • weightAmp ω X)).re ≤ R
    rw [pair_smul_left, pair_smul_right, Complex.conj_ofReal]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    calc
      _ = 1 + t^2 * A := by dsimp only [A]; ring
      _ ≤ 1 + max 0 A := by
        gcongr
        exact (mul_le_mul_of_nonneg_left (le_max_right 0 A) (sq_nonneg t)).trans
          (mul_le_of_le_one_left (le_max_left 0 A) htSq)
      _ ≤ R := le_max_left _ _
  have hW : Amplitude (weightAmp W (t • X)) := by
    rw [weightAmp_real_smul]
    exact amplitude_smul (t : ℂ) hWX
  have hNorm : normAmp (weightAmp W (t • X)) ≤ Real.sqrt R := by
    rw [weightAmp_real_smul]
    change normAmp ((t : ℂ) • weightAmp W X) ≤ Real.sqrt R
    rw [← ampLp_norm (amplitude_smul (t : ℂ) hWX), ampLp_smul (t : ℂ) hWX,
      norm_smul, ampLp_norm hWX, Complex.norm_real, Real.norm_eq_abs]
    have hN : 0 ≤ normAmp (weightAmp W X) := Real.sqrt_nonneg _
    exact (mul_le_of_le_one_left hN ht).trans
      ((Real.le_sqrt hN (zero_le_one.trans hR)).2 hRweight)
  exact (hBall hR (amplitude_smul (t : ℂ) hX) hRad hW hNorm le_rfl hTop).1

/-- On a bounded-energy ket the annular displacement is continuous in the
laboratory graph, hence after application of a graph-bounded column. -/
theorem idealColour_displacedKet_tendsto
    {T : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E} (hT : IdealColourGraphBound S c T)
    {X : Amp} (hX : Amplitude X)
    (hHigh : Amplitude (weightAmp (softConcentrationWeight c 508) X))
    (hW : Amplitude (weightAmp (softConcentrationWeight c 255) X))
    {D : ℝ} (v : (idealColourEnergyPower S c).domain)
    (hv : (S.fock c.hbar).energy.P (Iic D) (v : H.E) = (v : H.E)) :
    Tendsto (fun t => T (idealColour_displacedKet S c hX hW v t)) (𝓝 0) (𝓝 (T v)) := by
  let E := (S.fock c.hbar).energy
  let A := idealColourEnergyPower S c
  let V := idealColour_displacedKet S c hX hW v
  have hE := (S.energyScale c.quantum).nonnegative
  obtain ⟨C, hC, hUniform⟩ := uniform_displaced_high_graph hX hHigh hv
  obtain ⟨z, hz, _⟩ := idealColour_capped_graph S c hv (by norm_num : (0 : ℝ) ≤ 506)
  let K := C + ‖z‖
  have hBound : ∀ᶠ t in 𝓝 (0 : ℝ), ‖A (V t - v)‖ ≤ Real.sqrt (‖((V t : H.E) - v)‖ * K) := by
    filter_upwards [(continuous_abs.continuousAt (x := (0 : ℝ))).eventually_le_const
      (show |(0 : ℝ)| < (1 : ℝ) by norm_num)] with t ht
    obtain ⟨w, hw, hwN⟩ := hUniform t ht
    have hlo := (powerZero E ((V t : H.E) - v) ((V t : H.E) - v)).mpr rfl
    have hhi : Graph (E.power 506) ((V t : H.E) - v) (w - z) := graphSub hw hz
    obtain ⟨y, hy, hyN⟩ := powerMidpoint hE (by norm_num : (0 : ℝ) ≤ 506) hlo hhi
    have hEq : A (V t - v) = y :=
      graphUnique ⟨(V t - v).property, rfl⟩
        (by simpa only [Submodule.coe_sub, show ((0 : ℝ) + 506) / 2 = 253 by norm_num]
          using hy)
    rw [hEq]
    apply (Real.le_sqrt (norm_nonneg _) (by positivity [hC])).2
    exact hyN.trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add_left hwN ‖z‖))
      (norm_nonneg _))
  have hV : Tendsto (fun t => (V t : H.E)) (𝓝 0) (𝓝 (v : H.E)) := by
    simpa only [V, idealColour_displacedKet, zero_smul, S.displacement_zero] using
      (ordinary_continuous S hX (v : H.E)).continuousAt (x := (0 : ℝ)).tendsto
  have hDiff := tendsto_iff_norm_sub_tendsto_zero.mp hV
  obtain ⟨B, hB, hT⟩ := hT
  have hS : Tendsto (fun t => B * (‖((V t : H.E) - v)‖ +
      Real.sqrt (‖((V t : H.E) - v)‖ * K))) (𝓝 0) (𝓝 0) := by
    simpa only [zero_mul, Real.sqrt_zero, add_zero, mul_zero] using
      (hDiff.add (hDiff.mul_const K).sqrt).const_mul B
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hS
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hBound] with t ht
  change ‖T (V t) - T v‖ ≤ _
  rw [← map_sub]
  rw [← Submodule.coe_sub] at ht ⊢
  exact (hT (V t - v)).trans (mul_le_mul_of_nonneg_left (add_le_add_right ht _) hB)

end QG.Scalar.Dynamics.Radiation
