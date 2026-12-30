import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftConcentration

/-! Rapid exclusion away from the exact energy centre of the displaced
comoving column. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields
open private softConcentration_approx from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftConcentration
open private positivePower_of_upper_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {H : Hilbert}

/-- A centred moment controls any spectral projection whose energies are
separated from the centre. -/
private theorem broad_energy_tail_of_moment (E : Spectrum H) {I : Set ℝ}
    (hI : MeasurableSet I) {d a : ℝ} (hd : 0 < d) (hGap : ∀ e ∈ I, d ≤ |e-a|)
    (N : ℕ) {v z : H.E}
    (hz : Graph (E.mult fun e => ((e-a : ℝ) : ℂ)^N) v z) :
    ‖E.P I v‖ ≤ (d⁻¹)^N * ‖z‖ := by
  obtain ⟨w, hw, hwN⟩ := graphOfDomination (indBB hI).1 (by fun_prop) hz
    (show 0 ≤ (d⁻¹)^N by positivity) (Eventually.of_forall fun e => by
      by_cases he : e ∈ I
      · have hBase := mul_le_mul_of_nonneg_left (hGap e he) (inv_nonneg.mpr hd.le)
        rw [inv_mul_cancel₀ hd.ne'] at hBase
        rw [show ind I e = 1 by simp [ind, he], norm_one, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, ← mul_pow]
        exact one_le_pow₀ hBase
      · simp only [ind, indicator_of_notMem he, norm_zero]
        positivity)
  rwa [graphUnique hw (graphBounded E (indBB hI) v), boundedInd E hI] at hwN

/-- Uniform rapid decay on measurable energy sets separated from the exact
displaced centre by the stated comoving gap. -/
theorem broad_displaced_energy (S : Sectors H) {c : Constants}
    (A : ℕ → ℝ → ℝ) (hA : ∀ m, subpower atTop id (A m) 0) (j : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ m, Amplitude (weightAmp (softConcentrationWeight c m) f) ∧
        normAmp (weightAmp (softConcentrationWeight c m) f) ≤ A m l) →
      ∀ {v : H.E}, (S.fock c.hbar).energy.P (Iic (l^(91/100:ℝ))) v = v →
      let a := (pairAmp (l • f) (weightAmp (fun k => c.hbar*‖k‖) (l • f))).re
      ∀ {I : Set ℝ}, MeasurableSet I → (∀ e ∈ I, l^(19/10:ℝ) ≤ |e-a|) →
        ‖(S.fock c.hbar).energy.P I (S.displacement (l • f) v)‖ ≤ l^(-(j:ℝ))*‖v‖ := by
  let N := 4*j
  obtain ⟨C, hC, hApprox⟩ := softConcentration_approx (c := c) S N
  filter_upwards [eventually_ge_atTop (1:ℝ), hA (N+2) (1/10) (by norm_num),
    (tendsto_rpow_atTop (show (0:ℝ) < 1/20 by norm_num)).eventually_ge_atTop (8+4*C)]
    with l hl hAprice hAbsorb
  intro f hf hWeights v hv a I hI hGap
  let E := (S.fock c.hbar).energy
  let R := 1+l
  let d := l^(19/10:ℝ)/2
  let g := l • f
  let W := normAmp (weightAmp (softConcentrationWeight c (N+2)) g)
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hR : 1 ≤ R := by dsimp only [R]; linarith
  have hd : 0 < d := by dsimp only [d]; positivity
  have hCap : ∀ᵐ e ∂E.law v, e ≤ l := by
    have hSupp : ∀ᵐ e ∂E.law v, e ≤ l^(91/100:ℝ) := by
      change E.P (Iic (l^(91/100:ℝ))) v = v at hv
      conv in E.law v => rw [← hv, projLaw E measurableSet_Iic]
      exact ae_restrict_mem measurableSet_Iic
    have hScale : l^(91/100:ℝ) ≤ l := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hl (show (91/100:ℝ) ≤ 1 by norm_num)
    exact hSupp.mono (fun _ he => he.trans hScale)
  have hInit (p : ℝ) (hp : p ∈ Icc (0:ℝ) (N:ℝ)) :
      E.graphBound p v (‖v‖*R^p) := by
    rw [mul_comm]
    exact positivePower_of_upper_support E (S.energyScale c.quantum).nonnegative hp.1 hl₀.le hCap
  have hgW : Amplitude (weightAmp (softConcentrationWeight c (N+2)) g) := by
    rw [show g = l • f from rfl, weightAmp_real_smul]
    exact line_valid (hWeights (N+2)).1 l
  have hW : W ≤ l^(11/10:ℝ) := by
    dsimp only [W, g]
    rw [weightAmp_real_smul, normAmp_real_smul _ (hWeights (N+2)).1, abs_of_pos hl₀]
    have hBound : normAmp (weightAmp (softConcentrationWeight c (N+2)) f) ≤ l^(1/10:ℝ) :=
      (hWeights (N+2)).2.trans ((le_abs_self _).trans (by simpa only [id_eq, zero_add] using hAprice))
    calc
      _ ≤ l * l^(1/10:ℝ) := mul_le_mul_of_nonneg_left hBound hl₀.le
      _ = _ := by nth_rw 1 [← Real.rpow_one l]; rw [← Real.rpow_add hl₀]; norm_num
  have hRoot : R^(1/2:ℝ) ≤ 2*l^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    calc
      _ ≤ Real.sqrt (4*l) := Real.sqrt_le_sqrt (by dsimp only [R]; linarith)
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]; norm_num
  have hBase : 2*R + C*W*R^(1/2:ℝ) ≤ (4+2*C)*l^(8/5:ℝ) := by
    have hDiag : 2*R ≤ 4*l^(8/5:ℝ) := by
      have hL : l ≤ l^(8/5:ℝ) := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hl (show (1:ℝ) ≤ 8/5 by norm_num)
      calc
        _ ≤ 4*l := by dsimp only [R]; linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hL (by norm_num)
    have hLinear : C*W*R^(1/2:ℝ) ≤ (2*C)*l^(8/5:ℝ) := calc
      _ ≤ C*l^(11/10:ℝ)*(2*l^(1/2:ℝ)) := by gcongr
      _ = (2*C)*(l^(11/10:ℝ)*l^(1/2:ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hl₀]; norm_num
    exact (add_le_add hDiag hLinear).trans_eq (add_mul _ _ _).symm
  have hPrice : d⁻¹ * (2*R + C*W*R^(1/2:ℝ)) ≤ l^(-1/4:ℝ) := calc
    _ ≤ d⁻¹ * ((4+2*C)*l^(8/5:ℝ)) := mul_le_mul_of_nonneg_left hBase (by positivity)
    _ = (8+4*C)*l^(-3/10:ℝ) := by
      have hD : d⁻¹ = 2*l^(-(19/10):ℝ) := by
        dsimp only [d]
        rw [inv_div, div_eq_mul_inv, Real.rpow_neg hl₀.le]
      rw [hD, show 2*l^(-(19/10):ℝ)*((4+2*C)*l^(8/5:ℝ)) =
        (8+4*C)*(l^(-(19/10):ℝ)*l^(8/5:ℝ)) by ring, ← Real.rpow_add hl₀]
      norm_num
    _ ≤ l^(1/20:ℝ)*l^(-3/10:ℝ) := mul_le_mul_of_nonneg_right hAbsorb (by positivity)
    _ = _ := by rw [← Real.rpow_add hl₀]; norm_num
  have hPower : (d⁻¹ * (2*R + C*W*R^(1/2:ℝ)))^N ≤ l^(-(j:ℝ)) := calc
    _ ≤ (l^(-1/4:ℝ))^N := pow_le_pow_left₀
      (by positivity [show 0 ≤ R from zero_le_one.trans hR, show 0 ≤ W from Real.sqrt_nonneg _])
      hPrice N
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hl₀.le]
      congr 1
      dsimp only [N]
      push_cast
      ring
  obtain ⟨u, q, hu, hq, hGraphs⟩ := hApprox (line_valid hf l) hgW hR (norm_nonneg v) hInit
  have hCentre : Tendsto q atTop (𝓝 a) := by
    simpa only [add_sub_cancel_left] using hq
  apply le_of_tendsto (((E.P I).continuous.tendsto _).comp hu).norm
  filter_upwards [Metric.tendsto_nhds.1 hCentre d hd] with n hn
  have hSep (e : ℝ) (he : e ∈ I) : d ≤ |e-q n| := by
    rw [Real.dist_eq] at hn
    have h := abs_sub_le e (q n) a
    have he' := hGap e he
    dsimp only [d] at hn ⊢
    linarith
  obtain ⟨_, z, hz, hzN⟩ := hGraphs n
  refine (broad_energy_tail_of_moment E hI hd hSep N hz).trans ?_
  change ‖z‖ ≤ ‖v‖ * (2*R+C*W*R^(1/2:ℝ))^N at hzN
  calc
    _ ≤ (d⁻¹)^N * (‖v‖ * (2*R+C*W*R^(1/2:ℝ))^N) :=
      mul_le_mul_of_nonneg_left hzN (by positivity)
    _ = (d⁻¹ * (2*R+C*W*R^(1/2:ℝ)))^N * ‖v‖ := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hPower (norm_nonneg _)

end QG.Scalar.Dynamics.Radiation
