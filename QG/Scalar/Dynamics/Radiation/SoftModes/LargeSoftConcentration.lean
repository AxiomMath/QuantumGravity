import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftConcentrationMoments
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInfraredCut
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

/-! Lower energy exclusion on the large displaced comoving column. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields Removal
open private softConcentration_centeredMoments from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftConcentrationMoments
open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private positivePower_of_upper_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private returnLabelCut returnLabelCut_measurable returnLabelCut_weighted
  returnLabelCut_tendsto amp_indicator_norm_le weightAmp_indicator smul_amp_indicator
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInfraredCut

variable {H : Hilbert} {c : Constants}

/-- Polynomial moments of the energy amplitude, with no inverse
frequency at the origin. -/
def softConcentrationWeight (c : Constants) (m : ℕ) (k : Space3) : ℝ :=
  (1 + ‖k‖)^m * Real.sqrt (c.hbar * ‖k‖)

private theorem softConcentration_labels (c : Constants) (N : ℕ) {g : Amp} (hg : Amplitude g)
    (hW : Amplitude (weightAmp (softConcentrationWeight c (N+2)) g)) :
    let ω (k : Space3) := c.hbar * ‖k‖
    Amplitude (weightAmp ω g) ∧ Amplitude (weightAmp ω (weightAmp ω g)) ∧
      Amplitude (weightAmp (linearRemovalWeight N) (Complex.I • weightAmp ω g)) ∧
      normAmp (weightAmp (linearRemovalWeight N) (Complex.I • weightAmp ω g)) ≤
        2*Real.sqrt c.hbar*normAmp (weightAmp (softConcentrationWeight c (N+2)) g) := by
  intro ω
  let W := softConcentrationWeight c (N+2)
  have hω : Measurable ω := measurable_const.mul measurable_norm
  have hω₀ (k : Space3) : 0 ≤ ω k := mul_nonneg c.quantum.le (norm_nonneg _)
  have hW₀ (k : Space3) : 0 ≤ W k := by dsimp only [W, softConcentrationWeight]; positivity
  have hRoot (k : Space3) : Real.sqrt (ω k) ≤ Real.sqrt c.hbar * (1+‖k‖) := by
    rw [show ω k = c.hbar*‖k‖ from rfl, Real.sqrt_mul c.quantum.le]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    exact (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg k, sq_nonneg ‖k‖]⟩)
  have hPow (k : Space3) {j : ℕ} (hj : j ≤ N+2) :
      (1+‖k‖)^j ≤ (1+‖k‖)^(N+2) := pow_le_pow_right₀ (by simp) hj
  obtain ⟨hgω, _⟩ := weightAmp_budget hg hω hW (Real.sqrt_nonneg c.hbar) (fun k => by
    rw [abs_of_nonneg (hω₀ k), abs_of_nonneg (hW₀ k)]
    calc
      ω k = Real.sqrt (ω k) * Real.sqrt (ω k) := (Real.mul_self_sqrt (hω₀ k)).symm
      _ ≤ (Real.sqrt c.hbar * (1+‖k‖))*Real.sqrt (ω k) :=
        mul_le_mul_of_nonneg_right (hRoot k) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt c.hbar * W k := by
        dsimp only [W, softConcentrationWeight]
        rw [mul_assoc]
        gcongr
        exact (pow_one _).symm.trans_le (hPow k (by omega : 1 ≤ N+2)))
  have hωω : Amplitude (weightAmp ω (weightAmp ω g)) := by
    have hEq : weightAmp ω (weightAmp ω g) = weightAmp (fun k => ω k * ω k) g := by
      funext k i
      simp only [weightAmp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc]
    rw [hEq]
    apply (weightAmp_budget hg (hω.mul hω) hW
      (mul_nonneg (Real.sqrt_nonneg c.hbar) c.quantum.le) (fun k => ?_)).1
    change |ω k*ω k| ≤ Real.sqrt c.hbar*c.hbar*|W k|
    rw [abs_of_nonneg (mul_nonneg (hω₀ k) (hω₀ k)), abs_of_nonneg (hW₀ k)]
    calc
      ω k*ω k = (Real.sqrt (ω k)*Real.sqrt (ω k))*ω k := by
        rw [Real.mul_self_sqrt (hω₀ k)]
      _ = (Real.sqrt (ω k)*ω k)*Real.sqrt (ω k) := by ring
      _ ≤ (Real.sqrt c.hbar*(1+‖k‖)*ω k)*Real.sqrt (ω k) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hRoot k) (hω₀ k))
          (Real.sqrt_nonneg _)
      _ ≤ (Real.sqrt c.hbar*c.hbar)*W k := by
        dsimp only [ω,W,softConcentrationWeight]
        rw [show Real.sqrt c.hbar * (1+‖k‖) * (c.hbar*‖k‖) =
          (Real.sqrt c.hbar*c.hbar)*((1+‖k‖)*‖k‖) by ring, mul_assoc]
        have hBound : (1+‖k‖)*‖k‖ ≤ (1+‖k‖)^(N+2) := calc
          _ ≤ (1+‖k‖)^2 := by
            rw [pow_two]
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ ≤ _ := hPow k (show 2 ≤ N+2 by omega)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBound (Real.sqrt_nonneg _))
          (mul_nonneg (Real.sqrt_nonneg _) c.quantum.le)
  let w (k : Space3) := linearRemovalWeight N k * ω k
  have hw : Measurable w := ((measurable_const.add measurable_norm).pow_const N |>.mul
    measurable_removalWeight).mul hω
  obtain ⟨hWg, hWgN⟩ := weightAmp_budget hg hw hW
    (show 0 ≤ 2*Real.sqrt c.hbar by positivity) (fun k => by
    have hNonneg : 0 ≤ w k := mul_nonneg
      (mul_nonneg (by positivity) (removalWeight_nonneg k)) (hω₀ k)
    rw [abs_of_nonneg hNonneg, abs_of_nonneg (hW₀ k)]
    by_cases hk : k = 0
    · simp [w, ω, hk, W, softConcentrationWeight]
    · have hr : 0 < ‖k‖ := norm_pos_iff.mpr hk
      have hInv : Real.sqrt ‖k‖ * ‖k‖^(-1/2 : ℝ) = 1 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hr]
        norm_num
      have hLinear : ω k * removalWeight k =
          Real.sqrt c.hbar * Real.sqrt (ω k) * (Real.sqrt ‖k‖+1) := by
        dsimp only [ω, removalWeight]
        rw [Real.sqrt_mul c.quantum.le]
        have ht : c.hbar = Real.sqrt c.hbar * Real.sqrt c.hbar :=
          (Real.mul_self_sqrt c.quantum.le).symm
        calc
          _ = c.hbar*(Real.sqrt ‖k‖*Real.sqrt ‖k‖)*(1+‖k‖^(-1/2 : ℝ)) := by
            rw [Real.mul_self_sqrt hr.le]
          _ = c.hbar * (Real.sqrt ‖k‖*(Real.sqrt ‖k‖*(1+‖k‖^(-1/2 : ℝ)))) := by ring
          _ = _ := by rw [mul_add, mul_one, hInv, ← mul_assoc (Real.sqrt c.hbar), ← ht, mul_assoc]
      have hs : Real.sqrt ‖k‖+1 ≤ 2*(1+‖k‖) := by
        have hh : Real.sqrt ‖k‖ ≤ 1+‖k‖ :=
          Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg ‖k‖]⟩
        linarith [hr.le]
      calc
        w k = (1+‖k‖)^N * (ω k * removalWeight k) := by
          dsimp only [w, linearRemovalWeight]
          ring
        _ ≤ (1+‖k‖)^N * (Real.sqrt c.hbar * Real.sqrt (ω k) * (2*(1+‖k‖))) := by
          rw [hLinear]
          gcongr
        _ = (2*Real.sqrt c.hbar)*((1+‖k‖)^(N+1)*Real.sqrt (ω k)) := by rw [pow_succ]; ring
        _ ≤ _ := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hPow k (show N+1 ≤ N+2 by omega))
              (Real.sqrt_nonneg _)) (by positivity))
  have hEq : weightAmp (linearRemovalWeight N) (Complex.I • weightAmp ω g) =
      Complex.I • weightAmp w g := by
    funext k i
    simp only [w, weightAmp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  rw [hEq]
  refine ⟨hgω, hωω, amplitude_smul _ hWg, ?_⟩
  rwa [← ampLp_norm (amplitude_smul Complex.I hWg), ampLp_smul _ hWg,
    norm_smul, Complex.norm_I, one_mul, ampLp_norm hWg]

private theorem softConcentration_tail_of_moment (E : Spectrum H) {d a : ℝ}
    (hd : 0 < d) (ha : 3*d/4 ≤ a) (N : ℕ) {v z : H.E}
    (hz : Graph (E.mult fun e => ((e-a : ℝ) : ℂ)^N) v z) :
    ‖E.P (Iio (d/2)) v‖ ≤ (4/d)^N * ‖z‖ := by
  let I := Iio (d/2)
  let hI : MeasurableSet I := measurableSet_Iio
  obtain ⟨w, hw, hwN⟩ := graphOfDomination (indBB hI).1 (by fun_prop) hz
    (show 0 ≤ (4/d)^N by positivity) (Eventually.of_forall fun e => by
      by_cases he : e ∈ I
      · have he' : e < d/2 := he
        have hGap : d/4 ≤ |e-a| := by rw [abs_of_nonpos (by linarith)]; linarith
        have hBase : 1 ≤ (4/d)*|e-a| := by
          have h := mul_le_mul_of_nonneg_left hGap (show 0 ≤ 4/d by positivity)
          rwa [show (4/d)*(d/4) = 1 by field_simp] at h
        rw [show ind I e = 1 by simp [ind, he], norm_one, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, ← mul_pow]
        exact one_le_pow₀ hBase
      · simp only [ind, indicator_of_notMem he, norm_zero]
        positivity)
  rwa [graphUnique hw (graphBounded E (indBB hI) v), boundedInd E hI] at hwN

/-- A common sequence of infrared truncations controls the centred powers
and its centre converges on the original displacement. The incident graph
bounds may use any radius R at least one. -/
private theorem softConcentration_approx (S : Sectors H) (N : ℕ) :
    ∃ C > (0 : ℝ), ∀ {g : Amp}, Amplitude g →
      Amplitude (weightAmp (softConcentrationWeight c (N+2)) g) →
      ∀ {R B : ℝ}, 1 ≤ R → 0 ≤ B → ∀ {v : H.E},
      (∀ p ∈ Icc (0 : ℝ) (N : ℝ), (S.fock c.hbar).energy.graphBound p v (B*R^p)) →
      let d := 1 + (pairAmp g (weightAmp (fun k => c.hbar * ‖k‖) g)).re
      ∃ u : ℕ → H.E, ∃ a : ℕ → ℝ, Tendsto u atTop (𝓝 (S.displacement g v)) ∧
        Tendsto a atTop (𝓝 (d-1)) ∧ ∀ n, ‖u n‖ = ‖v‖ ∧
          ∃ z, Graph ((S.fock c.hbar).energy.mult fun e => ((e-a n : ℝ) : ℂ)^N) (u n) z ∧
            ‖z‖ ≤ B * (2*R+C*normAmp (weightAmp (softConcentrationWeight c (N+2)) g)*
              R^(1/2 : ℝ))^N := by
  obtain ⟨D, hD, hMoment⟩ := softConcentration_centeredMoments (c := c) S N
  let C := D*(2*Real.sqrt c.hbar)
  have hC : 0 < C := by dsimp only [C]; positivity [c.quantum]
  refine ⟨C, hC, ?_⟩
  intro g hg hW R B₀ hR hB₀ v hv d
  let ω (k : Space3) := c.hbar*‖k‖
  let gCut (n : ℕ) := (returnLabelCut n).indicator g
  let aCut (n : ℕ) := (pairAmp (gCut n) (weightAmp ω (gCut n))).re
  let B := normAmp (weightAmp (softConcentrationWeight c (N+2)) g)
  obtain ⟨hω, hωω, hExact, hExactN⟩ := softConcentration_labels c N hg hW
  have hGc (n : ℕ) : Amplitude (gCut n) := amplitude_indicator hg (returnLabelCut_measurable n)
  have hωc (n : ℕ) : Amplitude (weightAmp ω (gCut n)) := by
    simpa only [gCut, weightAmp_indicator] using amplitude_indicator hω (returnLabelCut_measurable n)
  have hCutW (n : ℕ) : Amplitude (weightAmp (labelWeight 1) (gCut n)) :=
    returnLabelCut_weighted c.quantum hg hω n
  have hωcW (n : ℕ) : Amplitude (weightAmp ω (weightAmp (labelWeight 1) (gCut n))) := by
    have hEq : weightAmp ω (weightAmp (labelWeight 1) (gCut n)) =
        weightAmp (labelWeight 1) ((returnLabelCut n).indicator (weightAmp ω g)) := by
      rw [← weightAmp_indicator]
      funext k i
      simp only [weightAmp, Pi.smul_apply, smul_eq_mul, gCut]
      ring
    rw [hEq]
    exact returnLabelCut_weighted c.quantum hω hωω n
  have hExactc (n : ℕ) : Amplitude
      (weightAmp (linearRemovalWeight N) (Complex.I • weightAmp ω (gCut n))) ∧
      normAmp (weightAmp (linearRemovalWeight N) (Complex.I • weightAmp ω (gCut n))) ≤
        2*Real.sqrt c.hbar*B := by
    simp only [gCut, weightAmp_indicator, smul_amp_indicator]
    exact ⟨amplitude_indicator hExact (returnLabelCut_measurable n),
      (amp_indicator_norm_le hExact (returnLabelCut_measurable n)).trans hExactN⟩
  have hLimit : Tendsto (fun n => S.displacement (gCut n) v) atTop (𝓝 (S.displacement g v)) :=
    S.displacement_tendsto hGc hg (returnLabelCut_tendsto hg) v
  have hCenter : Tendsto aCut atTop (𝓝 (d-1)) := by
    have hωlim : Tendsto (fun n => ampLp (weightAmp ω (gCut n))) atTop
        (𝓝 (ampLp (weightAmp ω g))) := by
      simpa only [gCut, weightAmp_indicator] using returnLabelCut_tendsto hω
    have hPair := (returnLabelCut_tendsto hg).inner (𝕜 := ℂ) hωlim
    have h := Complex.continuous_re.continuousAt.tendsto.comp hPair
    change Tendsto aCut atTop (𝓝 ((1 + (pairAmp g (weightAmp ω g)).re)-1))
    rw [add_sub_cancel_left, ← ampLp_inner hg hω]
    exact h.congr (fun n => congrArg Complex.re (ampLp_inner (hGc n) (hωc n)))
  refine ⟨_,_,hLimit,hCenter,fun n => ⟨(S.displacement (gCut n)).norm_map _,?_⟩⟩
  obtain ⟨z, hz, hzN⟩ := hMoment (hGc n) (hCutW n) (hωc n) (hωcW n) (hExactc n).1
    hR hB₀ hv
  refine ⟨z,hz,?_⟩
  have hR₀ := zero_le_one.trans hR
  have hNorm₀ : 0 ≤ normAmp (weightAmp (linearRemovalWeight N)
      (Complex.I • weightAmp ω (gCut n))) := Real.sqrt_nonneg _
  have hBase₀ : 0 ≤ 2*R + D*normAmp (weightAmp (linearRemovalWeight N)
      (Complex.I • weightAmp ω (gCut n)))*R^(1/2 : ℝ) := by positivity
  refine hzN.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBase₀ ?_ N)
    hB₀)
  dsimp only [C]
  rw [mul_assoc D (2*Real.sqrt c.hbar) B]
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hExactc n).2 hD.le)
    (Real.rpow_nonneg (by positivity : 0 ≤ R) (1/2 : ℝ))) _

/-- The incident cap bounds all the required energy graphs before the
displacement. After displacement a centered moment pays the strict
lower projection at half the exact energy scale. -/
theorem softConcentration_lowerEnergy_of_weight (S : Sectors H) (N : ℕ) :
    ∃ C > (0 : ℝ), ∀ {g : Amp}, Amplitude g →
      Amplitude (weightAmp (softConcentrationWeight c (N+2)) g) →
      ∀ {s : ℝ}, 0 ≤ s → ∀ {v : H.E},
        (S.fock c.hbar).energy.P (Iic s) v = v →
        let d := 1 + (pairAmp g (weightAmp (fun k => c.hbar * ‖k‖) g)).re
        8 ≤ d →
        ‖(S.fock c.hbar).energy.P (Iio (d/2)) (S.displacement g v)‖ ≤
          ((4/d)*(2*(1+s) + C*normAmp (weightAmp (softConcentrationWeight c (N+2)) g)*
            (1+s)^(1/2 : ℝ)))^N * ‖v‖ := by
  obtain ⟨C,hC,hApprox⟩ := softConcentration_approx (c := c) S N
  refine ⟨C,hC,?_⟩
  intro g hg hW s hs v hv d hd
  let E := (S.fock c.hbar).energy
  have hCap : ∀ᵐ e ∂E.law v, e ≤ s := by
    change E.P (Iic s) v = v at hv
    conv in E.law v => rw [← hv, projLaw E measurableSet_Iic]
    exact ae_restrict_mem measurableSet_Iic
  have hInit (p : ℝ) (hp : p ∈ Icc (0 : ℝ) (N : ℝ)) :
      E.graphBound p v (‖v‖*(1+s)^p) := by
    rw [mul_comm]
    exact positivePower_of_upper_support E (S.energyScale c.quantum).nonnegative hp.1 hs hCap
  have hFloor : 3*d/4 < d-1 := by linarith
  obtain ⟨u,a,hu,ha,hGraph⟩ := hApprox hg hW (by linarith : 1 ≤ 1+s)
    (norm_nonneg v) hInit
  apply le_of_tendsto (((E.P (Iio (d/2))).continuous.tendsto _).comp hu).norm
  filter_upwards [ha.eventually_const_lt hFloor] with n hn
  obtain ⟨_,z,hz,hzN⟩ := hGraph n
  refine (softConcentration_tail_of_moment E (by linarith : 0 < d) hn.le N hz).trans
    ((mul_le_mul_of_nonneg_left hzN (by positivity)).trans_eq ?_)
  rw [mul_pow]
  ring

end QG.Scalar.Dynamics.Radiation
