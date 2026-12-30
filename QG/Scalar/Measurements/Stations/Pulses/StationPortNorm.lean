import QG.Scalar.Measurements.Stations.Pulses.StationPortForm

/-! A real synthesis bound controls both the extraction and the
reinsertion of the selected symplectic coordinates. -/

noncomputable section
open scoped Classical Matrix ComplexConjugate

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.Boson QG.Canonical.StationFlags

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {ι : Type} [Fintype ι] {g : AxisIndex ι → Amp} {R : ℝ}

def stationSynthesisBound (g : AxisIndex ι → Amp) (R : ℝ) : Prop :=
  ∀ a : AxisIndex ι → ℝ, normAmp (∑ j, a j • g j) ≤ R * Real.sqrt (∑ j, (a j)^2)

theorem stationSynthesisBound.axis (h : stationSynthesisBound g R) (i : AxisIndex ι) :
    normAmp (g i) ≤ R := by
  simpa [ite_smul] using h (fun j => if j = i then 1 else 0)

private theorem stationPort_dual (hg : ∀ j, Amplitude (g j)) {v : Amp} (hv : Amplitude v)
    (a : AxisIndex ι → ℝ) :
    (∑ j, a j * (2 * (pairAmp (g j) v).im)) =
      2 * (pairAmp (∑ j, a j • g j) v).im := by
  rw [← pair_conj, stationPair_sum g hg hv]
  simp only [Complex.conj_im,Complex.im_sum,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero,← Finset.sum_neg_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pair_conj (g j) v,Complex.conj_im]
  ring

theorem stationReturnedCoeff_bound (h : stationSynthesisBound g R)
    (hg : ∀ j, Amplitude (g j)) (hR : 0 ≤ R) {v : Amp} (hv : Amplitude v) :
    Real.sqrt (∑ j, (stationReturnedCoeff g v j)^2) ≤ 2 * R * normAmp v := by
  let a (i : AxisIndex ι) := 2 * (pairAmp (g i) v).im
  let s := ∑ j, (a j)^2
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : (∑ i, (stationReturnedCoeff g v i)^2) = s := by
    simp only [s,Fintype.sum_prod_type,Fintype.sum_bool,stationReturnedCoeff,a,
      Bool.false_eq_true,ite_false,ite_true,neg_mul,neg_sq]
    exact Finset.sum_congr rfl fun _ _ => add_comm _ _
  have h₀ : 0 ≤ normAmp v := Real.sqrt_nonneg _
  have hpair := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans
    (pair_bound (stationAxis_sum g hg a).1 hv))
  have hB : s ≤ 2 * R * normAmp v * Real.sqrt s := by
    calc
      s = 2 * (pairAmp (∑ j, a j • g j) v).im := by
        rw [← stationPort_dual hg hv]
        simp only [s,a,pow_two]
      _ ≤ 2 * ((R * Real.sqrt s) * normAmp v) :=
        mul_le_mul_of_nonneg_left (hpair.trans (mul_le_mul_of_nonneg_right (h a) h₀))
          (by norm_num)
      _ = _ := by ring
  rw [hb]
  rcases hs.eq_or_lt with hz | hpos
  · rw [← hz,Real.sqrt_zero]
    positivity
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hpos)
  rwa [Real.mul_self_sqrt hs]

theorem stationPortProjection_bound (h : stationSynthesisBound g R)
    (hg : ∀ j, Amplitude (g j)) (hR : 0 ≤ R) {v : Amp} (hv : Amplitude v) :
    normAmp (stationPortProjection g v) ≤ 2 * R^2 * normAmp v := by
  refine (h (stationReturnedCoeff g v)).trans ?_
  exact (mul_le_mul_of_nonneg_left (stationReturnedCoeff_bound h hg hR hv) hR).trans_eq
    (by ring)

variable {c : Constants} {x : Realized c} {w : Field x} {ref : Apparatus x}
  {G : ℝ → AxisIndex ι → Amp} {C : Amp → Amp → ℝ}

theorem stationMeanForm_le (Q : Central (w := w) ref G)
    (hG : Shift (fun i => G 0 (i,false)) (fun i => G 0 (i,true)))
    (hC : StationCovariance C) {K V : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hB : ∀ f h, Amplitude f → Amplitude h → |C f h| ≤ K * normAmp f * normAmp h)
    (hs : stationSynthesisBound (G 0) R)
    (hv : ∀ j, normAmp (stationVelocity Q j) ≤ V) :
    |stationMeanForm Q C| ≤ Fintype.card (AxisIndex ι) * (K * R * (1+R^2)/2 * V) := by
  have hg := stationAxis_valid hG
  have h (i : AxisIndex ι) {v : Amp} (hvalid : Amplitude v) {M : ℝ} (hM : normAmp v ≤ M) :
      |C (G 0 i) v| ≤ K * R * M :=
    (hB _ _ (hg i) hvalid).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (hs.axis i) hK) hM (Real.sqrt_nonneg _) (mul_nonneg hK hR))
  refine (stationMeanForm_bound Q hG hC (fun i j => h i (stationVelocity_valid Q j) (hv j))
    (fun i j => h i (stationPortProjection_valid hg _) ((stationPortProjection_bound hs hg hR
      (stationVelocity_valid Q j)).trans (mul_le_mul_of_nonneg_left (hv j) (by positivity))))).trans_eq ?_
  ring

end QG.Scalar.Measurements.Stations
