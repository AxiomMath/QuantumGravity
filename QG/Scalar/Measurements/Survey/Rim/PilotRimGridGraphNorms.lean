import QG.Scalar.Measurements.Survey.Rim.PilotRimUniformMoments

/-! Passage from the scaled moments to the ordinary amplitude and energy graph norms. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel

namespace QG.Scalar.Measurements.Stations

open private integral_sq sq_integrable from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredSplit
open QG.Boson (screen_smul)

set_option autoImplicit false

private theorem rim_weighted_sq (a : Amp) (w : Space3 → ℝ) (q : Space3) :
    ScalarModel.sq (weightedAmp a w) q = (w q)^2 * ScalarModel.sq a q := by
  simp only [ScalarModel.sq,weightedAmp,Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Finset.mul_sum]

private theorem rim_weightedNorm {a : Amp} (ha : Amplitude a) (w : Space3 → ℝ)
    (hw : Measurable w) {F : Space3 → ℝ} (hF : Integrable F) {C : ℝ}
    (h : ∀ k, (w k)^2 * ScalarModel.sq a k ≤ C*F k) :
    Amplitude (weightedAmp a w) ∧ normAmp (weightedAmp a w)^2 ≤ C*(∫ k, F k) := by
  let b := weightedAmp a w
  have hbEq : ScalarModel.sq b = fun k => (w k)^2 * ScalarModel.sq a k := funext (rim_weighted_sq a w)
  have hDensity : Integrable (ScalarModel.sq b) := (hF.const_mul C).mono'
    (by
      rw [hbEq]
      have hwSq : Measurable (fun k => (w k)^2) := hw.pow_const (2 : ℕ)
      exact hwSq.aestronglyMeasurable.mul (sq_integrable ha).aestronglyMeasurable)
    (.of_forall fun k => by
      rw [hbEq]
      have hk : 0 ≤ (w k)^2 * ScalarModel.sq a k :=
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact (Real.norm_of_nonneg hk).le.trans (h k))
  have hb : Amplitude b := by
    refine ⟨fun i => ?_,ha.2.mono fun k hk => screen_smul (w k : ℂ) hk⟩
    have hm : AEStronglyMeasurable (fun k => b k i) :=
      (Complex.continuous_ofReal.measurable.comp hw).aestronglyMeasurable.mul (ha.1 i).aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq_norm hm).mpr
    refine hDensity.mono' (hm.norm.pow _) (.of_forall fun k => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact Finset.single_le_sum (f := fun j => ‖b k j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  refine ⟨hb,?_⟩
  rw [← integral_sq hb,← integral_const_mul]
  exact integral_mono hDensity (hF.const_mul C) (fun k => (rim_weighted_sq a w k).symm ▸ h k)

/-- Scaled Lebesgue moments yield canonical graph norms for the same
ordinary amplitude and its energy representative. At order zero these
give the ordinary amplitude and energy norms. -/
theorem pilotRim_graphNorms_of_moment (c : Constants) (m : ℕ) {a : Amp} (ha : Amplitude a)
    {K M : ℝ} (hK : 1 ≤ K)
    (hMoment : let F := fun k : Space3 => (1+‖k‖/K)^(2*(m+1)) * ScalarModel.sq a k
      Integrable F ∧ (∫ k, F k) ≤ M) :
    X m a ∧ xNorm m a ^ 2 ≤ K^(2*m)*M ∧
    X m (toEnergy c a) ∧ xNorm m (toEnergy c a)^2 ≤ K^(2*m)*(c.hbar*K)*M := by
  let u (k : Space3) := 1+‖k‖/K
  let F (k : Space3) := (u k)^(2*(m+1)) * ScalarModel.sq a k
  let w (k : Space3) := bracket k ^ m
  let v (k : Space3) := w k * Real.sqrt (c.hbar*‖k‖)
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hu (k : Space3) : 1 ≤ u k := by dsimp [u]; linarith only [div_nonneg (norm_nonneg k) hK₀.le]
  have hw (k : Space3) : (w k)^2 ≤ K^(2*m)*(u k)^(2*m) := by
    have hb : bracket k ≤ 1+‖k‖ := by
      unfold bracket
      apply (Real.sqrt_le_iff).mpr
      exact ⟨by positivity, by nlinarith only [norm_nonneg k]⟩
    have hB : bracket k ≤ K*u k := hb.trans (by dsimp only [u]; field_simp; linarith only [hK])
    dsimp only [w]
    rw [← pow_mul, Nat.mul_comm m 2,← mul_pow]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hB _
  have hStep (k : Space3) : (u k)^(2*m) * (u k)^2 = (u k)^(2*(m+1)) := by
    rw [Nat.mul_add, Nat.mul_one, pow_add]
  have hQ (k : Space3) : (w k)^2 * ScalarModel.sq a k ≤ K^(2*m)*F k := by
    have h₀ := Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg ‖a k i‖)
    dsimp only [F]
    rw [← hStep]
    calc
      _ ≤ (K^(2*m)*(u k)^(2*m))*ScalarModel.sq a k := mul_le_mul_of_nonneg_right (hw k) h₀
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (hu k))) (by positivity)) h₀
  have hP (k : Space3) : (v k)^2 * ScalarModel.sq a k ≤ (K^(2*m)*(c.hbar*K))*F k := by
    have h₀ := Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg ‖a k i‖)
    have hFreq : ‖k‖ ≤ K*(u k)^2 := by
      rw [mul_comm K]
      apply (div_le_iff₀ hK₀).mp
      have hh := sq_nonneg (u k - 1)
      nlinarith only [hh,hu k,show u k = 1 + ‖k‖/K from rfl]
    rw [show (v k)^2 = (w k)^2*(c.hbar*‖k‖) by dsimp only [v]; rw [mul_pow,Real.sq_sqrt (mul_nonneg c.quantum.le (norm_nonneg _))]]
    calc
      _ ≤ ((K^(2*m)*(u k)^(2*m))*(c.hbar*(K*(u k)^2)))*ScalarModel.sq a k :=
        mul_le_mul_of_nonneg_right (mul_le_mul (hw k)
          (mul_le_mul_of_nonneg_left hFreq c.quantum.le)
          (mul_nonneg c.quantum.le (norm_nonneg _)) (by positivity)) h₀
      _ = _ := by dsimp only [F]; rw [← hStep]; ring
  obtain ⟨hQa,hQn⟩ := rim_weightedNorm ha w (by dsimp [w,bracket]; fun_prop)
    hMoment.1 hQ
  have hEnergyC : 0 ≤ K^(2*m)*(c.hbar*K) := mul_nonneg (by positivity) (mul_nonneg c.quantum.le hK₀.le)
  obtain ⟨hPa,hPn⟩ := rim_weightedNorm ha v (by dsimp [v,w,bracket]; fun_prop) hMoment.1 hP
  have hEq : xWeight m (toEnergy c a) = weightedAmp a v := by
    funext k
    simp only [xWeight,toEnergy,weightedAmp,v,w,smul_smul]
  refine ⟨hQa,hQn.trans (mul_le_mul_of_nonneg_left hMoment.2 (by positivity)),?_⟩
  unfold X xNorm
  rw [hEq]
  exact ⟨hPa,hPn.trans (mul_le_mul_of_nonneg_left hMoment.2 hEnergyC)⟩

end QG.Scalar.Measurements.Stations
