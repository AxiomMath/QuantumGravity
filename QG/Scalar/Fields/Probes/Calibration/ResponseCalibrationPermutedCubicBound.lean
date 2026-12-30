import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveBound

/-! The leading cubic estimate for any choice of the two anchored slots. -/

noncomputable section
open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering
open private shearShell from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearKernel
open private trialEinsteinCubicBound trialEinsteinCubicBound_pos trialEinsteinCubicCoefficient_bound
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear
open private calibration_plane_cut_contraction from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPlaneCubic
open private responseCalibrationAnnularCubic_measurable smallLegMajorant smallLegMajorant_mem
  smallLegMajorant_sqrt spinTriple_smallThird from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveBound

private theorem plane_cubic_small_leg_permuted
    (c : Constants) {L H : ℝ} (hL : 0 < L) (hH : 0 ≤ H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (j : ℕ) (ρ μ : ℝ → ℝ)
      (_ : ∀ y, |ρ y| ≤ 1) (_ : ∀ y, |μ y| ≤ 1) (σ : Equiv.Perm (Fin 3))
      {u : ℝ}, 0 < u → u ≤ H → ∀ (k : Shell 3) (a : Spins 3),
      ‖k (σ 0)‖ ∈ Icc L H → ‖k (σ 1)‖ ∈ Icc L H → ‖k (σ 2)‖ ∈ Icc u (2*u) →
      ‖responseCalibrationPlaneCubic c j ρ μ k a‖ ≤ B / u := by
  let C := trialEinsteinCubicBound c
  have hC : 0 ≤ C := (trialEinsteinCubicBound_pos c).le
  refine ⟨C * (4*H) / L^2, by positivity, ?_⟩
  intro j ρ μ hρ hμ σ u hu huH k a h₀ h₁ h₂
  by_cases hk : k ∈ shearShell
  · unfold responseCalibrationPlaneCubic
    rw [norm_mul, trialEinsteinPlaneCubic, indicator_of_mem hk]
    refine (mul_le_mul_of_nonneg_right (calibration_plane_cut_contraction j hρ hμ k)
      (norm_nonneg _)).trans ?_
    rw [one_mul]
    refine (trialEinsteinCubicCoefficient_bound c k hk.2 a).trans ?_
    have hsum : ∑ i, ‖k i‖ ≤ 4*H := by
      rw [← Equiv.sum_comp σ (fun i => ‖k i‖), Fin.sum_univ_three]
      linarith [h₀.2, h₁.2, h₂.2]
    have hprod : L^2 * u ≤ ∏ i, ‖k i‖ := by
      rw [← Equiv.prod_comp σ (fun i => ‖k i‖), Fin.prod_univ_three, pow_two]
      exact mul_le_mul (mul_le_mul h₀.1 h₁.1 hL.le (norm_nonneg _)) h₂.1 hu.le (by positivity)
    calc
      _ ≤ C * (4*H) / (L^2 * u) :=
        (div_le_div_of_nonneg_left (mul_nonneg hC (Finset.sum_nonneg fun _ _ => norm_nonneg _))
          (by positivity) hprod).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hC) (by positivity))
      _ = _ := by rw [div_div]
  · simp only [responseCalibrationPlaneCubic, trialEinsteinPlaneCubic, indicator_of_notMem hk,
      mul_zero, norm_zero]
    positivity

private theorem spinTriple_small_permuted (a : Spins 3) {K : Shell 3 → ℂ} {M : Space3 → ℝ}
    (σ : Equiv.Perm (Fin 3)) (F : Fin 3 → Amp) (hF : ∀ i, Amplitude (F i))
    (hK : Measurable K) (hM : MemLp M 2 volume) (hKM : ∀ k, ‖K k‖ ≤ M (k (σ 2))) :
    Integrable (spinTriple (a 0) (a 1) (a 2) K (F 0) (F 1) (F 2)) volume ∧
      ‖∫ p, spinTriple (a 0) (a 1) (a 2) K (F 0) (F 1) (F 2) p‖ ≤
        Real.sqrt (∫ k, M k ^ 2) * ∏ i, normAmp (F i) := by
  let T (p : Space3 × Space3) := (planeTriple p (σ 0), planeTriple p (σ 1))
  let K' (k : Shell 3) := K (k ∘ σ.symm)
  have hT : MeasurePreserving T volume volume := plane_permute σ
  have hK' : Measurable K' := hK.comp (Measurable.of_eval fun i => measurable_pi_apply (σ.symm i))
  have hKM' (k : Shell 3) : ‖K' k‖ ≤ M (k 2) := by
    simpa [K'] using hKM (k ∘ σ.symm)
  let G := spinTriple (a (σ 0)) (a (σ 1)) (a (σ 2)) K' (F (σ 0)) (F (σ 1)) (F (σ 2))
  have hNew (p : Space3 × Space3) : planeTriple (T p) = planeTriple p ∘ σ := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · have hSum := Equiv.sum_comp σ (planeTriple p)
      rw [Fin.sum_univ_three, Fin.sum_univ_three] at hSum
      change planeTriple p (σ 0) + planeTriple p (σ 1) + planeTriple p (σ 2) =
        p.1 + p.2 + (-p.1-p.2) at hSum
      change -planeTriple p (σ 0) - planeTriple p (σ 1) = planeTriple p (σ 2)
      have hz : planeTriple p (σ 0) + planeTriple p (σ 1) + planeTriple p (σ 2) = 0 :=
        hSum.trans (by abel)
      rw [eq_neg_of_add_eq_zero_right hz]
      abel
  have hEq : spinTriple (a 0) (a 1) (a 2) K (F 0) (F 1) (F 2) = G ∘ T := by
    funext p
    let B (i : Fin 3) := F i (planeTriple p i) (a i)
    have hProd := Equiv.prod_comp σ B
    rw [Fin.prod_univ_three, Fin.prod_univ_three] at hProd
    have hLast : -(T p).1 - (T p).2 = planeTriple p (σ 2) := congrFun (hNew p) 2
    have hPull : planeTriple (T p) ∘ σ.symm = planeTriple p := by simp [hNew p, Function.comp_assoc]
    change K (planeTriple p) * B 0 * B 1 * B 2 = G (T p)
    simp only [G, spinTriple, K', hPull, hLast]
    change K (planeTriple p) * B 0 * B 1 * B 2 =
      K (planeTriple p) * B (σ 0) * B (σ 1) * B (σ 2)
    simpa only [mul_assoc] using congrArg (K (planeTriple p) * ·) hProd.symm
  have hTri := spinTriple_smallThird (a (σ 0)) (a (σ 1)) (a (σ 2)) hK' hM hKM'
    (hF (σ 0)) (hF (σ 1)) (hF (σ 2))
  rw [hEq]
  refine ⟨hT.integrable_comp_of_integrable hTri.1, ?_⟩
  change ‖∫ p, G (T p)‖ ≤ _
  rw [plane_integral_comp hT hTri.1.aestronglyMeasurable]
  rw [← Equiv.prod_comp σ (fun i => normAmp (F i)), Fin.prod_univ_three]
  exact hTri.2.trans_eq (by ring)

/-- The same bound for the original ordered cubic, with an arbitrary
location of the low slot. Magnitudes and signs remain in their original
locations in the kernel. -/
theorem responseCalibration_cubicValue_bound_permuted
    (c : Constants) {L H : ℝ} (hL : 0 < L) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (ρ μ : ℝ → ℝ), Measurable ρ → Measurable μ →
      (∀ x, |ρ x| ≤ 1) → (∀ x, |μ x| ≤ 1) →
      ∀ (s : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)),
      L ≤ s (σ 0) → 2 * s (σ 0) ≤ H → L ≤ s (σ 1) → 2 * s (σ 1) ≤ H →
      0 < s (σ 2) → s (σ 2) ≤ H → ∀ (f g h : Amp), Amplitude f → Amplitude g → Amplitude h →
        (∀ a : Spins 3, Integrable (spinTriple (a 0) (a 1) (a 2)
          (fun k => responseCalibrationAnnularCubic c j ρ μ s k a) f g h) volume) ∧
        ‖responseCalibrationCubicValue c j ρ μ s f g h‖ ≤
          C * Real.sqrt (s (σ 2)) * normAmp f * normAmp g * normAmp h := by
  obtain ⟨B, hB, hPoint⟩ := plane_cubic_small_leg_permuted c hL hH
  let D := Real.sqrt (32 * Real.pi / 3) * B
  refine ⟨(Fintype.card (Spins 3) : ℝ) * D, by dsimp [D]; positivity, ?_⟩
  intro j ρ μ hρm hμm hρ hμ s σ h₀ h₀H h₁ h₁H h₂ h₂H f g h hf hg hh
  let F : Fin 3 → Amp := ![f,g,h]
  have hF (i : Fin 3) : Amplitude (F i) := by fin_cases i <;> assumption
  have hmaj (a : Spins 3) (k : Shell 3) :
      ‖responseCalibrationAnnularCubic c j ρ μ s k a‖ ≤
        smallLegMajorant B (s (σ 2)) (k (σ 2)) := by
    by_cases hk : k ∈ responseCalibrationAnnulusAssignment s
    · have hs : k (σ 2) ∈ Metric.closedBall (0 : Space3) (2 * s (σ 2)) :=
        mem_closedBall_zero_iff.mpr (hk (σ 2)).2.le
      rw [responseCalibrationAnnularCubic, indicator_of_mem hk, smallLegMajorant, indicator_of_mem hs]
      exact hPoint j ρ μ hρ hμ σ h₂ h₂H k a
        ⟨h₀.trans (hk (σ 0)).1, (hk (σ 0)).2.le.trans h₀H⟩
        ⟨h₁.trans (hk (σ 1)).1, (hk (σ 1)).2.le.trans h₁H⟩
        ⟨(hk (σ 2)).1, (hk (σ 2)).2.le⟩
    · rw [responseCalibrationAnnularCubic, indicator_of_notMem hk, norm_zero]
      exact indicator_nonneg (fun _ _ => div_nonneg hB h₂.le) _
  have hspin (a : Spins 3) := spinTriple_small_permuted a σ F hF
    (responseCalibrationAnnularCubic_measurable c j hρm hμm s a)
    (smallLegMajorant_mem B (s (σ 2))) (hmaj a)
  refine ⟨fun a => (hspin a).1, ?_⟩
  unfold responseCalibrationCubicValue
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Spins 3, D * Real.sqrt (s (σ 2)) * normAmp f * normAmp g * normAmp h :=
      Finset.sum_le_sum fun a _ =>
        (hspin a).2.trans_eq (by rw [smallLegMajorant_sqrt hB h₂, Fin.prod_univ_three]; dsimp [F,D]; ring)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end QG.Scalar.Fields
