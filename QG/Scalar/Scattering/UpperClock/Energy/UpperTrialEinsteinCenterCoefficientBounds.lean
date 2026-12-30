import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterCoefficients

/-! Fixed tuple coefficient envelopes from the two explicit center wave
slots and a uniformly bounded order-two localization. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private centerPair centerPair_apply from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets
open private prepend prepend_apply energyPair localizedEnergyPair phaseTaylorCoeff densityTerm biasTerm
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterCoefficients

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

private abbrev E := ↥freeSpace
private abbrev Form (n : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ
private abbrev Pair := E →L[ℝ] E →L[ℝ] ℝ

private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

private theorem pair_bound (p : Pair) (v w : E) :
    ‖p v w‖ ≤ ‖p‖ * ‖v‖ * ‖w‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))

private theorem prepend_norm {n : ℕ} (p : Pair) (T : Form n) :
    ‖prepend p T‖ ≤ ‖p‖ * ‖T‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro u
  rw [prepend_apply, norm_mul, Fin.prod_univ_succ, Fin.prod_univ_succ]
  have he : (∏ i : Fin n, ‖Fin.tail (Fin.tail u) i‖) = ∏ i : Fin n, ‖u i.succ.succ‖ := rfl
  refine (mul_le_mul (pair_bound p _ _) (T.le_opNorm _) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [he]
  ring

private theorem localizedEnergyPair_norm (K : E →L[ℝ] E) :
    ‖localizedEnergyPair K‖ ≤ ‖energyPair‖ * ‖K‖ ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖energyPair (K u) (K v)‖ ≤ _
  calc
    _ ≤ ‖energyPair‖ * ‖K u‖ * ‖K v‖ := pair_bound _ _ _
    _ ≤ ‖energyPair‖ * (‖K‖ * ‖u‖) * (‖K‖ * ‖v‖) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (K.le_opNorm u) (ContinuousLinearMap.opNorm_nonneg energyPair))
        (K.le_opNorm v) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem densityTerm_norm (c : Constants) {M : ℝ} {K : E →L[ℝ] E} (hK : ‖K‖ ≤ M) (n : ℕ) :
    ‖densityTerm c K n‖ ≤ ‖energyPair‖ * M ^ 2 * (‖phaseTaylorCoeff c n‖ * M ^ n) := by
  have hE := (localizedEnergyPair_norm K).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg K) hK 2)
      (ContinuousLinearMap.opNorm_nonneg energyPair))
  have hT := (phaseTaylorCoeff c n).norm_compContinuousLinearMap_le (fun _ => K)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hT
  have hT' := hT.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg K) hK n)
      (ContinuousMultilinearMap.opNorm_nonneg (phaseTaylorCoeff c n)))
  exact (prepend_norm _ _).trans (mul_le_mul hE hT'
    (ContinuousMultilinearMap.opNorm_nonneg _) (by positivity))

private theorem biasTerm_norm {M : ℝ} {K : E →L[ℝ] E} (hK : ‖K‖ ≤ M) (β : ℝ) :
    ‖biasTerm K β‖ ≤ |β| * (‖energyPair‖ * M ^ 2) ^ 2 := by
  have hE := (localizedEnergyPair_norm K).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg K) hK 2)
      (ContinuousLinearMap.opNorm_nonneg energyPair))
  have hOne : ‖ContinuousMultilinearMap.uncurry0 ℝ E (1 : ℝ)‖ ≤ 1 := by
    apply ContinuousMultilinearMap.opNorm_le_bound (by norm_num)
    intro u
    simp only [ContinuousMultilinearMap.uncurry0_apply, norm_one, Finset.univ_eq_empty, Finset.prod_empty, mul_one, le_refl]
  have hInner := (prepend_norm _ _).trans (mul_le_mul hE hOne (ContinuousMultilinearMap.opNorm_nonneg _) (by positivity))
  rw [mul_one] at hInner
  unfold biasTerm
  refine (ContinuousMultilinearMap.opNorm_smul_le β _).trans ?_
  rw [Real.norm_eq_abs, pow_two]
  exact mul_le_mul_of_nonneg_left
    ((prepend_norm _ _).trans (mul_le_mul hE hInner (ContinuousMultilinearMap.opNorm_nonneg _) (by positivity))) (abs_nonneg _)

variable {η θ θ' : Space3 → ℝ} {A R : ℝ}
variable (L : TrialEinsteinCenterOperators η θ θ' A R)

private theorem coefficient_integrability {n : ℕ} (T : Space3 → Form n) {C D : ℝ}
    (hT : ∀ b, ‖T b‖ ≤ C)
    (hWaveI : ∀ v w : E, Integrable (fun b => ‖L.wave b v‖ * ‖L.wave b w‖))
    (hWaveB : ∀ v w : E, (∫ b, ‖L.wave b v‖ * ‖L.wave b w‖) ≤ D * ‖v‖ * ‖w‖)
    (u : Fin (n + 2) → E)
    (hMeas : AEStronglyMeasurable (fun b => prepend ((2 : ℝ)⁻¹ • centerPair (L.wave b)) (T b) u) volume) :
    Integrable (fun b => prepend ((2 : ℝ)⁻¹ • centerPair (L.wave b)) (T b) u) ∧
      |∫ b, prepend ((2 : ℝ)⁻¹ • centerPair (L.wave b)) (T b) u| ≤
        (C * D) * ∏ i, ‖u i‖ := by
  have hC : 0 ≤ C := (ContinuousMultilinearMap.opNorm_nonneg (T 0)).trans (hT 0)
  let q (b : Space3) := ‖L.wave b (u 0)‖ * ‖L.wave b (u (Fin.succ 0))‖
  let P := ∏ i : Fin n, ‖u i.succ.succ‖
  let f (b : Space3) := prepend ((2 : ℝ)⁻¹ • centerPair (L.wave b)) (T b) u
  have hP : 0 ≤ P := Finset.prod_nonneg (fun i _ => norm_nonneg _)
  have hDom (b : Space3) : ‖f b‖ ≤ (C * P) * q b := by
    have hw : ‖((2 : ℝ)⁻¹ • centerPair (L.wave b)) (u 0) (u (Fin.succ 0))‖ ≤ q b := by
      simp only [smul_apply, smul_eq_mul, centerPair_apply]
      rw [show (2 : ℝ)⁻¹ * (2 * ⟪L.wave b (u 0), L.wave b (u (Fin.succ 0))⟫_ℝ) =
        ⟪L.wave b (u 0), L.wave b (u (Fin.succ 0))⟫_ℝ by ring, Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _
    have hTail := (T b).le_opNorm (Fin.tail (Fin.tail u))
    have hh : ‖T b (Fin.tail (Fin.tail u))‖ ≤ C * P :=
      hTail.trans (mul_le_mul_of_nonneg_right (hT b) hP)
    dsimp only [f]
    rw [prepend_apply, norm_mul]
    exact (mul_le_mul hw hh (norm_nonneg _) (by dsimp [q]; positivity)).trans_eq (mul_comm _ _)
  have hB := (hWaveI (u 0) (u (Fin.succ 0))).const_mul (C * P)
  have hI := hB.mono' hMeas (Eventually.of_forall hDom)
  refine ⟨hI, ?_⟩
  change |∫ b, f b| ≤ _
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ b, ‖f b‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ b, (C * P) * q b := integral_mono hI.norm hB hDom
    _ = (C * P) * (∫ b, q b) := integral_const_mul _ _
    _ ≤ (C * P) * (D * ‖u 0‖ * ‖u (Fin.succ 0)‖) :=
      mul_le_mul_of_nonneg_left (hWaveB _ _) (mul_nonneg hC hP)
    _ = _ := by rw [Fin.prod_univ_succ, Fin.prod_univ_succ]; dsimp [P]; ring

private theorem centerHalfPair_continuous
    (hU : ∀ z : E, Continuous (fun b => L.wave b z)) (v w : E) :
    Continuous (fun b => ((2 : ℝ)⁻¹ • centerPair (L.wave b)) v w) := by
  simp only [smul_apply, smul_eq_mul, centerPair_apply]
  exact continuous_const.mul (continuous_const.mul ((hU v).inner (hU w)))

private theorem localizedEnergyPair_continuous
    (hK : ∀ z : E, Continuous (fun b => L.localize b z)) (v w : E) :
    Continuous (fun b => localizedEnergyPair (L.localize b) v w) := by
  have h := (energyPair.continuous.comp (hK v)).clm_apply (hK w)
  exact h

theorem trialEinsteinCenterTerm_continuous (c : Constants)
    (hU : ∀ z : E, Continuous (fun b => L.wave b z))
    (hK : ∀ z : E, Continuous (fun b => L.localize b z))
    (n : ℕ) (u : Fin (n + 4) → E) :
    Continuous (fun b => trialEinsteinCenterTerm L c n b u) := by
  simp only [trialEinsteinCenterTerm, densityTerm, prepend_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  exact (centerHalfPair_continuous L hU _ _).mul ((localizedEnergyPair_continuous L hK _ _).mul
    ((map_continuous (phaseTaylorCoeff c n)).comp (continuous_pi fun _ => hK _)))

theorem trialEinsteinCenterBias_continuous
    (hU : ∀ z : E, Continuous (fun b => L.wave b z))
    (hK : ∀ z : E, Continuous (fun b => L.localize b z))
    (β : ℝ) (u : Fin 6 → E) :
    Continuous (fun b => trialEinsteinCenterBias L β b u) := by
  simp only [trialEinsteinCenterBias, biasTerm, prepend_apply, smul_apply, smul_eq_mul,
    ContinuousMultilinearMap.uncurry0_apply, mul_one]
  exact (centerHalfPair_continuous L hU _ _).mul
    (continuous_const.mul ((localizedEnergyPair_continuous L hK _ _).mul
      (localizedEnergyPair_continuous L hK _ _)))

/-- For the original center mass, fixed-coefficient measurability and
the L² wave contraction with a uniform strong bound for localization
suffice to obtain both Fréchet derivatives. -/
theorem trialEinsteinCenterMass_fderiv_of_centerContractions (c : Constants) (N : ℕ) (β : ℝ)
    {M D : ℝ} (hK : ∀ b, ‖L.localize b‖ ≤ M)
    (hWaveI : ∀ v w : E, Integrable (fun b => ‖L.wave b v‖ * ‖L.wave b w‖))
    (hWaveB : ∀ v w : E, (∫ b, ‖L.wave b v‖ * ‖L.wave b w‖) ≤ D * ‖v‖ * ‖w‖)
    (hMeas : ∀ n < N + 3, ∀ u, AEStronglyMeasurable (fun b => trialEinsteinCenterTerm L c n b u) volume)
    (hMeasβ : ∀ u, AEStronglyMeasurable (fun b => trialEinsteinCenterBias L β b u) volume)
    (x v w : E) :
    (fderiv ℝ (trialEinsteinCenterMass L c N β) x v =
      ∫ b, trialEinsteinCenterDeriv L c N β x b v) ∧
    (fderiv ℝ (fderiv ℝ (trialEinsteinCenterMass L c N β)) x v w =
      ∫ b, trialEinsteinCenterHessian L c N β x b v w) := by
  let caps (n : ℕ) := ‖energyPair‖ * M ^ 2 * (‖phaseTaylorCoeff c n‖ * M ^ n)
  let capβ := |β| * (‖energyPair‖ * M ^ 2) ^ 2
  have hMain (n : ℕ) (hn : n < N + 3) (u : Fin (n + 4) → E) :=
    coefficient_integrability L (fun b => densityTerm c (L.localize b) n)
      (C := caps n) (fun b => densityTerm_norm c (hK b) n) hWaveI hWaveB u (hMeas n hn u)
  have hLast (u : Fin 6 → E) :=
    coefficient_integrability L (fun b => biasTerm (L.localize b) β)
      (C := capβ) (fun b => biasTerm_norm (hK b) β) hWaveI hWaveB u (hMeasβ u)
  exact trialEinsteinCenterMass_coefficients_fderiv L c N β
    (fun n hn u => (hMain n hn u).1) (fun u => (hLast u).1)
    (fun n => caps n * D) (capβ * D)
    (fun n hn u => (hMain n hn u).2) (fun u => (hLast u).2) x v w

end QG.Scalar.Scattering
