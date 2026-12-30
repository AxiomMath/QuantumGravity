import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearCutJets

/-! Support and a hard-shell Lipschitz bound for the literal shear cutoff. -/

noncomputable section

open Set
open scoped BigOperators Classical ContDiff

namespace QG.Scalar.Scattering

open ScalarModel Boson
open QG.Scalar.Evaporation.TerminalActualShearCutJets QG.Scalar.Evaporation.TerminalOuterSymbolBudget
open QG.Scalar.Evaporation.TerminalContractedPhase (dyadicWeightTerm_frequency)
open private scale radius weightTerm weight_eq radialTerm rho_mem from QG.Boson.Dyadic
open private apertureScale scale_ge_one scale_pos norm_leg_le_radius norm_shell_le_radius
  weightTerm_contDiff from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearCutJets
open private directionalJet_eq_fderiv from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOuterSymbolBudget

private theorem lateDyadicLegs_scale_lt {cut : ShearCut} {j : ℕ} {k : Shell 3} {δ : ℝ}
    (hδ : 0 < δ) (hk : δ ≤ ‖k‖) (hne : weightTerm cut k j ≠ 0) : scale cut j < 2 / δ := by
  have hr : cut.rho (scale cut j * radius k) ≠ 0 := by
    intro hz
    exact hne (by simp only [weightTerm, radialTerm, hz, zero_mul])
  apply (lt_div_iff₀ hδ).mpr
  exact (mul_le_mul_of_nonneg_left (hk.trans (norm_shell_le_radius k)) (scale_pos cut j).le).trans_lt
    (rho_mem cut hr).2

private theorem lateDyadicLegs_log_bound {s : ℝ} (hs : 1 ≤ s) :
    Real.sqrt (Real.log (2 + s)) ≤ 2 * s := by
  have hs₀ : 0 ≤ s := zero_le_one.trans hs
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 2 + s by positivity)
  nlinarith only [hlog, hs, mul_nonneg hs₀ (sub_nonneg.mpr hs)]

private theorem lateDyadicLegs_aperture_le {cut : ShearCut} {j : ℕ} {δ : ℝ}
    (hj : scale cut j ≤ 2 / δ) : apertureScale cut j ≤ 8 / δ ^ 2 := by
  calc
    _ ≤ 2 * scale cut j ^ 2 := by
      unfold apertureScale
      calc
        _ ≤ scale cut j * (2 * scale cut j) :=
          mul_le_mul_of_nonneg_left (lateDyadicLegs_log_bound (scale_ge_one cut j)) (scale_pos cut j).le
        _ = _ := by ring
    _ ≤ 2 * (2 / δ) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (scale_pos cut j).le hj 2) (by norm_num)
    _ = _ := by ring

/-- On the support of a hard input triple, every leg is quantitatively nonzero. -/
theorem late_dyadic_legs (cut : ShearCut) (hfirst : 300 ≤ cut.first) {δ : ℝ}
    (hδ : δ ∈ Ioc (0 : ℝ) 1) {k : Shell 3} (hk : δ ≤ ‖k‖) (hne : cut.weight k ≠ 0) :
    ∀ i, ‖k i‖ ∈ Icc (δ ^ 2 / 16) 1 := by
  have hj : ∃ j, weightTerm cut k j ≠ 0 := by
    by_contra! h
    exact hne (by simp only [weight_eq, h, tsum_zero])
  obtain ⟨j, hj⟩ := hj
  have hA := lateDyadicLegs_aperture_le (lateDyadicLegs_scale_lt hδ.1 hk hj).le
  have hr : 2 ≤ (2 : ℝ) ^ cut.first := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show 1 ≤ cut.first by omega)
  have hUpper : radius k ≤ 1 := by
    have h := (mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg _)).trans_lt
      (weight_small cut k hne).1
    change 2 * radius k < 2 at h
    linarith
  intro i
  have hLower : 1 ≤ (8 / δ ^ 2) * ‖k i‖ :=
    (dyadicWeightTerm_frequency hj i).1.le.trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hδ.1 _), one_mul] at hLower
  exact ⟨by linarith [norm_nonneg (k i)], (norm_leg_le_radius k i).trans hUpper⟩

private theorem lateDyadicLegs_term_lipschitz (cut : ShearCut) : ∃ C ≥ (0 : ℝ),
    ∀ j (k l : Shell 3), |weightTerm cut k j - weightTerm cut l j| ≤
      C * (apertureScale cut j * ‖k - l‖) := by
  obtain ⟨A, hA, hjet⟩ := weightTerm_jet_le cut
  refine ⟨A 1, hA 1, ?_⟩
  intro j k l
  let F (z : Shell 3) : ℂ := weightTerm cut z j
  have hf : ContDiff ℝ ∞ F := weightTerm_contDiff cut j
  have hApert : 0 ≤ apertureScale cut j := mul_nonneg (scale_pos cut j).le (Real.sqrt_nonneg _)
  have hDeriv (z : Shell 3) : ‖fderiv ℝ F z‖ ≤ A 1 * apertureScale cut j := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (hA 1) hApert) fun u => ?_
    rw [← iteratedFDeriv_one_apply (𝕜 := ℝ) (f := F) (x := z) (fun _ => u), ← directionalJet_eq_fderiv u z 1 hf.contDiffAt]
    simpa only [pow_one, mul_assoc] using hjet 1 j z u
  have h := (convex_univ : Convex ℝ (univ : Set (Shell 3))).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable (by simp) z) (fun z _ => hDeriv z) (mem_univ l) (mem_univ k)
  simpa only [F, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, mul_assoc] using h

/-- The literal dyadic weight has a polynomial Lipschitz bound between hard triples. -/
theorem late_dyadic_weight (cut : ShearCut) : ∃ C ≥ (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1,
    ∀ k l : Shell 3, δ ≤ ‖k‖ → δ ≤ ‖l‖ →
      |cut.weight k - cut.weight l| ≤ (C / δ ^ 3) * ‖k - l‖ := by
  obtain ⟨A, hA, hLip⟩ := lateDyadicLegs_term_lipschitz cut
  refine ⟨24 * A, by positivity, ?_⟩
  intro δ hδ k l hk hl
  let N := ⌈2 / δ⌉₊
  let J := (Finset.range N).filter fun j => scale cut j ≤ 2 / δ
  have hJ (j : ℕ) {z : Shell 3} (hz : δ ≤ ‖z‖) (hne : weightTerm cut z j ≠ 0) : j ∈ J := by
    have hJlt := lateDyadicLegs_scale_lt hδ.1 hz hne
    have hj : (j : ℝ) < (2 : ℝ) ^ j := by
      exact_mod_cast (Nat.lt_two_pow_self : j < 2 ^ j)
    have hjS : (2 : ℝ) ^ j ≤ scale cut j := by
      unfold scale
      exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_right j cut.first)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr ((hj.trans_le hjS).trans hJlt)), hJlt.le⟩
  have hSum (z : Shell 3) (hz : δ ≤ ‖z‖) : cut.weight z = ∑ j ∈ J, weightTerm cut z j := by
    rw [weight_eq, tsum_eq_sum (s := J)]
    intro j hj
    exact not_ne_iff.mp fun hne => hj (hJ j hz hne)
  have hCard : (J.card : ℝ) ≤ 3 / δ := by
    have hJcard : J.card ≤ N := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range N)
    have hCast : (J.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hJcard
    have hOne : 1 ≤ 1 / δ := (le_div_iff₀ hδ.1).mpr (by simpa only [one_mul] using hδ.2)
    have hN := Nat.ceil_lt_add_one (show 0 ≤ 2 / δ by positivity [hδ.1])
    have hThree : 2 / δ + 1 / δ = 3 / δ := by ring
    exact hCast.trans (by dsimp only [N]; linarith only [hN, hOne, hThree])
  rw [hSum k hk, hSum l hl, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ J, |weightTerm cut k j - weightTerm cut l j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ J, A * (8 / δ ^ 2 * ‖k - l‖) := by
      refine Finset.sum_le_sum fun j hj => (hLip j k l).trans ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (lateDyadicLegs_aperture_le (Finset.mem_filter.mp hj).2) (norm_nonneg _)) hA
    _ = (J.card : ℝ) * (A * (8 / δ ^ 2 * ‖k - l‖)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 / δ) * (A * (8 / δ ^ 2 * ‖k - l‖)) :=
      mul_le_mul_of_nonneg_right hCard (by positivity [hδ.1])
    _ = _ := by ring

end QG.Scalar.Scattering
