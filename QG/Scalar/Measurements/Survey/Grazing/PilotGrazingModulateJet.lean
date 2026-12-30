import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingModulate

/-! Uniform spatial jets of modulated Schwartz apertures. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Set QG.ScalarModel QG.Scalar.Laboratory.NativePilotAdmission
open scoped ContDiff InnerProductSpace SchwartzMap

set_option autoImplicit false

open private carrierPhase_smooth from QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensor

private theorem grazingCarrierPhase_jet (y ξ : Space3) (i : ℕ) (x : Space3) :
    ‖iteratedFDeriv ℝ i (fun z => grazingCarrierPhase ξ (z-y)) x‖ ≤ ‖ξ‖^i := by
  let e (t : ℝ) := Complex.exp ((t : ℂ) * Complex.I)
  have he : ContDiff ℝ ∞ e := (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have hDeriv (t : ℝ) : HasDerivAt e (Complex.I * e t) t := by
    simpa [e, id, mul_comm] using ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp
  have hIter (j : ℕ) (t : ℝ) : iteratedDeriv j e t = Complex.I^j * e t := by
    induction j generalizing t with
    | zero => simp
    | succ j ih =>
      rw [iteratedDeriv_succ, funext ih, ((hDeriv t).const_mul _).deriv, pow_succ]
      ring
  let A := innerSL ℝ ξ
  have hEq : (fun z => grazingCarrierPhase ξ (z-y)) = fun z => (e ∘ A) (z-y) := by
    funext z
    simp only [grazingCarrierPhase, Function.comp_apply, A, e, innerSL_apply_apply, mul_comm Complex.I]
  rw [hEq, iteratedFDeriv_comp_sub, A.iteratedFDeriv_comp_right he _ (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hIter, norm_mul, norm_pow, Complex.norm_I,
    one_pow, one_mul, e, Complex.norm_exp_ofReal_mul_I, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, A, innerSL_apply_norm]

theorem pilotGrazingModulateJet {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) (k m : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ y p : Space3, ‖p‖ ≤ 2 →
      ∀ f ∈ U, ∀ n ≤ m, ∀ x : Space3,
        (1+‖l • (x-y)‖)^k * ‖iteratedFDeriv ℝ n (pilotGrazingModulate l y p f) x‖ ≤ C*l^(2*m) := by
  let P : Seminorm ℝ 𝓢(Space3, ℂ) :=
    (Finset.Iic (k,m)).sup (fun i => SchwartzMap.seminorm ℝ i.1 i.2)
  have hP : Continuous P := Seminorm.continuous_finsetSup fun i _ =>
    (schwartz_withSeminorms ℝ Space3 ℂ).continuous_seminorm i
  obtain ⟨B, hB⟩ := hU.bddAbove_image (hP.const_mul ((2:ℝ)^k)).continuousOn
  let K := max 1 B
  have hK : 1 ≤ K := le_max_left _ _
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  let M := (2:ℝ)^m
  have hM : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  let C := M * (M*K)
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le hM (one_le_mul_of_one_le_of_one_le hM hK)
  refine ⟨C, hC, fun {l} hl y p hp f hf n hn x => ?_⟩
  have hl₀ : 0 ≤ l := zero_le_one.trans hl
  let W (z : Space3) := grazingCarrierPhase (l^2 • p) (z-y)
  let G (z : Space3) := f (l • (z-y))
  let X := l • (x-y)
  let w := (1+‖X‖)^k
  have hw₀ : 0 ≤ w := by dsimp only [w]; positivity
  have hW : ContDiff ℝ ∞ W := by
    simpa only [W, one_smul, neg_add_eq_sub] using carrierPhase_smooth (-y) (l^2 • p) 1
  have hG : ContDiff ℝ ∞ G := (f.smooth ⊤).comp ((contDiff_id.sub contDiff_const).const_smul l)
  have hPhase (i : ℕ) (hi : i ≤ m) : ‖iteratedFDeriv ℝ i W x‖ ≤ M * l^(2*i) := by
    calc
      _ ≤ ‖l^2 • p‖^i := grazingCarrierPhase_jet y (l^2 • p) i x
      _ = (l^2 * ‖p‖)^i := by rw [norm_smul, Real.norm_of_nonneg (sq_nonneg l)]
      _ ≤ (l^2 * 2)^i :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hp (sq_nonneg l)) _
      _ = (2:ℝ)^i * l^(2*i) := by rw [mul_pow, pow_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by positivity)
  have hEnvelope (i : ℕ) (hi : i ≤ m) : w * ‖iteratedFDeriv ℝ i G x‖ ≤ K * l^i := by
    have hJet : w * ‖iteratedFDeriv ℝ i f X‖ ≤ K :=
      (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k,m)) le_rfl hi f X).trans
        ((hB ⟨f, hf, rfl⟩).trans (le_max_right _ _))
    have hScale : iteratedFDeriv ℝ i G x = l^i • iteratedFDeriv ℝ i f X := by
      dsimp only [G]
      rw [iteratedFDeriv_comp_sub (f := fun z : Space3 => f (l • z)),
        iteratedFDeriv_comp_const_smul l (f.smooth i)]
    calc
      _ = (w * ‖iteratedFDeriv ℝ i f X‖) * l^i := by
        rw [hScale, norm_smul, Real.norm_of_nonneg (pow_nonneg hl₀ _)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hJet (pow_nonneg hl₀ _)
  change w * ‖iteratedFDeriv ℝ n (fun z => W z * G z) x‖ ≤ C * l^(2*m)
  calc
    _ ≤ w * ∑ i ∈ Finset.range (n+1),
        (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i W x‖ * ‖iteratedFDeriv ℝ (n-i) G x‖ :=
      mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le hW hG x (by simp)) hw₀
    _ = ∑ i ∈ Finset.range (n+1),
        (n.choose i : ℝ) * (‖iteratedFDeriv ℝ i W x‖ * (w * ‖iteratedFDeriv ℝ (n-i) G x‖)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * (M*K*l^(2*m)) := by
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hin := Finset.mem_range_succ_iff.mp hi
      calc
        _ ≤ (M*l^(2*i)) * (K*l^(n-i)) :=
          mul_le_mul (hPhase i (hin.trans hn)) (hEnvelope (n-i) (Nat.sub_le n i |>.trans hn))
            (by positivity) (by positivity)
        _ = M*K*l^(2*i+(n-i)) := by rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by omega))
          (mul_nonneg hM₀ hK₀)
    _ = (2:ℝ)^n * (M*K*l^(2*m)) := by
      have hChoose : (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)) = (2:ℝ)^n := by
        exact_mod_cast Nat.sum_range_choose n
      rw [← Finset.sum_mul, hChoose]
    _ ≤ C*l^(2*m) := by
      rw [show C*l^(2*m) = M*(M*K*l^(2*m)) by dsimp only [C]; ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (by positivity)

end QG.Scalar.Measurements.Stations
