import QG.Scalar.Geometry.ForwardRates.ForwardLowerInverse
import QG.Scalar.Geometry.MassVariation.MassRayInverseJetBound

/-! Uniform bounds for the same restricted physical Hessian on compact dates. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open private piLp_norm_le_sum from QG.Scalar.Geometry.Dirichlet.AuxInputRecovery
open private scalarOrderZeroShift from QG.Scalar.Geometry.MassVariation.MassRayHessianTranslation
open private wordOrbit wordOrbit_bound wordOrbit_zero scalarGradientOrbit_word_of_scalar
  wordIndex_ofFn fromZeroGradient fromZeroGradient_apply from
  QG.Scalar.Geometry.MassVariation.MassRayStrongTranslationOrbit

@[reducible] private local instance : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)



private def weakSlot (q : AuxiliarySlot) : WeakAuxiliary →L[ℝ] ScalarCompletion 0 :=
  PiLp.proj 2 (fun _ : AuxiliarySlot => ScalarCompletion 0) q

private theorem weakSlot_apply (q : AuxiliarySlot) (u : WeakAuxiliary) : weakSlot q u = u q := rfl

private theorem weakSlot_norm_le (q : AuxiliarySlot) (u : WeakAuxiliary) : ‖weakSlot q u‖ ≤ ‖u‖ :=
  PiLp.norm_apply_le u q

private local instance (i j : AuxiliaryJet) : Fact (1 ≤ coefficientExponent i j) :=
  ⟨by
    rcases i with i | i <;> rcases j with j | j <;> norm_num [coefficientExponent]
    rw [← ENNReal.toReal_le_toReal ENNReal.one_ne_top
      (ENNReal.div_ne_top (by norm_num) (by norm_num))]
    norm_num [ENNReal.toReal_div]⟩

variable {m : ℕ}

private def strongWeakOrbit (u : (AuxiliarySlot → ScalarCompletion m)) (x : Space3) : WeakAuxiliary :=
  weakAuxiliaryShift x (forwardStrongForget u)

private theorem strongWeakOrbit_smooth (u : (AuxiliarySlot → ScalarCompletion m)) : ContDiff ℝ m (strongWeakOrbit u) :=
  (forwardStrongForget_range_iff _).mp (Set.mem_range_self u)

private theorem weakSlot_strongWeakOrbit (u : (AuxiliarySlot → ScalarCompletion m)) (q : AuxiliarySlot) :
    weakSlot q ∘ strongWeakOrbit u =
      fromZeroGradient ∘ scalarGradientOrbit (dirichletForget (Nat.zero_le m) (u q)) := by
  funext x
  change scalarOrderZeroShift x (dirichletForget (Nat.zero_le m) (u q)) =
    fromZeroGradient (scalarGradientOrbit (dirichletForget (Nat.zero_le m) (u q)) x)
  rw [scalarGradientOrbit,fromZeroGradient_apply]

/-- The strong norm controls all derivatives through the chosen order of the actual weak
translation orbit, by constants of the fixed Cartesian coordinates. -/
theorem forward_weakAuxiliaryShift_strong_norm_iteratedFDeriv_le :
    ∃ C ≥ (0 : ℝ), ∀ (u : (AuxiliarySlot → ScalarCompletion m)) (n : ℕ), n ≤ m →
      ‖iteratedFDeriv ℝ n (fun x => weakAuxiliaryShift x (forwardStrongForget u)) 0‖ ≤ C * ‖u‖ := by
  let C (n : ℕ) := (Fintype.card (Fin n → Axis) : ℝ) *
    ((Fintype.card AuxiliarySlot : ℝ) * ‖fromZeroGradient‖)
  have hC (n : ℕ) : 0 ≤ C n := by dsimp only [C]; positivity
  refine ⟨∑ n ∈ Finset.range (m+1), C n, Finset.sum_nonneg (fun n _ => hC n),fun u n hn => ?_⟩
  have hn' : (n : ℕ∞ω) ≤ m := by exact_mod_cast hn
  let F := iteratedFDeriv ℝ n (strongWeakOrbit u) 0
  have hcoord (d : Fin n → Axis) (q : AuxiliarySlot) :
      ‖F (fun i => axis (d i)) q‖ ≤ ‖fromZeroGradient‖ * ‖u‖ := by
    let G := scalarGradientOrbit (dirichletForget (Nat.zero_le m) (u q))
    have he := (weakSlot q).iteratedFDeriv_comp_left (x := (0 : Space3)) (strongWeakOrbit_smooth u).contDiffAt hn'
    rw [weakSlot_strongWeakOrbit] at he
    rw [fromZeroGradient.iteratedFDeriv_comp_left (scalarGradientOrbit_contDiff_of_scalar (u q)).contDiffAt hn'] at he
    have hEval := DFunLike.congr_fun he (fun i : Fin n => axis (d i))
    change fromZeroGradient (iteratedFDeriv ℝ n G 0 (fun i => axis (d i))) =
      F (fun i => axis (d i)) q at hEval
    rw [← hEval, ← spatialDifferentialWord_ofFn_eq_iteratedFDeriv
      ((scalarGradientOrbit_contDiff_of_scalar (u q)).of_le hn') d 0]
    change ‖fromZeroGradient (spatialDifferentialWord G (List.ofFn d) 0)‖ ≤ _
    rw [scalarGradientOrbit_word_of_scalar (u q) (List.ofFn d) (by simpa)]
    exact (fromZeroGradient.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((wordOrbit_bound _ _ _).trans (norm_le_pi_norm _ _)) (ContinuousLinearMap.opNorm_nonneg _))
  have haxis (d : Fin n → Axis) : ‖F (fun i => axis (d i))‖ ≤
      ((Fintype.card AuxiliarySlot : ℝ) * ‖fromZeroGradient‖) * ‖u‖ := by
    calc
      _ ≤ ∑ q : AuxiliarySlot, ‖F (fun i => axis (d i)) q‖ := piLp_norm_le_sum _
      _ ≤ ∑ _q : AuxiliarySlot, ‖fromZeroGradient‖ * ‖u‖ := Finset.sum_le_sum (fun q _ => hcoord d q)
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]
  exact (cartesianMultilinear_norm_le F (by positivity) haxis).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun m _ => hC m) (Finset.mem_range.mpr (by omega))) (norm_nonneg _))

/-- Conversely, bounded derivatives of the weak translation orbit
control the full original ordered order-m norm. -/
theorem forward_strong_norm_le_weakAuxiliaryShift_iteratedFDeriv (u : (AuxiliarySlot → ScalarCompletion m)) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n ≤ (m : ℕ),
      ‖iteratedFDeriv ℝ n (fun x => weakAuxiliaryShift x (forwardStrongForget u)) 0‖ ≤ B) :
    ‖u‖ ≤ (Fintype.card (Orders m) : ℝ) * B := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro q
  let D := scalarZeroGradient ∘L weakSlot q
  have hD : ‖D‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    rw [one_mul]
    exact (scalarZeroGradient_bound _).trans (weakSlot_norm_le q w)
  let G := scalarGradientOrbit (dirichletForget (Nat.zero_le m) (u q))
  have heG : G = D ∘ strongWeakOrbit u := rfl
  have hcoord (d : Orders m) : ‖(u q).val d‖ ≤ B := by
    have hn : (d.1.1 : ℕ∞ω) ≤ m := by exact_mod_cast Nat.le_of_lt_succ d.1.2
    have hw : spatialDifferentialWord G (List.ofFn d.2) 0 = (u q).val d := by
      rw [scalarGradientOrbit_word_of_scalar (u q) (List.ofFn d.2) (by simpa using Nat.le_of_lt_succ d.1.2)]
      change wordOrbit (List.ofFn d.2) _ 0 (u q) = _
      rw [wordOrbit_zero, wordIndex_ofFn]
    rw [← hw]
    exact (spatialDifferentialWord_norm_le_iteratedFDeriv
      ((scalarGradientOrbit_contDiff_of_scalar (u q)).of_le hn) d.2 0).trans (by
      change ‖iteratedFDeriv ℝ (d.1.1) G 0‖ ≤ B
      rw [heG]
      have hΓ : ‖iteratedFDeriv ℝ (d.1.1) (strongWeakOrbit u) 0‖ ≤ B := by
        unfold strongWeakOrbit
        exact h _ (Nat.le_of_lt_succ d.1.2)
      refine (D.norm_iteratedFDeriv_comp_left (strongWeakOrbit_smooth u).contDiffAt hn).trans ?_
      calc
        _ ≤ 1 * ‖iteratedFDeriv ℝ (d.1.1) (strongWeakOrbit u) 0‖ :=
          mul_le_mul_of_nonneg_right hD (ContinuousMultilinearMap.opNorm_nonneg _)
        _ ≤ B := by rw [one_mul]; exact hΓ)
  change ‖(u q).val‖ ≤ _
  calc
    _ ≤ ∑ d : Orders m, ‖(u q).val d‖ := piLp_norm_le_sum _
    _ ≤ ∑ _d : Orders m, B := Finset.sum_le_sum fun d _ => hcoord d
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

open private scalarOrderZeroShift_zero from QG.Scalar.Geometry.MassVariation.MassRayWeakTranslationJets



/-- The compact-date weak inverse of the physical action lifts with one
strong bound when its translated operator derivatives through the chosen order are
uniformly bounded at the entrance. -/
theorem forward_centre_uniform_strong_inverse_of_shift_bounds
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) (m : ℕ)
    {M : ℝ} (hM : 0 ≤ M)
    (hshift : ∀ t ∈ K, ∀ n ≤ (m : ℕ),
      ‖iteratedFDeriv ℝ n
        (fun x => weakHessianOperator (weakHessianCoefficientShift x
          (continuationCentreHessianCoefficients A t))) 0‖ ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∃ T₆ : (AuxiliarySlot → ScalarCompletion m) ≃L[ℝ] (AuxiliarySlot → ScalarCompletion m),
      (∀ z, forwardStrongForget (T₆ z) =
        weakHessianOperator (continuationCentreHessianCoefficients A t) (forwardStrongForget z)) ∧
      ‖T₆.symm.toContinuousLinearMap‖ ≤ C := by
  obtain ⟨_,_,B,hB⟩ := A.stationary K hK 6
  let C := max 0 (B 0)
  have hC : 0 ≤ C := le_max_left _ _
  obtain ⟨D,hD,hJet⟩ := inverseJet_bound (X := Space3) (V := WeakAuxiliary) (W := WeakAuxiliary) hC hM m
  obtain ⟨L,hL,hOrbit⟩ := forward_weakAuxiliaryShift_strong_norm_iteratedFDeriv_le (m := m)
  let N := (Fintype.card (Orders m) : ℝ) * (D * L)
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  refine ⟨N,hN,fun t ht => ?_⟩
  obtain ⟨T,hT,hTbound,T₆,hT₆,hTi,_⟩ :=
    forward_centre_hessian_strong_linear_inverse A m t ((hB t ht).2.2.1)
  have hC' : ‖T.symm.toContinuousLinearMap‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro w
    exact (hTbound w).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  let H (x : Space3) := weakHessianOperator (weakHessianCoefficientShift x
    (continuationCentreHessianCoefficients A t))
  have hH : ContDiff ℝ m H := by
    have hop := weakHessianOperator.contDiff (n := (m : ℕ∞ω))
    exact hop.comp (continuation_centre_hessian_coefficientShift_contDiff A t m)
  have hzero (w : WeakAuxiliary) : weakAuxiliaryShift 0 w = w := by
    apply PiLp.ext
    intro q
    exact scalarOrderZeroShift_zero (w q)
  have hH₀ : T.toContinuousLinearMap = H 0 := by
    ext w : 1
    rw [hT]
    change weakHessianOperator (continuationCentreHessianCoefficients A t) w =
      weakHessianOperator (weakHessianCoefficientShift 0 (continuationCentreHessianCoefficients A t)) w
    rw [weakHessianOperator_coefficientShift, neg_zero]
    change _ = weakAuxiliaryShift 0
      (weakHessianOperator (continuationCentreHessianCoefficients A t) (weakAuxiliaryShift 0 w))
    rw [hzero,hzero]
  refine ⟨T₆,fun z => ?_,?_⟩
  · rw [hT₆, ← hT]
    rfl
  apply ContinuousLinearMap.opNorm_le_bound _ hN
  intro z
  let u (x : Space3) := weakAuxiliaryShift x (forwardStrongForget (T₆.symm z))
  let v (x : Space3) := weakAuxiliaryShift x (forwardStrongForget z)
  have hsmooth (w : (AuxiliarySlot → ScalarCompletion m)) :
      ContDiff ℝ m (fun x => weakAuxiliaryShift x (forwardStrongForget w)) :=
    (forwardStrongForget_range_iff _).mp (Set.mem_range_self w)
  have he (x : Space3) : H x (u x) = v x := by
    unfold H
    rw [weakHessianOperator_coefficientShift]
    change weakAuxiliaryShift x (weakHessianOperator (continuationCentreHessianCoefficients A t)
      (weakAuxiliaryShift (-x) (weakAuxiliaryShift x (forwardStrongForget (T₆.symm z))))) =
      weakAuxiliaryShift x (forwardStrongForget z)
    rw [weakAuxiliaryShift_cancel,hTi,← hT,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply]
  have hU := hJet H u v T 0 (L * ‖z‖) (by positivity)
    hH (hsmooth _) (hsmooth _) hH₀ he hC' (hshift t ht) (hOrbit z)
  have hStrong := forward_strong_norm_le_weakAuxiliaryShift_iteratedFDeriv (T₆.symm z) (by positivity) hU
  change ‖T₆.symm z‖ ≤ N * ‖z‖
  simpa only [N,mul_assoc] using hStrong

/-- The physical stationary Hessian has a uniform inverse on each fixed lower completion. -/
theorem radial_forward_lower_hessian_inverse_on_compact
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {m : ℕ} (hm : m ≤ 6) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∃ T₆ : (AuxiliarySlot → ScalarCompletion m) ≃L[ℝ] (AuxiliarySlot → ScalarCompletion m),
      (∀ z, forwardStrongForget (T₆ z) =
        weakHessianOperator (continuationCentreHessianCoefficients A t) (forwardStrongForget z)) ∧
      ‖T₆.symm.toContinuousLinearMap‖ ≤ C := by
  classical
  have hvalues := continuation_centre_value_spatialWord_bound_on_compact A hK
  have hrates := continuation_centre_rate_spatialWord_bound_on_compact A hK
  let L := AuxiliaryJet × AuxiliaryJet × Orders 6
  have H (p : L) := continuation_centre_hessian_spatialWord_bound_on_compact A hK hvalues hrates
    p.1 p.2.1 (List.ofFn p.2.2.2)
  choose C hC h using H
  let B := ∑ p : L, C p
  have hB : 0 ≤ B := Finset.sum_nonneg fun p _ => hC p
  have hjet (t : ℝ) (ht : t ∈ K) (i j : AuxiliaryJet) (w : List Axis) (hw : w.length ≤ 6) :
      lpNorm (spatialDifferentialWord (canonicalHessianKernel units (A.y t) (A.a t) i j) w)
        (coefficientExponent i j) volume ≤ B := by
    let p : L := (i,j,⟨⟨w.length,Nat.lt_succ_of_le hw⟩,w.get⟩)
    exact (by simpa only [p,List.ofFn_get] using h p t ht :
      lpNorm (spatialDifferentialWord (canonicalHessianKernel units (A.y t) (A.a t) i j) w)
          (coefficientExponent i j) volume ≤ C p).trans
      (Finset.single_le_sum (fun q _ => hC q) (Finset.mem_univ p))
  obtain ⟨M,hM,hshift⟩ := continuation_centre_hessian_shift_bound_of_spatialWord_bounds A hB hjet
  exact forward_centre_uniform_strong_inverse_of_shift_bounds A hK m hM
    (fun t ht n hn => hshift t ht n (hn.trans hm))

end QG.Scalar.Geometry.Dirichlet
