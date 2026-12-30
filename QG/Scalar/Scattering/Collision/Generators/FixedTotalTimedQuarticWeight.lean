import QG.Scalar.Scattering.Collision.Generators.FixedTotalTimedQuarticCompression
import QG.Scalar.Scattering.Collision.Generators.FixedTotalTimedMarkLogJet

/-! Timed occupation-weight prices and operator derivatives of the exact quartic. -/

noncomputable section
open Filter Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private inner_fixedTotalWeightCut_swap from QG.Scalar.Scattering.Collision.Occupation.FixedTotalWeightedOrdinary
open private norm_le_of_inner_bound from QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryJetLimitDerivative
open private fixedTotalWeightDecode_apply_weightCut from QG.Scalar.Scattering.Collision.Generators.FixedTotalTimedMarkLogJet
open private iteratedDeriv_eq_prescribed from QG.Scalar.Scattering.Collision.Mixed.ExactDressedPhysicalExitLogJetBounds
open private exp_log_weight_shift_le from QG.Scalar.Scattering.Collision.Generators.QuarticLogJetOccupationRows

local notation "H₀" => fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future
local notation "Fibre" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future
local notation "Op₀" => Op H₀
local notation "restUnitary" =>
  fixedTotalOccupationSumUnitary (1,0) unitOccupationTotal_future

local instance timedQuarticContinuousSMul : ContinuousSMul ℝ (Fibre →L[ℂ] Fibre) :=
  ⟨show Continuous (fun p : ℝ × (Fibre →L[ℂ] Fibre) => (p.1 : ℂ) • p.2) from
    (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd⟩

private theorem norm_taylor_sub_le_on
    {F G H : ℝ → ℂ} {x y : ℝ} (hF : ∀ z ∈ uIcc x y, HasDerivAt F (G z) z)
    (hG : ∀ z ∈ uIcc x y, HasDerivAt G (H z) z)
    {C : ℝ} (hC : 0 ≤ C) (hB : ∀ z ∈ uIcc x y, ‖H z‖ ≤ C) :
    ‖F y-F x-(y-x) • G x‖ ≤ C * ‖y-x‖^2 := by
  let K (z : ℝ) := F z-(z-x) • G x
  have hK (z : ℝ) (hz : z ∈ uIcc x y) : HasDerivAt K (G z-G x) z := by
    simpa only [K,Pi.sub_def,id_eq,one_smul] using
      (hF z hz).sub (((hasDerivAt_id z).sub_const x).smul_const (G x))
  have hL (z : ℝ) (hz : z ∈ uIcc x y) : ‖G z-G x‖ ≤ C * ‖y-x‖ := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hG z hz).hasDerivWithinAt) hB (convex_uIcc x y) left_mem_uIcc hz
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hC)
    simpa only [Real.norm_eq_abs] using abs_sub_left_of_mem_uIcc hz
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hK z hz).hasDerivWithinAt) hL (convex_uIcc x y) left_mem_uIcc right_mem_uIcc
  simpa only [K,sub_self,zero_smul,sub_zero,sub_right_comm,pow_two,mul_assoc] using h

private theorem hasDerivAt_quarticCut_of_pairings
    (S : Set ℝ) (hS : IsOpen S) (F G H : ℝ → Op₀) (J K L : Fibre → Fibre → ℝ → ℂ)
    (hF : ∀ y ∈ S, ∀ u v, ⟪v,F y u⟫_ℂ = J u v y)
    (hG : ∀ y ∈ S, ∀ u v, ⟪v,G y u⟫_ℂ = K u v y)
    (hH : ∀ y ∈ S, ∀ u v, ⟪v,H y u⟫_ℂ = L u v y)
    (hJ : ∀ u v y, y ∈ S → HasDerivAt (J u v) (K u v y) y)
    (hK : ∀ u v y, y ∈ S → HasDerivAt (K u v) (L u v y) y)
    {x B : ℝ} (hx : x ∈ S) (hB : 0 ≤ B) (hL : ∀ y ∈ S, ‖H y‖ ≤ B) :
    HasDerivAt F (G x) x := by
  obtain ⟨r,hr,hrS⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds hx)
  have hTaylor (y : ℝ) (hy : y ∈ Metric.ball x r) :
      ‖F y - F x - (y-x) • G x‖ ≤ B * ‖y-x‖^2 := by
    have hSeg : uIcc x y ⊆ S := by
      intro z hz
      apply hrS
      rw [Metric.mem_ball,Real.dist_eq] at hy ⊢
      exact (abs_sub_left_of_mem_uIcc hz).trans_lt hy
    apply norm_le_of_inner_bound _ (mul_nonneg hB (sq_nonneg _))
    intro u v
    have h := norm_taylor_sub_le_on (fun z hz => hJ u v z (hSeg hz))
      (fun z hz => hK u v z (hSeg hz))
      (mul_nonneg (mul_nonneg hB (norm_nonneg u)) (norm_nonneg v))
      (fun z hz => by
        rw [← hH z (hSeg hz) u v]
        calc
          _ ≤ ‖v‖ * ‖H z u‖ := norm_inner_le_norm _ _
          _ ≤ ‖v‖ * (B * ‖u‖) := mul_le_mul_of_nonneg_left
            (((H z).le_opNorm u).trans
              (mul_le_mul_of_nonneg_right (hL z (hSeg hz)) (norm_nonneg _))) (norm_nonneg v)
          _ = _ := by ring)
    have he : ((y-x) • G x) u = ((y-x : ℝ) : ℂ) • G x u := rfl
    rw [sub_apply, sub_apply, he, inner_sub_right, inner_sub_right, inner_smul_right,
      hF y (hrS hy), hF x hx, hG x hx]
    exact h.trans_eq (by ring)
  refine hasDerivAt_iff_tendsto.mpr ?_
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_
    (show Tendsto (fun y : ℝ => B * ‖y-x‖) (𝓝 x) (𝓝 0) by
      have h : ContinuousAt (fun y : ℝ => B * ‖y-x‖) x := by fun_prop
      simpa only [sub_self,norm_zero,mul_zero] using h.tendsto)
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  refine (mul_le_mul_of_nonneg_left (hTaylor y hy) (inv_nonneg.mpr (norm_nonneg _))).trans_eq ?_
  by_cases h : ‖y-x‖ = 0
  · simp [h]
  · field_simp


private theorem quarticWeightPrice_antitone (n : ℕ) {η δ : ℝ} (h : η ≤ δ) :
    quarticWeightPrice δ n ≤ quarticWeightPrice η n := by
  unfold quarticWeightPrice
  exact mul_le_mul_of_nonneg_right (Real.exp_monotone
    (mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg _))) (by positivity)

private theorem exp_polynomial_bound (k : ℕ) {x : ℝ} (hx : x ≤ 0) :
    Real.exp x * (1+|x|)^k ≤ (k.factorial : ℝ) * Real.exp 1 := by
  simpa only [zero_add,abs_zero,add_zero,one_pow,Real.exp_zero,one_mul,mul_one] using
    exp_log_weight_shift_le k 0 x hx

/-- The measured quartic gives actual bounded finite Wick matrices, with
their ordinary operator derivatives and finite timed weight prices.
All jet orders use the same angular chart. The price supplier for order
`k` is instantiated only with the profile bound through `k`. -/
theorem exists_fixedTotal_timedQuarticFiniteLogJets
    (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A)
    : ∃ C : ℕ → ℝ → ℝ, (∀ k b, 0 ≤ C k b) ∧
      ∀ (β : ℝ → ℝ) {X : ℝ},
        (∀ k : ℕ, ContDiffOn ℝ k (fun y => β (Real.exp y)) (Iio X)) →
        ∀ B : ℕ → ℝ, (∀ k, 0 ≤ B k) →
        (∀ k j, j ≤ k → ∀ y < X, ‖iteratedDeriv j (fun z => β (Real.exp z)) y‖ ≤ B k) →
        ∃ T : ℕ → ℕ → ℝ → Op₀, ∀ N k x, Real.exp x < fixedTotalTimedQuarticCap A → x < X →
        (∀ u v : Fibre, ⟪v,T N k x u⟫_ℂ = fixedTotalTimedQuarticFiniteLogJet A c β N k X u v x) ∧
        HasDerivAt (T N k) (T N (k+1) x) x ∧
        iteratedDeriv k (T N 0) x = T N k x ∧
        (∀ j : ℕ, ContDiffAt ℝ j (T N 0) x) ∧
        ∀ {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) (η : ℝ), 0 < η → η ≤ a-b →
          FixedTotalTimedJetWeightBound a b (hb.trans hba.le) hb (T N k x)
            (C k (B k) * ∑' n, quarticWeightPrice η n) := by
  choose K hK hData using fun (k : ℕ) (b : ℝ) =>
    exists_fixedTotalTimedQuarticJetCompressions A c hCharge k (max 0 b) (le_max_left _ _)
  let C (k : ℕ) (b : ℝ) := K k b * ((k+7).factorial * Real.exp 1)
  have hC (k : ℕ) (b : ℝ) : 0 ≤ C k b := by unfold C; positivity [hK k b]
  refine ⟨C,hC,?_⟩
  intro β X hβ B hB₀ hB
  let S : Set ℝ := {x | Real.exp x < fixedTotalTimedQuarticCap A} ∩ Iio X
  have hS : IsOpen S := (isOpen_lt Real.continuous_exp continuous_const).inter isOpen_Iio
  have hPrice (k : ℕ) (x : ℝ) (hx : x ∈ S) :
      K k (B k) * (Real.exp x * (1+|x|)^(k+7)) ≤ C k (B k) := by
    have hx₀ : Real.exp x ≤ 1 :=
      hx.1.le.trans ((fixedTotalTimedQuarticCap_lt_edge A).le.trans (min_le_left _ _))
    exact mul_le_mul_of_nonneg_left (exp_polynomial_bound (k+7) (Real.exp_le_one_iff.mp hx₀))
      (hK k (B k))
  choose U hU hUn hUw using fun k x (hx : x ∈ S) =>
    hData k (B k) β (hβ k) (fun j hj y hy => (hB k j hj y hy).trans (le_max_right _ _))
      x hx.1.le hx.2
  classical
  let T (N k : ℕ) (x : ℝ) := if hx : x ∈ S then U k x hx N else 0
  let J := fixedTotalTimedQuarticFiniteLogJet A c β
  have hT (N k : ℕ) (x : ℝ) (hx : x ∈ S) (u v : Fibre) :
      ⟪v,T N k x u⟫_ℂ = J N k X u v x := by
    simpa only [T,dite_eq_left hx] using hU k x hx N u v
  have hD (N k : ℕ) (x : ℝ) (hx : x ∈ S) : HasDerivAt (T N k) (T N (k+1) x) x := by
    let P := C (k+2) (B (k+2)) * ∑ n ∈ Finset.range (N+1), quarticWeightPrice 0 n
    have hP : 0 ≤ P := mul_nonneg (hC _ _) (Finset.sum_nonneg fun n _ => quarticWeightPrice_nonneg 0 n)
    refine hasDerivAt_quarticCut_of_pairings S hS (T N k) (T N (k+1)) (T N (k+2))
      (J N k X) (J N (k+1) X) (J N (k+2) X) (hT N k) (hT N (k+1)) (hT N (k+2))
      (fun u v y hy => hasDerivAt_fixedTotalTimedQuarticFiniteLogJet A c hCharge β N k
        (hβ (k+2)) (hB₀ (k+2)) (hB (k+2)) hy.1 hy.2 u v)
      (fun u v y hy => hasDerivAt_fixedTotalTimedQuarticFiniteLogJet A c hCharge β N (k+1)
        (hβ (k+1+2)) (hB₀ (k+1+2)) (hB (k+1+2)) hy.1 hy.2 u v) hx hP ?_
    intro y hy
    simp only [T,dite_eq_left hy]
    exact (hUn (k+2) y hy N).trans (mul_le_mul_of_nonneg_right (hPrice (k+2) y hy)
      (Finset.sum_nonneg fun n _ => quarticWeightPrice_nonneg 0 n))
  refine ⟨T,?_⟩
  intro N k x hx hxX
  have hxS : x ∈ S := ⟨hx,hxX⟩
  refine ⟨hT N k x hxS,hD N k x hxS,
    iteratedDeriv_eq_prescribed hS (T N) k (fun j _ => hD N j) k le_rfl x hxS,?_,?_⟩
  · intro j
    have h := contDiffOn_of_prescribed_logJets hS (T N) j
      (fun k _ y hy => (hD N k y hy).continuousAt.continuousWithinAt) (fun k _ => hD N k)
    exact (h x hxS).contDiffAt (hS.mem_nhds hxS)
  · intro a b hb hba η hη hηab
    let V : Op₀ := (fixedTotalWeightCut b hb N).comp
      ((T N k x).comp (fixedTotalWeightDecode a (hb.trans hba.le)))
    refine ⟨V,?_,?_⟩
    · apply ContinuousLinearMap.ext
      intro u
      let z := fixedTotalWeightDecode a (hb.trans hba.le) u
      change fixedTotalWeightDecode b hb (fixedTotalWeightCut b hb N (T N k x z)) = T N k x z
      rw [fixedTotalWeightDecode_apply_weightCut]
      apply ext_inner_left ℂ
      intro v
      change ⟪v,fixedTotalWeightCut 0 le_rfl N (T N k x z)⟫_ℂ = ⟪v,T N k x z⟫_ℂ
      rw [inner_fixedTotalWeightCut_swap,hT N k x hxS,hT N k x hxS]
      unfold J fixedTotalTimedQuarticFiniteLogJet
      refine Finset.sum_congr rfl fun n hn => ?_
      apply fixedTotalLifted_congr_ae _ _ _ _ _ Filter.EventuallyEq.rfl
      have hN : 0+n ≤ N := by have := Finset.mem_range.mp hn; omega
      change fixedTotalOccupationWave (restUnitary (fixedTotalWeightCut 0 le_rfl N v) (0+n)) =ᵐ[_]
        fixedTotalOccupationWave (restUnitary v (0+n))
      simp only [fixedTotalOccupationSumUnitary_apply,fixedTotalWeightCut_apply,
        ite_eq_left hN,zero_mul,Real.exp_zero,Complex.ofReal_one,one_smul]
      exact Filter.EventuallyEq.rfl
    · have hSum : (∑' n, quarticWeightPrice (a-b) n) ≤ ∑' n, quarticWeightPrice η n :=
        (summable_quarticWeightPrice (sub_pos.mpr hba)).tsum_le_tsum
          (fun n => quarticWeightPrice_antitone n hηab) (summable_quarticWeightPrice hη)
      unfold V
      simp only [T,dite_eq_left hxS]
      exact (hUw k x hxS hb hba N).trans (mul_le_mul (hPrice k x hxS) hSum
        (tsum_nonneg (quarticWeightPrice_nonneg _)) (hC k (B k)))

end QG.Scalar.Scattering
