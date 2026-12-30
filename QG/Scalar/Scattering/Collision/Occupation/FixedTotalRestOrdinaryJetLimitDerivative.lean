import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryJetWeightLimit
import Mathlib.Analysis.Calculus.MeanValue

/-! Differentiation in operator norm by a uniform scalar Taylor bound. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel
open private inner_fixedTotalWeightCut_swap from QG.Scalar.Scattering.Collision.Occupation.FixedTotalWeightedOrdinary

local notation "RestSum" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future
local notation "P[" N "]" => fixedTotalWeightCut (P := (1,0)) (hP := unitOccupationTotal_future) 0 le_rfl N
local instance : NormedSpace ℝ (RestSum →L[ℂ] RestSum) :=
  NormedSpace.restrictScalars ℝ ℂ _
local instance : ContinuousSMul ℝ (RestSum →L[ℂ] RestSum) :=
  ⟨show Continuous (fun p : ℝ × (RestSum →L[ℂ] RestSum) => (p.1 : ℂ) • p.2) from
    (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd⟩

private theorem norm_le_of_inner_bound
    (T : RestSum →L[ℂ] RestSum) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u v : RestSum, ‖⟪v,T u⟫_ℂ‖ ≤ B * ‖u‖ * ‖v‖) : ‖T‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro u
  have hu := h u (T u)
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm] at hu
  by_cases hZero : ‖T u‖ = 0
  · rw [hZero]
    exact mul_nonneg hB (norm_nonneg _)
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using hu)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hZero))

private theorem norm_taylor_sub_le
    {F G H : ℝ → ℂ} (hF : ∀ x : ℝ, HasDerivAt F (G x) x)
    (hG : ∀ x : ℝ, HasDerivAt G (H x) x)
    {x y C : ℝ} (hC : 0 ≤ C) (hB : ∀ z ∈ uIcc x y, ‖H z‖ ≤ C) :
    ‖F y-F x-(y-x) • G x‖ ≤ C * ‖y-x‖^2 := by
  let K (z : ℝ) := F z-(z-x) • G x
  have hK (z : ℝ) : HasDerivAt K (G z-G x) z := by
    simpa only [K,Pi.sub_def,id_eq,one_smul] using
      (hF z).sub (((hasDerivAt_id z).sub_const x).smul_const (G x))
  have hL (z : ℝ) (hz : z ∈ uIcc x y) : ‖G z-G x‖ ≤ C * ‖y-x‖ := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (hG z).hasDerivWithinAt) hB (convex_uIcc x y) left_mem_uIcc hz
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hC)
    simpa only [Real.norm_eq_abs] using abs_sub_left_of_mem_uIcc hz
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hK z).hasDerivWithinAt) hL (convex_uIcc x y) left_mem_uIcc right_mem_uIcc
  simpa only [K,sub_self,zero_smul,sub_zero,sub_right_comm,pow_two,mul_assoc] using h

/-- Exact paired cutoff derivatives, a common local second derivative
bound, and pointwise operator-norm convergence identify the derivative
of the limiting operator. -/
theorem hasDerivAt_fixedTotalOperatorLimit_of_pairing
    (T U V : ℕ → ℝ → RestSum →L[ℂ] RestSum)
    (T₀ U₀ : ℝ → RestSum →L[ℂ] RestSum) (x : ℝ)
    (hT : ∀ N (u v : RestSum) (y : ℝ),
      HasDerivAt (fun z => ⟪v,T N z u⟫_ℂ) ⟪v,U N y u⟫_ℂ y)
    (hU : ∀ N (u v : RestSum) (y : ℝ),
      HasDerivAt (fun z => ⟪v,U N z u⟫_ℂ) ⟪v,V N y u⟫_ℂ y)
    (hT₀ : ∀ y : ℝ, Tendsto (fun N => T N y) atTop (𝓝 (T₀ y)))
    (hU₀ : Tendsto (fun N => U N x) atTop (𝓝 (U₀ x)))
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hV : ∀ N y, y ∈ Metric.ball x r → ‖V N y‖ ≤ C) :
    HasDerivAt T₀ (U₀ x) x := by
  have hTaylor (y : ℝ) (hy : y ∈ Metric.ball x r) :
      ‖T₀ y-T₀ x-(y-x) • U₀ x‖ ≤ C * ‖y-x‖^2 := by
    have hSeg : uIcc x y ⊆ Metric.ball x r := by
      intro z hz
      rw [Metric.mem_ball,Real.dist_eq] at hy ⊢
      exact (abs_sub_left_of_mem_uIcc hz).trans_lt hy
    have hTaylorN (N : ℕ) : ‖T N y-T N x-(y-x) • U N x‖ ≤ C * ‖y-x‖^2 := by
      apply norm_le_of_inner_bound _ (mul_nonneg hC (sq_nonneg _))
      intro u v
      have h := norm_taylor_sub_le (hT N u v) (hU N u v)
        (mul_nonneg (mul_nonneg hC (norm_nonneg u)) (norm_nonneg v))
        (fun z hz => by
          calc
            _ ≤ ‖v‖ * ‖V N z u‖ := norm_inner_le_norm _ _
            _ ≤ ‖v‖ * (C * ‖u‖) := mul_le_mul_of_nonneg_left
              (((V N z).le_opNorm u).trans
                (mul_le_mul_of_nonneg_right (hV N z (hSeg hz)) (norm_nonneg _))) (norm_nonneg v)
            _ = _ := by ring)
      have he : ((y-x) • U N x) u = ((y-x : ℝ) : ℂ) • U N x u := rfl
      rw [sub_apply,sub_apply,he,inner_sub_right,inner_sub_right,inner_smul_right]
      exact h.trans_eq (by ring)
    have h := ((hT₀ y).sub (hT₀ x)).sub (hU₀.const_smul (y-x))
    exact le_of_tendsto h.norm (Eventually.of_forall hTaylorN)
  refine hasDerivAt_iff_tendsto.mpr ?_
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_
    (show Tendsto (fun y : ℝ => C * ‖y-x‖) (𝓝 x) (𝓝 0) by
      have h : ContinuousAt (fun y : ℝ => C * ‖y-x‖) x := by fun_prop
      simpa only [sub_self,norm_zero,mul_zero] using h.tendsto)
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  refine (mul_le_mul_of_nonneg_left (hTaylor y hy) (inv_nonneg.mpr (norm_nonneg _))).trans_eq ?_
  by_cases h : ‖y-x‖ = 0
  · simp [h]
  · field_simp

private theorem inner_fixedTotalRestOrdinary_encodedJet
    (A : CollisionData) (c : Constants) (S : Set ℕ) (hR : ∀ d, A.R d ≤ Real.exp (-2))
    (order N : ℕ) (x α β : ℝ) (hβ : 0 ≤ β) (hβα : β < α)
    (T V : RestSum →L[ℂ] RestSum)
    (hT : ∀ u v : RestSum, ⟪v,T u⟫_ℂ = fixedTotalRestOrdinaryFiniteLogJet A c S N order u v x)
    (hV : (fixedTotalWeightDecode β hβ).comp V =
      T.comp (fixedTotalWeightDecode α (hβ.trans hβα.le))) (u v : RestSum) :
    ⟪v,V u⟫_ℂ = fixedTotalRestOrdinaryFiniteLogJet A c S N order
      (fixedTotalWeightDecode α (hβ.trans hβα.le) u) (fixedTotalWeightCut β hβ N v) x := by
  let z := fixedTotalWeightDecode α (hβ.trans hβα.le) u
  have hCut : T = P[N].comp (T.comp P[N]) :=
    fixedTotalRestOrdinaryFiniteLogJet_operator_cut A c S hR le_rfl order x T T hT hT
  have hTcut : P[N] (T z) = T z := by
    have he : T z = P[N] (T (P[N] z)) := DFunLike.congr_fun hCut z
    rw [he]
    ext n
    simp only [fixedTotalWeightCut_apply]
    split_ifs <;> simp
  have hEncode : V u = fixedTotalWeightCut β hβ N (T z) := by
    apply fixedTotalWeightDecode_injective β hβ
    have hLeft : fixedTotalWeightDecode β hβ (V u) = T z := DFunLike.congr_fun hV u
    have hRight : fixedTotalWeightDecode β hβ (fixedTotalWeightCut β hβ N (T z)) = P[N] (T z) := by
      ext n
      rw [fixedTotalWeightDecode_apply,fixedTotalWeightCut_apply,fixedTotalWeightCut_apply]
      split_ifs
      · rw [smul_smul,← Complex.ofReal_mul,← Real.exp_add,
          show -β*(n : ℝ)+β*n = 0 by ring,zero_mul,Real.exp_zero]
      · rw [smul_zero]
    exact hLeft.trans (hRight.trans hTcut).symm
  rw [hEncode,inner_fixedTotalWeightCut_swap,hT]

private theorem ordinaryDegreeBudget_mono_energy {U V : ℝ} (hU : 0 ≤ U) (hUV : U ≤ V)
    (b : ℝ) (S : Set ℕ) (d : ℕ) :
    ordinaryDegreeBudget U b S d ≤ ordinaryDegreeBudget V b S d := by
  unfold ordinaryDegreeBudget
  split_ifs with hd
  · have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd.1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hU hUV (by linarith)) (Real.exp_nonneg _)) (Real.exp_nonneg _)
  · rfl

/-- On the common rest occupation sum, the limit operators for the
ordinary block have their successive logarithmic derivatives in
operator norm between every strict pair of exponential weights. -/
theorem exists_fixedTotalRestOrdinary_weightedJet_hasDerivAt (A : CollisionData)
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A' : CollisionData), A'.χ = A.χ → (∀ d, A'.R d ≤ R d) →
      ∀ (c : Constants) (S : Set ℕ) (α β : ℝ) (hβ : 0 ≤ β) (hβα : β < α),
        ∃ (V : ℕ → ℝ → ℕ → RestSum →L[ℂ] RestSum)
          (W : ℕ → ℝ → RestSum →L[ℂ] RestSum),
          (∀ order x N (u v : RestSum), ⟪v,V order x N u⟫_ℂ =
            fixedTotalRestOrdinaryFiniteLogJet A' c S N order
              (fixedTotalWeightDecode α (hβ.trans hβα.le) u) (fixedTotalWeightCut β hβ N v) x) ∧
          (∀ order x, Tendsto (V order x) atTop (𝓝 (W order x))) ∧
          ∀ order x, HasDerivAt (W order) (W (order+1) x) x := by
  obtain ⟨Q,_,hQp,hQc,hBound⟩ := exists_fixedTotalRestOrdinary_weightedFiniteLogJet_allOrders A cap hcap
  obtain ⟨R,hRa,hRp,hRc,hLimit⟩ := exists_fixedTotalRestOrdinary_weightedJet_normLimit A Q hQp
  refine ⟨R,hRa,hRp,fun d => (hRc d).trans (hQc d).1,?_⟩
  intro A' hχ hA' c S α β hβ hβα
  have hAQ (d : ℕ) : A'.R d ≤ Q d := (hA' d).trans (hRc d)
  have hR (d : ℕ) : A'.R d ≤ Real.exp (-2) := (hAQ d).trans (hQc d).2
  have hAll (order : ℕ) (x : ℝ) := (hLimit order).choose_spec.2 A' hχ hA' c S x α β hβ hβα
  choose T V W hT hEncode _ hConv using hAll
  have hInner (order : ℕ) (x : ℝ) (N : ℕ) (u v : RestSum) :=
    inner_fixedTotalRestOrdinary_encodedJet A' c S hR order N x α β hβ hβα
      (T order x N) (V order x N) (hT order x N) (hEncode order x N) u v
  refine ⟨V,W,hInner,hConv,?_⟩
  intro order x
  obtain ⟨C,hC,hPrice⟩ := hBound (order+2)
  let G (d : ℕ) : ℝ := if order+2 ≤ d then 1 else C
  have hG (d : ℕ) : 0 ≤ G d := by unfold G; split <;> linarith
  have hGC (d : ℕ) : G d ≤ C := by unfold G; split <;> linarith
  let E (y : ℝ) := c.vertex * Real.exp (logMassOfLogCollision c y)
  have hE (y : ℝ) : 0 ≤ E y := mul_nonneg (vertex_pos c).le (Real.exp_nonneg _)
  let B (y : ℝ) := ∑' d, G d * ordinaryDegreeBudget (E y) β S d
  have hB (y : ℝ) : 0 ≤ B y :=
    tsum_nonneg fun d => mul_nonneg (hG d) (ordinaryDegreeBudget_nonneg (hE y) β S d)
  have hSummable (y : ℝ) : Summable (fun d => G d * ordinaryDegreeBudget (E y) β S d) :=
    ((summable_ordinaryDegreeBudget (hE y) β S).mul_left C).of_nonneg_of_le
      (fun d => mul_nonneg (hG d) (ordinaryDegreeBudget_nonneg (hE y) β S d))
      (fun d => mul_le_mul_of_nonneg_right (hGC d) (ordinaryDegreeBudget_nonneg (hE y) β S d))
  have hBmono {y z : ℝ} (hyz : y ≤ z) : B y ≤ B z := by
    have hE' : E y ≤ E z := mul_le_mul_of_nonneg_left (Real.exp_monotone (by
      unfold logMassOfLogCollision
      linarith)) (vertex_pos c).le
    exact (hSummable y).tsum_le_tsum
      (fun d => mul_le_mul_of_nonneg_left (ordinaryDegreeBudget_mono_energy (hE y) hE' β S d) (hG d))
      (hSummable z)
  let δ := α-β
  have hδ : 0 ≤ δ := sub_nonneg.mpr hβα.le
  have hJ (u : RestSum) :
      fixedTotalWeightDecode β hβ (fixedTotalWeightDecode δ hδ u) =
        fixedTotalWeightDecode α (hβ.trans hβα.le) u := by
    rw [fixedTotalWeightDecode_add]
    simp only [show β+δ = α by dsimp only [δ]; ring]
  have hD (j N : ℕ) (u v : RestSum) (y : ℝ) :
      HasDerivAt (fun z => ⟪v,V j z N u⟫_ℂ) ⟪v,V (j+1) y N u⟫_ℂ y := by
    simp_rw [hInner]
    exact hasDerivAt_fixedTotalRestOrdinaryFiniteLogJet A' c S N j
      (fixedTotalWeightDecode α (hβ.trans hβα.le) u) (fixedTotalWeightCut β hβ N v) y hR
  refine hasDerivAt_fixedTotalOperatorLimit_of_pairing (fun N y => V order y N)
    (fun N y => V (order+1) y N) (fun N y => V (order+2) y N)
    (W order) (W (order+1)) x (hD order) (hD (order+1)) (hConv order) (hConv (order+1) x)
    (hB (x+1)) zero_lt_one (fun N y hy => ?_)
  have hy' : y ≤ x+1 := by
    have hAbs : |y-x| < 1 := by simpa only [Metric.mem_ball,Real.dist_eq] using hy
    linarith [(abs_lt.mp hAbs).2]
  apply norm_le_of_inner_bound _ (hB (x+1))
  intro u v
  rw [hInner, ← hJ]
  have h := hPrice A' hχ hAQ c S y β hβ N N (fixedTotalWeightDecode δ hδ u) v
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul (hBmono hy')
    (norm_fixedTotalWeightDecode_apply_le δ hδ u) (norm_nonneg _) (hB _)) (norm_nonneg _))

end QG.Scalar.Scattering
