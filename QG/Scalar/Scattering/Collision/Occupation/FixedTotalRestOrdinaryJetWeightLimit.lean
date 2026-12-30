import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryJetCutCompatibility

/-! Norm convergence of ordinary rest jets between decreasing weights. -/

noncomputable section
open Filter Set
open scoped InnerProductSpace
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel
open private norm_fixedTotalWeightDecode_sub_cut_decode_le
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationWeightLimit

local notation "RestSum" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future
local notation "P[" N "]" => fixedTotalWeightCut (P := (1,0)) (hP := unitOccupationTotal_future) 0 le_rfl N

private theorem fixedTotalWeightDecode_commutes_countCut (a : ℝ) (ha : 0 ≤ a) (N : ℕ)
    (u : RestSum) : fixedTotalWeightDecode a ha (P[N] u) = P[N] (fixedTotalWeightDecode a ha u) := by
  ext n
  rw [fixedTotalWeightDecode_apply,fixedTotalWeightCut_apply,fixedTotalWeightCut_apply,
    fixedTotalWeightDecode_apply]
  split_ifs
  · simp
  · rw [smul_zero]

/-- A family of operators compatible with the exact two-sided count
compressions converges in operator norm across any strict weight gap.
The constant uses the uniform same-weight bounds at the two endpoints. -/
theorem exists_fixedTotal_countCut_weighted_normLimit
    {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α)
    (T : ℕ → RestSum →L[ℂ] RestSum)
    (hT : ∀ {N L : ℕ}, N ≤ L → T N = P[N].comp ((T L).comp P[N]))
    {Bα Bβ : ℝ} (hBα : 0 ≤ Bα) (hBβ : 0 ≤ Bβ)
    (hα : ∀ N M, ‖(fixedTotalWeightCut α (hβ.trans hβα.le) M).comp
      ((T N).comp (fixedTotalWeightDecode α (hβ.trans hβα.le)))‖ ≤ Bα)
    (hβ' : ∀ N M, ‖(fixedTotalWeightCut β hβ M).comp
      ((T N).comp (fixedTotalWeightDecode β hβ))‖ ≤ Bβ) :
    ∃ V : ℕ → RestSum →L[ℂ] RestSum, ∃ W : RestSum →L[ℂ] RestSum,
      (∀ N, (fixedTotalWeightDecode β hβ).comp (V N) =
        (T N).comp (fixedTotalWeightDecode α (hβ.trans hβα.le))) ∧
      (∀ N, ‖V N - W‖ ≤ Real.exp (-(α-β)*N) * (Bα+Bβ)) ∧
      Tendsto V atTop (𝓝 W) := by
  let δ := α-β
  have hδ : 0 < δ := sub_pos.mpr hβα
  let Ja := fixedTotalWeightDecode (P := (1,0)) (hP := unitOccupationTotal_future) α (hβ.trans hβα.le)
  let Jb := fixedTotalWeightDecode (P := (1,0)) (hP := unitOccupationTotal_future) β hβ
  let J := fixedTotalWeightDecode (P := (1,0)) (hP := unitOccupationTotal_future) δ hδ.le
  have hWeights (u : RestSum) : Jb (J u) = Ja u := by
    change fixedTotalWeightDecode β hβ (fixedTotalWeightDecode δ hδ.le u) = Ja u
    rw [fixedTotalWeightDecode_add]
    have he : β+δ = α := by dsimp only [δ]; ring
    simp only [he,Ja]
  choose Ua hUa hBa using fun N =>
    exists_fixedTotalWeightEncode_clm_of_cut_bound α (hβ.trans hβα.le) ((T N).comp Ja) hBα (hα N)
  choose Ub hUb hBb using fun N =>
    exists_fixedTotalWeightEncode_clm_of_cut_bound β hβ ((T N).comp Jb) hBβ (hβ' N)
  have ha (N : ℕ) (u : RestSum) : Ja (Ua N u) = T N (Ja u) :=
    DFunLike.congr_fun (hUa N) u
  have hb (N : ℕ) (u : RestSum) : Jb (Ub N u) = T N (Jb u) :=
    DFunLike.congr_fun (hUb N) u
  have hInj := fixedTotalWeightDecode_injective (P := (1,0)) (hP := unitOccupationTotal_future) β hβ
  have hUbCut {N L : ℕ} (hNL : N ≤ L) (u : RestSum) : Ub N u = P[N] (Ub L (P[N] u)) := by
    apply hInj
    change Jb (Ub N u) = Jb (P[N] (Ub L (P[N] u)))
    rw [hb,fixedTotalWeightDecode_commutes_countCut,hb,fixedTotalWeightDecode_commutes_countCut,hT hNL]
    rfl
  have hGap (N : ℕ) (u : RestSum) : Ub N (J u) = J (Ua N u) := by
    apply hInj
    change Jb (Ub N (J u)) = Jb (J (Ua N u))
    rw [hb,hWeights,hWeights,ha]
  let V (N : ℕ) := (Ub N).comp J
  have hTail (N : ℕ) (u : RestSum) :
      ‖J u - P[N] (J u)‖ ≤ Real.exp (-δ*N) * ‖u‖ := by
    simpa only [sub_self,J] using norm_fixedTotalWeightDecode_sub_cut_decode_le hδ.le le_rfl N u
  have hCount (N : ℕ) (u : RestSum) : ‖P[N] u‖ ≤ ‖u‖ := by
    simpa only [zero_mul,Real.exp_zero,one_mul] using norm_fixedTotalWeightCut_apply_le 0 le_rfl N u
  have hDiff {N L : ℕ} (hNL : N ≤ L) :
      ‖V L - V N‖ ≤ Real.exp (-δ*N) * (Bα+Bβ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    let f := Ub L
    let g := Ua L
    let v := P[N] u
    have he : (V L - V N) u = f (J u-P[N] (J u)) + (J (g v)-P[N] (J (g v))) := by
      change f (J u)-Ub N (J u) = _
      rw [hUbCut hNL, map_sub, ← fixedTotalWeightDecode_commutes_countCut,
        show f (J v) = J (g v) from hGap L v]
      abel
    rw [he]
    calc
      _ ≤ ‖f (J u-P[N] (J u))‖ + ‖J (g v)-P[N] (J (g v))‖ := norm_add_le _ _
      _ ≤ Bβ * (Real.exp (-δ*N) * ‖u‖) + Real.exp (-δ*N) * (Bα * ‖u‖) := by
        refine add_le_add ?_ ?_
        · exact ((f.le_opNorm _).trans (mul_le_mul_of_nonneg_right (hBb L) (norm_nonneg _))).trans
            (mul_le_mul_of_nonneg_left (hTail N u) hBβ)
        · refine (hTail N (g v)).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))
          exact ((g.le_opNorm v).trans (mul_le_mul_of_nonneg_right (hBa L) (norm_nonneg v))).trans
            (mul_le_mul_of_nonneg_left (hCount N u) hBα)
      _ = _ := by ring
  have hdecay : Tendsto (fun N : ℕ => Real.exp (-δ*N) * (Bα+Bβ)) atTop (𝓝 0) := by
    have hto : Tendsto (fun N : ℕ => -δ * (N : ℝ)) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hδ)).mpr tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def,zero_mul] using (Real.tendsto_exp_atBot.comp hto).mul_const (Bα+Bβ)
  have hCauchy : CauchySeq V := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hdecay.eventually (gt_mem_nhds hε))
    exact ⟨N, fun L hL => by rw [dist_eq_norm]; exact (hDiff hL).trans_lt (hN N le_rfl)⟩
  obtain ⟨W,hW⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨V,W,fun N => ContinuousLinearMap.ext (fun u => ?_),fun N => ?_,hW⟩
  · change Jb (Ub N (J u)) = T N (Ja u)
    rw [hb,hWeights]
  · have hlim := (hW.sub tendsto_const_nhds (b := V N)).norm
    rw [norm_sub_rev]
    exact le_of_tendsto hlim (eventually_atTop.mpr ⟨N,fun L hL => hDiff hL⟩)

/-- The literal ordinary generator cutoff jets converge on the common
rest Hilbert space in operator norm between distinct exponential
occupation weights. The physical mass ceilings are shared by all
orders, both weights and every choice of physical constants. -/
theorem exists_fixedTotalRestOrdinary_weightedJet_normLimit (A : CollisionData)
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ order : ℕ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ (A' : CollisionData), A'.χ = A.χ → (∀ d, A'.R d ≤ R d) →
      ∀ (c : Constants) (S : Set ℕ) (x α β : ℝ) (hβ : 0 ≤ β) (hβα : β < α),
        let price (b : ℝ) := ∑' d, (if order ≤ d then 1 else C) *
          ordinaryDegreeBudget (c.vertex * Real.exp (logMassOfLogCollision c x)) b S d
        ∃ (T V : ℕ → RestSum →L[ℂ] RestSum) (W : RestSum →L[ℂ] RestSum),
          (∀ N (u v : RestSum), ⟪v,T N u⟫_ℂ =
            fixedTotalRestOrdinaryFiniteLogJet A' c S N order u v x) ∧
          (∀ N, (fixedTotalWeightDecode β hβ).comp (V N) =
            (T N).comp (fixedTotalWeightDecode α (hβ.trans hβα.le))) ∧
          (∀ N, ‖V N-W‖ ≤ Real.exp (-(α-β)*N) * (price α+price β)) ∧
          Tendsto V atTop (𝓝 W) := by
  obtain ⟨R,hRa,hRp,hRc,hJet⟩ := exists_fixedTotalRestOrdinary_weightedJet_operators A
    (fun d => min (cap d) (Real.exp (-2))) (fun d => lt_min (hcap d) (Real.exp_pos _))
  refine ⟨R,hRa,hRp,fun d => (hRc d).trans (min_le_left _ _),?_⟩
  intro order
  obtain ⟨C,hC,hBound⟩ := hJet order
  refine ⟨C,hC,?_⟩
  intro A' hχ hA' c S x α β hβ hβα price
  choose T hT hWeight using hBound A' hχ hA' c S x
  have hCut {N L : ℕ} (hNL : N ≤ L) : T N = P[N].comp ((T L).comp P[N]) :=
    fixedTotalRestOrdinaryFiniteLogJet_operator_cut A' c S
      (fun d => ((hA' d).trans (hRc d)).trans (min_le_right _ _))
      hNL order x _ _ (hT N) (hT L)
  have hPrice (b : ℝ) : 0 ≤ price b := by
    refine tsum_nonneg fun d => mul_nonneg ?_ (ordinaryDegreeBudget_nonneg
      (mul_nonneg (vertex_pos c).le (Real.exp_nonneg _)) b S d)
    split <;> linarith
  obtain ⟨V,W,hV,hErr,hConv⟩ := exists_fixedTotal_countCut_weighted_normLimit hβ hβα T
    hCut (hPrice α) (hPrice β) (fun N M => hWeight N α (hβ.trans hβα.le) M)
    (fun N M => hWeight N β hβ M)
  exact ⟨T,V,W,hT,hV,hErr,hConv⟩

end QG.Scalar.Scattering
