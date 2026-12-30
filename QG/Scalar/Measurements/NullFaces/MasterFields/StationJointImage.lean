import QG.Scalar.Measurements.Stations.Optics.StationRankBoxes

/-! A compact set of joint optical coordinates for all cuts in the marked interval. -/

noncomputable section

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open private rimStrengthToAmplitude from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm

set_option autoImplicit false

/-- All closed cones in the cut interval have joint coordinates in one compact subset of the prescribed open set. -/
theorem StationLowDomain.jointImage {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {τ a : ℝ} (D : StationLowDomain e χ τ a) (ha : 0 < a)
    {Ω : Set ((Param × ℝ) × QuotientPoint)} (ho : IsOpen Ω)
    (h₀ : (((0,a),0),0,0) ∈ Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      let p₀ : Param := (Real.pi*c.G*η^2,a)
      ∃ T : Set ((Param × ℝ) × QuotientPoint), IsCompact T ∧ T ⊆ Ω ∧
        (∀ w ∈ T, w.1.1.1 ≠ 0) ∧
        ∀ d ∈ Icc b (2*b), d ∈ Ioo 0 δ → ∀ θ ∈ closedBall p₀ r,
          let y := rimStrengthToAmplitude c θ
          y ∈ ball ((0,a) : Param) δ ∧ 0 < y.1 ∧
          ∀ p : QuotientPoint, 0 ≤ p.1 → p.1+p.2 ≤ d → 0 ≤ p.2 →
            ((y,D.K (y,d)),D.bondi θ d p) ∈ T := by
  let o : (Param × ℝ) × QuotientPoint := (((0,a),0),0,0)
  let F (w : (Param × ℝ) × QuotientPoint) : (Param × ℝ) × QuotientPoint :=
    let k := D.K w.1
    ((w.1.1,k), D.K (w.1.1,w.2.1+w.2.2)-k, D.R (w.1.1,w.2))
  have hCut : ContinuousAt (fun w : (Param × ℝ) × QuotientPoint => D.K w.1) o :=
    D.clock.continuousAt.comp_of_eq continuousAt_fst rfl
  have hSum : ContinuousAt
      (fun w : (Param × ℝ) × QuotientPoint => D.K (w.1.1,w.2.1+w.2.2)) o :=
    D.clock.continuousAt.comp_of_eq
      (continuousAt_fst.fst.prodMk (continuousAt_snd.fst.add continuousAt_snd.snd))
      (by simp [o])
  have hRad : ContinuousAt
      (fun w : (Param × ℝ) × QuotientPoint => D.R (w.1.1,w.2)) o :=
    D.radius.continuousAt.comp_of_eq (continuousAt_fst.fst.prodMk continuousAt_snd) rfl
  have hF : ContinuousAt F o :=
    (continuousAt_fst.fst.prodMk hCut).prodMk ((hSum.sub hCut).prodMk hRad)
  have hF₀ : F o = o := by simp [F,o,D.clock_zero,D.radius_zero]
  obtain ⟨ε,hε,hεΩ⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (show o ∈ Ω from h₀))
  have hNear : ∀ᶠ w in 𝓝 o, F w ∈ ball o (ε/2) :=
    (hF₀ ▸ hF.tendsto).eventually (ball_mem_nhds _ (half_pos hε))
  obtain ⟨s,hs,hSmall⟩ := Metric.mem_nhds_iff.mp hNear
  let Y := rimStrengthToAmplitude c
  have hY : Continuous Y := by unfold Y rimStrengthToAmplitude; fun_prop
  have hY₀ : Y (0,a) = (0,a) := by simp [Y,rimStrengthToAmplitude]
  have hYlim : Tendsto Y (𝓝[{q : Param | 0 < q.1}] (0,a)) (𝓝 (0,a)) :=
    (hY₀ ▸ (hY.continuousAt (x := ((0,a) : Param))).tendsto).mono_left nhdsWithin_le_nhds
  have hPrior : ∀ᶠ θ in 𝓝[{q : Param | 0 < q.1}] (0,a),
      0 < θ.1 ∧ Y θ ∈ ball ((0,a) : Param) (min δ s) := by
    filter_upwards [self_mem_nhdsWithin,hYlim.eventually (ball_mem_nhds _ (lt_min hδ hs))]
      with θ hp hy
    exact ⟨hp,hy⟩
  filter_upwards [Ioo_mem_nhdsGT (half_pos hs)] with b hb
  filter_upwards [eventually_prescribed_closedBall c ha hPrior] with η hη
  obtain ⟨ρ,hρ,_,_,hρsub⟩ := hη
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
  intro p₀
  let C := Y '' closedBall p₀ r
  let T := closedBall o (ε/2) ∩ (fun w : (Param × ℝ) × QuotientPoint => w.1.1) ⁻¹' C
  have hC : IsCompact C := (isCompact_closedBall _ _).image hY
  have hθ (θ : Param) (hm : θ ∈ closedBall p₀ r) :
      0 < θ.1 ∧ Y θ ∈ ball ((0,a) : Param) (min δ s) :=
    hρsub θ (closedBall_subset_closedBall hr.2.le hm)
  have hPositive (θ : Param) (hm : θ ∈ closedBall p₀ r) : 0 < (Y θ).1 :=
    Real.sqrt_pos.2 (div_pos (hθ θ hm).1 (mul_pos Real.pi_pos c.gravity))
  refine ⟨T,(isCompact_closedBall _ _).inter_right (hC.isClosed.preimage continuous_fst.fst),
    fun _ hw => hεΩ (closedBall_subset_ball (half_lt_self hε) hw.1),?_,?_⟩
  · intro w hw
    obtain ⟨θ,hm,he⟩ : w.1.1 ∈ C := hw.2
    rw [← he]
    exact (hPositive θ hm).ne'
  · intro d hd _ θ hm y
    have hy := (hθ θ hm).2
    refine ⟨ball_subset_ball (min_le_left _ _) hy,hPositive θ hm,?_⟩
    intro p hp₁ hp hp₂
    have hd₀ : 0 < d := hb.1.trans_le hd.1
    have hds : d < s := hd.2.trans_lt (by linarith only [hb.2])
    have hpSum : p.1+p.2 < s := hp.trans_lt hds
    have hInput : ((y,d),p) ∈ ball o s := by
      change ((y,d),p) ∈ ball (((0,a),0),(0,0)) s
      rw [← ball_prod_same (((0,a) : Param),(0:ℝ)) ((0,0) : QuotientPoint) s,
        ← ball_prod_same ((0,a) : Param) (0:ℝ) s, ← ball_prod_same (0:ℝ) (0:ℝ) s]
      refine ⟨⟨ball_subset_ball (min_le_right _ _) hy,?_⟩,?_,?_⟩
      · rw [Real.ball_eq_Ioo,zero_sub,zero_add]
        exact ⟨(neg_lt_zero.mpr hs).trans hd₀,hds⟩
      · rw [Real.ball_eq_Ioo,zero_sub,zero_add]
        exact ⟨(neg_lt_zero.mpr hs).trans_le hp₁,(le_add_of_nonneg_right hp₂).trans_lt hpSum⟩
      · rw [Real.ball_eq_Ioo,zero_sub,zero_add]
        exact ⟨(neg_lt_zero.mpr hs).trans_le hp₂,(le_add_of_nonneg_left hp₁).trans_lt hpSum⟩
    exact ⟨ball_subset_closedBall (hSmall hInput),⟨θ,hm,rfl⟩⟩

end QG.Scalar.Measurements.Stations
