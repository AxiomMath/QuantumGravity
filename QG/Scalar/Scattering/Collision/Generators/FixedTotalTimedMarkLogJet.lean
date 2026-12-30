import QG.Scalar.Scattering.Collision.Generators.FixedTotalTimedMarkCompression
import QG.Scalar.Scattering.Collision.Generators.TimedDuhamelJetWeight
import QG.Scalar.Scattering.Collision.Mixed.WeightedPhysicalExitAllOrders
import QG.Scalar.Scattering.Collision.Mixed.ExactDressedPhysicalExitLogJetBounds

/-! The exact finite jets of both signed marks on one low-mass chart. -/

noncomputable section
open Filter Set NormedSpace
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition Spectral

open private iteratedDeriv_eq_prescribed from QG.Scalar.Scattering.Collision.Mixed.ExactDressedPhysicalExitLogJetBounds
open private norm_le_of_inner_bound norm_taylor_sub_le
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryJetLimitDerivative

local notation "H₀" => fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future
local notation "RestSum" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future
local notation "Op₀" => Op H₀

private theorem norm_fixedTotalWickCutToRest_le {P : Four} (hP : P ∈ futureCone)
    (T : Op (fixedTotalOccupationSumHilbert P hP)) : ‖fixedTotalWickCutToRest P hP T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  let e := fixedTotalOccupationSumUnitary P hP
  change ‖e.symm (T (e u))‖ ≤ ‖T‖ * ‖u‖
  rw [e.symm.norm_map, ← e.norm_map u]
  exact T.le_opNorm (e u)

private theorem fixedTotalWeightDecode_apply_weightCut (b : ℝ) (hb : 0 ≤ b) (N : ℕ)
    (u : RestSum) :
    fixedTotalWeightDecode b hb (fixedTotalWeightCut b hb N u) = fixedTotalOccupationCut N u := by
  ext n
  rw [fixedTotalWeightDecode_apply,fixedTotalWeightCut_apply,fixedTotalOccupationCut_apply]
  split_ifs
  · rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add,
      show -b * (n : ℝ) + b*n = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_smul]
  · exact smul_zero _

private theorem fixedTotal_timedMark_toRest_price {P : Four} (hP : P ∈ futureCone)
    (M : BlockLaw) (N : ℕ) (T : Op (fixedTotalOccupationSumHilbert P hP))
    (hT : ∀ (u v : FixedTotalOccupationSum P hP), ⟪v,T u⟫_ℂ = fixedTotalLiftElement M P N
      (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v))
    {a b q L : ℝ} (hb : 0 ≤ b) (hba : b < a) (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (hW : ‖(fixedTotalWeightCut b hb N).comp
        (T.comp (fixedTotalWeightDecode a (hb.trans hba.le)))‖ ≤ L) :
    FixedTotalTimedJetWeightBound a b (hb.trans hba.le) hb
      ((q : ℂ) • fixedTotalWickCutToRest P hP T) L := by
  let e := fixedTotalOccupationSumUnitary P hP
  let ha := hb.trans hba.le
  let Y := fixedTotalWickCutToRest P hP T
  let V := (fixedTotalWeightCut b hb N : Op₀).comp (Y.comp (fixedTotalWeightDecode a ha))
  let W := (fixedTotalWeightCut b hb N).comp (T.comp (fixedTotalWeightDecode a ha))
  have hV : V = fixedTotalWickCutToRest P hP W := by
    apply ContinuousLinearMap.ext
    intro u
    apply e.injective
    change e (fixedTotalWeightCut b hb N (e.symm (T (e (fixedTotalWeightDecode a ha u))))) =
      e (e.symm (fixedTotalWeightCut b hb N (T (fixedTotalWeightDecode a ha (e u)))))
    rw [← fixedTotalWeightCut_sumUnitary, e.apply_symm_apply, e.apply_symm_apply,
      fixedTotalWeightDecode_sumUnitary]
  refine ⟨(q : ℂ) • V, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro u
    change fixedTotalWeightDecode b hb ((q : ℂ) •
      fixedTotalWeightCut b hb N (Y (fixedTotalWeightDecode a ha u))) =
      (q : ℂ) • Y (fixedTotalWeightDecode a ha u)
    rw [map_smul, fixedTotalWeightDecode_apply_weightCut,
      fixedTotalWickCutToRest_supported M N T hT]
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hq]
    exact (mul_le_of_le_one_left (norm_nonneg _) hq₁).trans
      ((hV ▸ norm_fixedTotalWickCutToRest_le hP W).trans hW)

private theorem hasDerivAt_markedCut_of_pairings
    (S : Set ℝ) (hS : IsOpen S) (F G H : ℝ → Op₀) (J K L : RestSum → RestSum → ℝ → ℂ)
    (hF : ∀ y ∈ S, ∀ u v, ⟪v,F y u⟫_ℂ = J u v y)
    (hG : ∀ y ∈ S, ∀ u v, ⟪v,G y u⟫_ℂ = K u v y)
    (hH : ∀ y ∈ S, ∀ u v, ⟪v,H y u⟫_ℂ = L u v y)
    (hJ : ∀ u v y, HasDerivAt (J u v) (K u v y) y)
    (hK : ∀ u v y, HasDerivAt (K u v) (L u v y) y)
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
    have h := norm_taylor_sub_le (hJ u v) (hK u v)
      (mul_nonneg (mul_nonneg hB (norm_nonneg u)) (norm_nonneg v))
      (x := x) (y := y) (fun z hz => by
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

private theorem exists_fixedTotal_timedMarkLogJets
    (c : Constants) (S : Set ℝ) (hS : IsOpen S) (M : ℕ → BlockLaw)
    (hm : ∀ k, FixedTotalMarkedSupport (M k)) (hs : ∀ k, SymmetricBlocks (M k))
    (K : ℕ → ℝ) (hK : ∀ k, 0 ≤ K k)
    (hRow : ∀ k x, x ∈ S →
      let P : Four := (Real.exp (logMassOfLogCollision c x),0)
      let hP : P ∈ futureCone := by simpa [P, futureCone] using Real.exp_pos (logMassOfLogCollision c x)
      FixedTotalTimedMarkRowBound (M k) P hP (K k))
    (J : ℕ → ℕ → RestSum → RestSum → ℝ → ℂ)
    (hJ : ∀ N k u v x, HasDerivAt (J N k u v) (J N (k+1) u v x) x)
    (hPair : ∀ N k u v x,
      let P : Four := (Real.exp (logMassOfLogCollision c x),0)
      let hP : P ∈ futureCone := by simpa [P, futureCone] using Real.exp_pos (logMassOfLogCollision c x)
      J N k u v x = ((1/2 : ℝ)^k) • fixedTotalLiftElement (M k) P N
        (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP u))
        (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP v))) :
    ∃ (T : ℕ → ℕ → ℝ → Op₀) (C : ℕ → ℝ),
      (∀ k, 0 ≤ C k) ∧
      (∀ N k x, x ∈ S → ∀ u v : RestSum, ⟪v,T N k x u⟫_ℂ = J N k u v x) ∧
      (∀ N k x, x ∈ S → HasDerivAt (T N k) (T N (k+1) x) x) ∧
      (∀ N j : ℕ, ContDiffOn ℝ j (T N 0) S) ∧
      ∀ N k x, x ∈ S → ∀ {a b : ℝ} (hb : 0 ≤ b) (hba : b < a), a ≤ 2 →
        ∀ η : ℝ, 0 < η → η ≤ a-b →
          FixedTotalTimedJetWeightBound a b (hb.trans hba.le) hb (T N k x) (C k * (2+η⁻¹)) := by
  let C (k : ℕ) := 3 * (2*K k+1) * Real.exp 2
  have hC (k : ℕ) : 0 ≤ C k := by unfold C; positivity [hK k]
  have hData (k : ℕ) (x : ℝ) (hx : x ∈ S) :
      ∃ T : ℕ → Op₀,
        (∀ N (u v : RestSum), ⟪v,T N u⟫_ℂ = J N k u v x) ∧
        (∀ N, ‖T N‖ ≤ (2*K k+1)*((N : ℝ)+1)) ∧
        ∀ N {a b : ℝ} (hb : 0 ≤ b) (hba : b < a), a ≤ 2 →
          ∀ η : ℝ, 0 < η → η ≤ a-b →
            FixedTotalTimedJetWeightBound a b (hb.trans hba.le) hb (T N) (C k * (2+η⁻¹)) := by
    let P : Four := (Real.exp (logMassOfLogCollision c x),0)
    have hP : P ∈ futureCone := by simpa [P,futureCone] using Real.exp_pos (logMassOfLogCollision c x)
    obtain ⟨T,hT,hN,hW⟩ := exists_fixedTotal_timedMark_compressions (M k) (hm k) (hs k) hP
      (hK k) (hRow k x hx)
    let q : ℝ := (1/2)^k
    have hq : 0 ≤ q := by unfold q; positivity
    have hq₁ : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    refine ⟨fun N => (q : ℂ) • fixedTotalWickCutToRest P hP (T N), ?_, ?_, ?_⟩
    · intro N u v
      rw [smul_apply, inner_smul_right,
        fixedTotalWickCutToRest_pairing (M k) N (T N) (hT N), hPair]
      rfl
    · intro N
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hq]
      exact (mul_le_of_le_one_left (norm_nonneg _) hq₁).trans
        ((norm_fixedTotalWickCutToRest_le hP (T N)).trans (hN N))
    · intro N a b hb hba ha η hη hηab
      apply fixedTotal_timedMark_toRest_price hP (M k) N (T N) (hT N) hb hba hq hq₁
      refine (hW hb hba N).trans ?_
      have hK' : 0 ≤ 2*K k+1 := by positivity [hK k]
      have hInv : (a-b)⁻¹ ≤ η⁻¹ := inv_anti₀ hη hηab
      have hExp : Real.exp b ≤ Real.exp 2 := Real.exp_monotone (hba.le.trans ha)
      have hab : 0 ≤ (a-b)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hba.le)
      unfold C
      gcongr
  choose U hU hUn hUw using hData
  classical
  let T (N k : ℕ) (x : ℝ) := if hx : x ∈ S then U k x hx N else 0
  have hT (N k : ℕ) (x : ℝ) (hx : x ∈ S) (u v : RestSum) : ⟪v,T N k x u⟫_ℂ = J N k u v x := by
    simpa only [T,dite_eq_left hx] using hU k x hx N u v
  have hD (N k : ℕ) (x : ℝ) (hx : x ∈ S) : HasDerivAt (T N k) (T N (k+1) x) x := by
    apply hasDerivAt_markedCut_of_pairings S hS (T N k) (T N (k+1)) (T N (k+2))
      (J N k) (J N (k+1)) (J N (k+2)) (hT N k) (hT N (k+1)) (hT N (k+2))
      (hJ N k) (hJ N (k+1)) hx (B := (2*K (k+2)+1)*((N : ℝ)+1)) (by positivity [hK (k+2)])
    intro y hy
    simpa only [T,dite_eq_left hy] using hUn (k+2) y hy N
  refine ⟨T,C,hC,hT,hD,?_,?_⟩
  · intro N j
    exact contDiffOn_of_prescribed_logJets hS (T N) j
      (fun k _ x hx => (hD N k x hx).continuousAt.continuousWithinAt) (fun k _ => hD N k)
  · intro N k x hx a b hb hba ha η hη hgap
    simpa only [T,dite_eq_left hx] using hUw k x hx N hb hba ha η hη hgap

/-- Both signed marks retain the literal finite Wick coefficients and all
their logarithmic derivatives on one positive mass cap. The prices are
uniform in the cutoff, mass and admitted occupation weights. -/
theorem exists_fixedTotal_timedMarkedFiniteLogJets_fixedCap (A : CollisionData) (c : Constants)
    (hOriginal : A.ratio = ratio) (hAdded : A.Rs ≤ 1/2) :
    let δ := min 1 (min c.mass (1/c.vertex)) / 2
    ∃ (TOriginal TAdded : ℕ → ℕ → ℝ → Op₀) (COriginal CAdded : ℕ → ℝ),
      (∀ k, 0 ≤ COriginal k ∧ 0 ≤ CAdded k) ∧
      ∀ N k x, Real.exp (logMassOfLogCollision c x) ≤ δ →
        (∀ u v : RestSum,
          ⟪v,TOriginal N k x u⟫_ℂ = fixedTotalOriginalMarkFiniteLogJet A c N k u v x ∧
          ⟪v,TAdded N k x u⟫_ℂ = fixedTotalAddedMarkFiniteLogJet A c N k u v x) ∧
        HasDerivAt (TOriginal N k) (TOriginal N (k+1) x) x ∧
        HasDerivAt (TAdded N k) (TAdded N (k+1) x) x ∧
        iteratedDeriv k (TOriginal N 0) x = TOriginal N k x ∧
        iteratedDeriv k (TAdded N 0) x = TAdded N k x ∧
        (∀ j : ℕ, ContDiffAt ℝ j (TOriginal N 0) x ∧ ContDiffAt ℝ j (TAdded N 0) x) ∧
        ∀ {a b : ℝ} (hb : 0 ≤ b) (hba : b < a), a ≤ 2 → ∀ η : ℝ, 0 < η → η ≤ a-b →
          FixedTotalTimedJetWeightBound a b (hb.trans hba.le) hb (TOriginal N k x)
            (COriginal k * (2+η⁻¹)) ∧
          FixedTotalTimedJetWeightBound a b (hb.trans hba.le) hb (TAdded N k x)
            (CAdded k * (2+η⁻¹)) := by
  let d := min 1 (min c.mass (1/c.vertex))
  have hd : 0 < d := lt_min zero_lt_one (lt_min (planck_pos c) (one_div_pos.mpr (vertex_pos c)))
  let S : Set ℝ := {x | Real.exp (logMassOfLogCollision c x) < d}
  have hMass : Continuous fun x => Real.exp (logMassOfLogCollision c x) := by
    unfold logMassOfLogCollision
    fun_prop
  have hS : IsOpen S := isOpen_lt hMass continuous_const
  choose K₀ hK₀ hRow₀ using fun k => exists_fixedTotalOriginalMark_timedRowBound A c k hOriginal
  choose K₁ hK₁ hRow₁ using fun k => exists_fixedTotalAddedMark_timedRowBound A c k hAdded
  have hd₀ : d ≤ c.mass := (min_le_right _ _).trans (min_le_left _ _)
  have hd₁ : d ≤ 1/c.vertex := (min_le_right _ _).trans (min_le_right _ _)
  have hd₂ : d ≤ 1 := min_le_left _ _
  obtain ⟨T₀,C₀,hC₀,hT₀,hD₀,hs₀,hw₀⟩ := exists_fixedTotal_timedMarkLogJets c S hS
    (originalMarkRelativeLogBlock A c) (originalMarkRelativeLogBlock_support A c)
    (symmetric_originalMarkRelativeLogBlock A c) K₀ hK₀
    (fun k _ hx => hRow₀ k _ (hx.le.trans hd₀) (hx.le.trans hd₂))
    (fixedTotalOriginalMarkFiniteLogJet A c) (hasDerivAt_fixedTotalOriginalMarkFiniteLogJet A c hOriginal)
    (fixedTotalOriginalMarkFiniteLogJet_eq A c hOriginal)
  obtain ⟨T₁,C₁,hC₁,hT₁,hD₁,hs₁,hw₁⟩ := exists_fixedTotal_timedMarkLogJets c S hS
    (addedMarkRelativeLogBlock A c) (addedMarkRelativeLogBlock_support A c)
    (symmetric_addedMarkRelativeLogBlock A c) K₁ hK₁
    (fun k _ hx => hRow₁ k _ (hx.le.trans hd₁) (hx.le.trans hd₂))
    (fixedTotalAddedMarkFiniteLogJet A c) (hasDerivAt_fixedTotalAddedMarkFiniteLogJet A c hAdded)
    (fixedTotalAddedMarkFiniteLogJet_eq A c hAdded)
  refine ⟨T₀,T₁,C₀,C₁,fun k => ⟨hC₀ k,hC₁ k⟩,?_⟩
  intro N k x hx
  have hxS : x ∈ S := hx.trans_lt (by linarith)
  refine ⟨fun u v => ⟨hT₀ N k x hxS u v,hT₁ N k x hxS u v⟩,
    hD₀ N k x hxS,hD₁ N k x hxS,
    iteratedDeriv_eq_prescribed hS (T₀ N) k (fun i _ => hD₀ N i) k le_rfl x hxS,
    iteratedDeriv_eq_prescribed hS (T₁ N) k (fun i _ => hD₁ N i) k le_rfl x hxS,
    fun j => ⟨?_,?_⟩,?_⟩
  · exact (hs₀ N j x hxS).contDiffAt (hS.mem_nhds hxS)
  · exact (hs₁ N j x hxS).contDiffAt (hS.mem_nhds hxS)
  · intro a b hb hba ha η hη hgap
    exact ⟨hw₀ N k x hxS hb hba ha η hη hgap,hw₁ N k x hxS hb hba ha η hη hgap⟩

theorem exists_fixedTotal_timedMarkedFiniteLogJets (A : CollisionData) (c : Constants)
    (hOriginal : A.ratio = ratio) (hAdded : A.Rs ≤ 1/2) :
    ∃ δ > (0 : ℝ), ∃ (TOriginal TAdded : ℕ → ℕ → ℝ → Op₀) (COriginal CAdded : ℕ → ℝ),
      (∀ k, 0 ≤ COriginal k ∧ 0 ≤ CAdded k) ∧
      ∀ N k x, Real.exp (logMassOfLogCollision c x) ≤ δ →
        (∀ u v : RestSum,
          ⟪v,TOriginal N k x u⟫_ℂ = fixedTotalOriginalMarkFiniteLogJet A c N k u v x ∧
          ⟪v,TAdded N k x u⟫_ℂ = fixedTotalAddedMarkFiniteLogJet A c N k u v x) ∧
        HasDerivAt (TOriginal N k) (TOriginal N (k+1) x) x ∧
        HasDerivAt (TAdded N k) (TAdded N (k+1) x) x ∧
        iteratedDeriv k (TOriginal N 0) x = TOriginal N k x ∧
        iteratedDeriv k (TAdded N 0) x = TAdded N k x ∧
        (∀ j : ℕ, ContDiffAt ℝ j (TOriginal N 0) x ∧ ContDiffAt ℝ j (TAdded N 0) x) ∧
        ∀ {a b : ℝ} (hb : 0 ≤ b) (hba : b < a), a ≤ 2 → ∀ η : ℝ, 0 < η → η ≤ a-b →
          FixedTotalTimedJetWeightBound a b (hb.trans hba.le) hb (TOriginal N k x)
            (COriginal k * (2+η⁻¹)) ∧
          FixedTotalTimedJetWeightBound a b (hb.trans hba.le) hb (TAdded N k x)
            (CAdded k * (2+η⁻¹)) := by
  have hδ : 0 < min 1 (min c.mass (1/c.vertex)) / 2 :=
    half_pos (lt_min zero_lt_one (lt_min (planck_pos c) (one_div_pos.mpr (vertex_pos c))))
  exact ⟨_,hδ,exists_fixedTotal_timedMarkedFiniteLogJets_fixedCap A c hOriginal hAdded⟩

end QG.Scalar.Scattering
