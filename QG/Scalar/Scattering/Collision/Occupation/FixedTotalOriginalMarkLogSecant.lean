import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOriginalMarkLogCount
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOriginalMarkLogLift
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryJetLimitDerivative

/-! Weighted operator secants for the exact finite-count original-mark entries. -/

noncomputable section
open Filter Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition Spectral BoundedInteraction

open private cut cut_apply from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationEvolution
open private markedWickTerm from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedWick
open private inner_fixedTotalWeightCut_swap from QG.Scalar.Scattering.Collision.Occupation.FixedTotalWeightedOrdinary
open private norm_fixedTotalWeightDecode_sub_cut_decode_le
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationWeightLimit
open private norm_le_of_inner_bound norm_taylor_sub_le
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryJetLimitDerivative

local notation "RestSum" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future
local notation "P[" N "]" => fixedTotalWeightCut (P := (1,0)) (hP := unitOccupationTotal_future) 0 le_rfl N
private local instance : NormedSpace ℝ (RestSum →L[ℂ] RestSum) := NormedSpace.restrictScalars ℝ ℂ _
private local instance : ContinuousSMul ℝ (RestSum →L[ℂ] RestSum) :=
  ⟨show Continuous (fun p : ℝ × (RestSum →L[ℂ] RestSum) => (p.1 : ℂ) • p.2) from
    (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd⟩

private theorem fixedTotalOriginalMarkFiniteLogJet_cut_zero
    (A : CollisionData) (c : Constants) (N order : ℕ) (u v : RestSum) (x : ℝ) :
    fixedTotalOriginalMarkFiniteLogJet A c N order (P[N] u) (P[N] v) x =
      fixedTotalOriginalMarkFiniteLogJet A c N order u v x := by
  unfold fixedTotalOriginalMarkFiniteLogJet
  refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun a ha =>
    Finset.sum_congr rfl fun b hb => ?_
  have hn' := Finset.mem_range.mp hn
  have ha' := Finset.mem_range.mp ha
  have hb' := Finset.mem_range.mp hb
  unfold fixedTotalOriginalMarkLiftLogJet
  have hforward (s t : RestSum) (h₀ : 0+n ≤ N) (h₁ : 1+n ≤ N) :
      fixedTotalOriginalMarkForwardLogJet A c n order (P[N] s) (P[N] t) x =
        fixedTotalOriginalMarkForwardLogJet A c n order s t x := by
    simp only [fixedTotalOriginalMarkForwardLogJet, fixedTotalOriginalMarkWickLogJet, markedWickTerm,
      fixedTotalOccupationSumWave, fixedTotalWeightCut_apply, ite_eq_left h₀, ite_eq_left h₁,
      zero_mul, Real.exp_zero, Complex.ofReal_one, one_smul]
  split_ifs with hf hr
  · obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp hf
    exact hforward u v (by omega) (by omega)
  · obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp hr
    rw [hforward v u (by omega) (by omega)]
  · rfl

private theorem cauchySeq_fixedTotalOriginalMark_weightedCompression
    {P : Four} {hP : P ∈ futureCone}
    (F : FiniteCount.Action (fixedTotalOccupationSumHilbert P hP))
    (hCore : ∀ N (u : FixedTotalOccupationSum P hP), u ∈ F.core N ↔ ∀ n > N, u n = 0)
    {α γ β K : ℝ} (hβ : 0 ≤ β) (hβγ : β < γ) (hγα : γ < α) (hK : 0 ≤ K)
    (hBound : ∀ N, ‖(fixedTotalWeightCut β hβ N).comp
      ((F.compression N).comp (fixedTotalWeightDecode γ (hβ.trans hβγ.le)))‖ ≤ K) :
    CauchySeq (fun N => (fixedTotalWeightCut β hβ N).comp
      ((F.compression N).comp (fixedTotalWeightDecode α (hβ.trans (hβγ.trans hγα).le)))) := by
  let E := FixedTotalOccupationSum P hP
  let hγ := hβ.trans hβγ.le
  let η := α-γ
  have hη : 0 < η := sub_pos.mpr hγα
  let J := fixedTotalWeightDecode (P := P) (hP := hP) η hη.le
  let Q (n : ℕ) := fixedTotalWeightCut (P := P) (hP := hP) 0 le_rfl n
  let V (N : ℕ) := (fixedTotalWeightCut β hβ N).comp
    ((F.compression N).comp (fixedTotalWeightDecode γ hγ))
  let T (N : ℕ) := (fixedTotalWeightCut β hβ N).comp
    ((F.compression N).comp (fixedTotalWeightDecode α (hγ.trans hγα.le)))
  have hFactor (N : ℕ) (u : E) : T N u = V N (J u) := by
    change fixedTotalWeightCut β hβ N
      (F.compression N (fixedTotalWeightDecode α _ u)) =
        fixedTotalWeightCut β hβ N (F.compression N (fixedTotalWeightDecode γ hγ (J u)))
    unfold J
    rw [fixedTotalWeightDecode_add]
    simp only [show γ+η = α by dsimp [η]; ring]
  have hStable {N n : ℕ} (hn : n+1 ≤ N) (u : E) :
      V N (Q n u) = V (n+1) (Q n u) := by
    let v := fixedTotalWeightDecode γ hγ (Q n u)
    have hv : v ∈ F.core n := (hCore n _).mpr (fun j hj => by
      simp only [v, Q, fixedTotalWeightDecode_apply, fixedTotalWeightCut_apply,
        ite_eq_right (not_le.mpr hj), smul_zero])
    have hw := (hCore (n+1) _).mp (F.propagate le_rfl hv)
    change fixedTotalWeightCut β hβ N (F.compression N v) =
      fixedTotalWeightCut β hβ (n+1) (F.compression (n+1) v)
    rw [F.consistent hn hv]
    ext j
    simp only [fixedTotalWeightCut_apply]
    by_cases hj : j ≤ n+1
    · simp only [ite_eq_left hj, ite_eq_left (hj.trans hn)]
    · simp only [hw j (lt_of_not_ge hj), ite_eq_right hj, smul_zero, ite_self]
  have hTail (n : ℕ) (u : E) : ‖J u - Q n (J u)‖ ≤ Real.exp (-η*n) * ‖u‖ := by
    simpa only [J,Q,sub_self] using norm_fixedTotalWeightDecode_sub_cut_decode_le hη.le le_rfl n u
  have hDiff (n N M : ℕ) (hN : n+1 ≤ N) (hM : n+1 ≤ M) :
      ‖T N - T M‖ ≤ 2*K*Real.exp (-η*n) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    have he : (T N - T M) u = V N (J u - Q n (J u)) - V M (J u - Q n (J u)) := by
      rw [sub_apply, hFactor, hFactor, map_sub, map_sub, hStable hN, hStable hM]
      abel
    rw [he]
    calc
      _ ≤ ‖V N (J u - Q n (J u))‖ + ‖V M (J u - Q n (J u))‖ := norm_sub_le _ _
      _ ≤ K * (Real.exp (-η*n) * ‖u‖) + K * (Real.exp (-η*n) * ‖u‖) :=
        add_le_add ((V N).le_of_opNorm_le (hBound N) _ |>.trans
          (mul_le_mul_of_nonneg_left (hTail n u) hK))
          ((V M).le_of_opNorm_le (hBound M) _ |>.trans
            (mul_le_mul_of_nonneg_left (hTail n u) hK))
      _ = _ := by ring
  have hDecay : Tendsto (fun n : ℕ => 2*K*Real.exp (-η*n)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hη)).mpr tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def, mul_zero] using h.const_mul (2*K)
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hDecay.eventually (gt_mem_nhds hε))
  exact ⟨n+1, fun N hN M hM => by
    rw [dist_eq_norm]
    exact (hDiff n N M hN hM).trans_lt (hn n le_rfl)⟩

/-- The strict weighted price for the exact finite-count matrices includes
the conversion from relative logarithmic dilation to the collision parameter. -/
theorem exists_fixedTotalOriginalMark_weightedFiniteLogJet (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) (order : ℕ) :
    ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ b : ℕ, ∀ x : ℝ,
      let m := Real.exp (logMassOfLogCollision c x)
      m ≤ δ → ∀ (α β : ℝ) (hβ : 0 ≤ β) (hgap : β < α),
        ∃ T : ℕ → RestSum →L[ℂ] RestSum,
          (∀ N (u v : RestSum), ⟪v,T N u⟫_ℂ = fixedTotalOriginalMarkFiniteLogJet A c N order
            (fixedTotalWeightDecode α (hβ.trans hgap.le) u) (fixedTotalWeightCut β hβ N v) x) ∧
          (∀ N, ‖T N‖ ≤
            3 * (C * m^3 * (1 + |Real.log m|)^b) * Real.exp β * (2 + (α-β)⁻¹)) ∧
          ∃ W : RestSum →L[ℂ] RestSum, Tendsto T atTop (𝓝 W) ∧
            ‖W‖ ≤ 3 * (C * m^3 * (1 + |Real.log m|)^b) * Real.exp β * (2 + (α-β)⁻¹) := by
  obtain ⟨δ,hδ,C,hC,b,hRaw⟩ := exists_fixedTotalOriginalMarkLog_cut_weighted_with_core A c order hA
  refine ⟨δ,hδ,C,hC,b,?_⟩
  intro x m hmδ α β hβ hgap
  let P : Four := (m,0)
  have hP : P ∈ futureCone := by simpa [P,futureCone] using Real.exp_pos (logMassOfLogCollision c x)
  let e := fixedTotalOccupationSumUnitary P hP
  obtain ⟨F,hCore,hPair,hBound⟩ := hRaw hP hmδ
  let q : ℝ := (1/2 : ℝ)^order
  let Y (N : ℕ) := (fixedTotalWeightCut β hβ N).comp
    ((F.compression N).comp (fixedTotalWeightDecode α (hβ.trans hgap.le)))
  let T (N : ℕ) : RestSum →L[ℂ] RestSum := (q : ℂ) •
    (e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((Y N).comp e.toContinuousLinearEquiv.toContinuousLinearMap))
  have hCut (N : ℕ) (u : RestSum) : (cut N (e u) : FixedTotalOccupationSum P hP) = e (P[N] u) := by
    rw [← fixedTotalWeightCut_sumUnitary]
    ext n
    rw [cut_apply, fixedTotalWeightCut_apply]
    simp only [zero_mul, Real.exp_zero, Complex.ofReal_one, one_smul]
    rfl
  have hNorm (N : ℕ) : ‖T N‖ ≤
      3 * (C * m^3 * (1 + |Real.log m|)^b) * Real.exp β * (2 + (α-β)⁻¹) := by
    have hq : 0 ≤ q := by unfold q; positivity
    have hq₁ : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    change ‖(q : ℂ) • e.symm (Y N (e u))‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hq, e.symm.norm_map]
    calc
      _ ≤ ‖Y N (e u)‖ := mul_le_of_le_one_left (norm_nonneg _) hq₁
      _ ≤ ‖Y N‖ * ‖u‖ := by simpa only [e.norm_map] using (Y N).le_opNorm (e u)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hBound hβ hgap N N) (norm_nonneg _)
  refine ⟨T, ?_, hNorm, ?_⟩
  · intro N u v
    let w := fixedTotalWeightDecode α (hβ.trans hgap.le) u
    let g := fixedTotalWeightCut β hβ N v
    change ⟪v,(q : ℂ) • e.symm (Y N (e u))⟫_ℂ =
      fixedTotalOriginalMarkFiniteLogJet A c N order w g x
    rw [inner_smul_right, ← e.inner_map_map v _, e.apply_symm_apply,
      show Y N (e u) = fixedTotalWeightCut β hβ N
        (F.compression N (fixedTotalWeightDecode α (hβ.trans hgap.le) (e u))) from rfl,
      inner_fixedTotalWeightCut_swap, fixedTotalWeightCut_sumUnitary,
      fixedTotalWeightDecode_sumUnitary]
    change (q : ℂ) * ⟪e g,F.compression N (e w)⟫_ℂ = _
    rw [hPair]
    have hs (a : FixedTotalOccupationSum P hP) (j : ℕ) (hj : N < j) :
        (cut N a : FixedTotalOccupationSum P hP) j = 0 := by
      rw [cut_apply, ite_eq_right (not_le.mpr hj)]
    rw [fixedTotalOccupationCoreElement_eq _ _ _ (hs _) (hs _)]
    simp only [hCut]
    rw [← fixedTotalOriginalMarkFiniteLogJet_cut_zero A c N order w g x,
      fixedTotalOriginalMarkFiniteLogJet_eq A c hA]
    rfl
  · let γ := (α+β)/2
    have hβγ : β < γ := by dsimp [γ]; linarith
    have hγα : γ < α := by dsimp [γ]; linarith
    let K := 3 * (C * m^3 * (1 + |Real.log m|)^b) * Real.exp β * (2 + (γ-β)⁻¹)
    have hK : 0 ≤ K := by
      have hInv : 0 ≤ (γ-β)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hβγ.le)
      unfold K m
      positivity
    have hCauchy : CauchySeq Y := cauchySeq_fixedTotalOriginalMark_weightedCompression
      F hCore hβ hβγ hγα hK (fun N => hBound hβ hβγ N N)
    obtain ⟨Z,hZ⟩ := cauchySeq_tendsto_of_complete hCauchy
    let e₁ := e.toContinuousLinearEquiv.toContinuousLinearMap
    let e₂ := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
    let W := (q : ℂ) • (e₂.comp (Z.comp e₁))
    have hc : Continuous (fun A : FixedTotalOccupationSum P hP →L[ℂ] FixedTotalOccupationSum P hP =>
        (q : ℂ) • (e₂.comp (A.comp e₁))) := by fun_prop
    have hW : Tendsto T atTop (𝓝 W) := (hc.tendsto Z).comp hZ
    exact ⟨W,hW,le_of_tendsto hW.norm (Eventually.of_forall hNorm)⟩

private theorem norm_fixedTotalOriginalMark_weightedTaylor
    (A : CollisionData) (c : Constants) (hA : A.ratio = ratio) (order N : ℕ)
    (α β : ℝ) (hβ : 0 ≤ β) (hgap : β < α)
    (T₀ T₁ T₂ : ℝ → RestSum →L[ℂ] RestSum)
    {x y B : ℝ} (hB : 0 ≤ B)
    (h₀ : ∀ z ∈ uIcc x y, ∀ u v : RestSum, ⟪v,T₀ z u⟫_ℂ =
      fixedTotalOriginalMarkFiniteLogJet A c N order (fixedTotalWeightDecode α (hβ.trans hgap.le) u)
        (fixedTotalWeightCut β hβ N v) z)
    (h₁ : ∀ z ∈ uIcc x y, ∀ u v : RestSum, ⟪v,T₁ z u⟫_ℂ =
      fixedTotalOriginalMarkFiniteLogJet A c N (order+1) (fixedTotalWeightDecode α (hβ.trans hgap.le) u)
        (fixedTotalWeightCut β hβ N v) z)
    (h₂ : ∀ z ∈ uIcc x y, ∀ u v : RestSum, ⟪v,T₂ z u⟫_ℂ =
      fixedTotalOriginalMarkFiniteLogJet A c N (order+2) (fixedTotalWeightDecode α (hβ.trans hgap.le) u)
        (fixedTotalWeightCut β hβ N v) z)
    (hBound : ∀ z ∈ uIcc x y, ‖T₂ z‖ ≤ B) :
    ‖T₀ y - T₀ x - (y-x) • T₁ x‖ ≤ B * ‖y-x‖^2 := by
  apply norm_le_of_inner_bound _ (mul_nonneg hB (sq_nonneg _))
  intro u v
  let g (j : ℕ) := fixedTotalOriginalMarkFiniteLogJet A c N j
    (fixedTotalWeightDecode α (hβ.trans hgap.le) u) (fixedTotalWeightCut β hβ N v)
  have hD (j : ℕ) (z : ℝ) : HasDerivAt (g j) (g (j+1) z) z :=
    hasDerivAt_fixedTotalOriginalMarkFiniteLogJet A c hA N j _ _ z
  have h := norm_taylor_sub_le (hD order) (hD (order+1))
    (mul_nonneg (mul_nonneg hB (norm_nonneg u)) (norm_nonneg v)) (x := x) (y := y)
    (fun z hz => by
      change ‖g (order+2) z‖ ≤ _
      rw [show g (order+2) z = ⟪v,T₂ z u⟫_ℂ from (h₂ z hz u v).symm]
      calc
        _ ≤ ‖v‖ * ‖T₂ z u‖ := norm_inner_le_norm _ _
        _ ≤ ‖v‖ * (B * ‖u‖) := mul_le_mul_of_nonneg_left
          (((T₂ z).le_opNorm u).trans
            (mul_le_mul_of_nonneg_right (hBound z hz) (norm_nonneg _))) (norm_nonneg v)
        _ = _ := by ring)
  have he : ((y-x) • T₁ x) u = ((y-x : ℝ) : ℂ) • T₁ x u := rfl
  rw [sub_apply, sub_apply, he, inner_sub_right, inner_sub_right, inner_smul_right,
    h₀ y right_mem_uIcc, h₀ x left_mem_uIcc, h₁ x left_mem_uIcc]
  exact h.trans_eq (by ring)

private theorem norm_slope_sub_le_of_norm_taylor
    {T : ℝ → RestSum →L[ℂ] RestSum} {D : RestSum →L[ℂ] RestSum}
    {x y B : ℝ} (hxy : y ≠ x) (h : ‖T y - T x - (y-x) • D‖ ≤ B * ‖y-x‖^2) :
    ‖slope T x y - D‖ ≤ B * ‖y-x‖ := by
  have hd : y-x ≠ 0 := sub_ne_zero.mpr hxy
  rw [slope_def_module, ← show (y-x)⁻¹ • ((y-x) • D) = D by
    rw [smul_smul, inv_mul_cancel₀ hd, one_smul], ← smul_sub]
  change ‖(((y-x)⁻¹ : ℝ) : ℂ) • (T y - T x - (y-x) • D)‖ ≤ _
  rw [norm_smul, Complex.norm_real, norm_inv]
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (norm_nonneg _))).trans_eq ?_
  field_simp [norm_ne_zero_iff.mpr hd]

/-- On a common interval of logarithmic mass, the exact weighted cutoff
secants converge to their Wick derivative with an error uniform in the cut.
Three consecutive orders use a common positive small-mass cap. -/
theorem exists_fixedTotalOriginalMark_weightedSecant (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) (order : ℕ) :
    ∃ δ > (0 : ℝ), ∀ x : ℝ, Real.exp (logMassOfLogCollision c x) < δ →
      ∀ (α β : ℝ) (hβ : 0 ≤ β) (hgap : β < α),
      ∃ (r B : ℝ) (T D : ℕ → ℝ → RestSum →L[ℂ] RestSum), 0 < r ∧ 0 ≤ B ∧
        (∀ N y, y ∈ Metric.ball x r → ∀ u v : RestSum,
          (⟪v,T N y u⟫_ℂ = fixedTotalOriginalMarkFiniteLogJet A c N order
            (fixedTotalWeightDecode α (hβ.trans hgap.le) u) (fixedTotalWeightCut β hβ N v) y) ∧
          (⟪v,D N y u⟫_ℂ = fixedTotalOriginalMarkFiniteLogJet A c N (order+1)
            (fixedTotalWeightDecode α (hβ.trans hgap.le) u) (fixedTotalWeightCut β hβ N v) y)) ∧
        (∀ N y, y ∈ Metric.ball x r → y ≠ x →
          ‖slope (T N) x y - D N x‖ ≤ B * ‖y-x‖) ∧
        ∃ limitT limitD : ℝ → RestSum →L[ℂ] RestSum,
          (∀ y ∈ Metric.ball x r,
            Tendsto (fun N => T N y) atTop (𝓝 (limitT y)) ∧
            Tendsto (fun N => D N y) atTop (𝓝 (limitD y))) ∧
          HasDerivAt limitT (limitD x) x := by
  obtain ⟨δ₀,hδ₀,C₀,hC₀,b₀,hT⟩ := exists_fixedTotalOriginalMark_weightedFiniteLogJet A c hA order
  obtain ⟨δ₁,hδ₁,C₁,hC₁,b₁,hD⟩ := exists_fixedTotalOriginalMark_weightedFiniteLogJet A c hA (order+1)
  obtain ⟨δ₂,hδ₂,C₂,hC₂,b₂,hH⟩ := exists_fixedTotalOriginalMark_weightedFiniteLogJet A c hA (order+2)
  let δ := min δ₀ (min δ₁ δ₂)
  refine ⟨δ, lt_min hδ₀ (lt_min hδ₁ hδ₂), ?_⟩
  intro x hx α β hβ hgap
  let m (y : ℝ) := Real.exp (logMassOfLogCollision c y)
  let price (y : ℝ) :=
    3 * (C₂ * m y^3 * (1 + |Real.log (m y)|)^b₂) * Real.exp β * (2 + (α-β)⁻¹)
  have hPrice : Continuous price := by
    have he (y : ℝ) : Real.log (m y) = logMassOfLogCollision c y := Real.log_exp _
    unfold price
    simp_rw [he]
    unfold m logMassOfLogCollision
    fun_prop
  have hMass : Continuous m := by unfold m logMassOfLogCollision; fun_prop
  let B := price x + 1
  have hB : 0 ≤ B := by
    have hd : 0 ≤ (α-β)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hgap.le)
    unfold B price m
    positivity
  have hNear : {y | m y < δ ∧ price y < B} ∈ 𝓝 x := by
    exact Filter.inter_mem (hMass.continuousAt.eventually (Iio_mem_nhds hx))
      (hPrice.continuousAt.eventually (Iio_mem_nhds (by dsimp only [B]; linarith)))
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hNear
  have hdata (y : ℝ) (hy : y ∈ Metric.ball x r) :
      ∃ (T D H : ℕ → RestSum →L[ℂ] RestSum) (limitT limitD : RestSum →L[ℂ] RestSum),
        Tendsto T atTop (𝓝 limitT) ∧ Tendsto D atTop (𝓝 limitD) ∧
        (∀ N (u v : RestSum), ⟪v,T N u⟫_ℂ = fixedTotalOriginalMarkFiniteLogJet A c N order
          (fixedTotalWeightDecode α (hβ.trans hgap.le) u) (fixedTotalWeightCut β hβ N v) y) ∧
        (∀ N (u v : RestSum), ⟪v,D N u⟫_ℂ = fixedTotalOriginalMarkFiniteLogJet A c N (order+1)
          (fixedTotalWeightDecode α (hβ.trans hgap.le) u) (fixedTotalWeightCut β hβ N v) y) ∧
        (∀ N (u v : RestSum), ⟪v,H N u⟫_ℂ = fixedTotalOriginalMarkFiniteLogJet A c N (order+2)
          (fixedTotalWeightDecode α (hβ.trans hgap.le) u) (fixedTotalWeightCut β hβ N v) y) ∧
        ∀ N, ‖H N‖ ≤ B := by
    have h : m y < δ ∧ price y < B := hBall hy
    obtain ⟨T,hT,_,limitT,hlimitT,_⟩ := hT y (h.1.le.trans (min_le_left _ _)) α β hβ hgap
    obtain ⟨D,hD,_,limitD,hlimitD,_⟩ := hD y (h.1.le.trans ((min_le_right _ _).trans (min_le_left _ _))) α β hβ hgap
    obtain ⟨H,hH,hNorm,_⟩ := hH y
      (h.1.le.trans ((min_le_right _ _).trans (min_le_right _ _))) α β hβ hgap
    exact ⟨T,D,H,limitT,limitD,hlimitT,hlimitD,hT,hD,hH,fun N => (hNorm N).trans h.2.le⟩
  choose T D H limitT limitD hlimitT hlimitD hT hD hH hNorm using hdata
  classical
  let T₀ (N : ℕ) (y : ℝ) := if hy : y ∈ Metric.ball x r then T y hy N else 0
  let T₁ (N : ℕ) (y : ℝ) := if hy : y ∈ Metric.ball x r then D y hy N else 0
  let T₂ (N : ℕ) (y : ℝ) := if hy : y ∈ Metric.ball x r then H y hy N else 0
  have hSec (N : ℕ) (y : ℝ) (hy : y ∈ Metric.ball x r) (hyx : y ≠ x) :
      ‖slope (T₀ N) x y - T₁ N x‖ ≤ B * ‖y-x‖ := by
    have hSeg : uIcc x y ⊆ Metric.ball x r := by
      intro z hz
      rw [Metric.mem_ball, Real.dist_eq] at hy ⊢
      exact (abs_sub_left_of_mem_uIcc hz).trans_lt hy
    apply norm_slope_sub_le_of_norm_taylor hyx
    refine norm_fixedTotalOriginalMark_weightedTaylor A c hA order N α β hβ hgap
      (T₀ N) (T₁ N) (T₂ N) hB ?_ ?_ ?_ ?_
    · intro z hz u v
      simpa only [T₀,dite_eq_left (hSeg hz)] using hT z (hSeg hz) N u v
    · intro z hz u v
      simpa only [T₁,dite_eq_left (hSeg hz)] using hD z (hSeg hz) N u v
    · intro z hz u v
      simpa only [T₂,dite_eq_left (hSeg hz)] using hH z (hSeg hz) N u v
    · intro z hz
      simpa only [T₂,dite_eq_left (hSeg hz)] using hNorm z (hSeg hz) N
  refine ⟨r,B,T₀,T₁,hr,hB,?_,hSec,?_⟩
  · intro N y hy u v
    simpa only [T₀,T₁,dite_eq_left hy] using And.intro (hT y hy N u v) (hD y hy N u v)
  let Tlim (y : ℝ) := if hy : y ∈ Metric.ball x r then limitT y hy else 0
  let Dlim (y : ℝ) := if hy : y ∈ Metric.ball x r then limitD y hy else 0
  have hConv (y : ℝ) (hy : y ∈ Metric.ball x r) :
      Tendsto (fun N => T₀ N y) atTop (𝓝 (Tlim y)) ∧
      Tendsto (fun N => T₁ N y) atTop (𝓝 (Dlim y)) := by
    simpa only [T₀,T₁,Tlim,Dlim,dite_eq_left hy] using And.intro (hlimitT y hy) (hlimitD y hy)
  refine ⟨Tlim,Dlim,hConv,?_⟩
  have hxc := hConv x (Metric.mem_ball_self hr)
  have hSlope : ∀ᶠ y in 𝓝[≠] x, ‖slope Tlim x y - Dlim x‖ ≤ B * ‖y-x‖ := by
    have hBall : ∀ᶠ y in 𝓝[≠] x, y ∈ Metric.ball x r :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds x hr)
    filter_upwards [hBall, self_mem_nhdsWithin] with y hy hyx
    have hc := ((((hConv y hy).1.sub hxc.1).const_smul (y-x)⁻¹).sub hxc.2).norm
    simp_rw [← slope_def_module] at hc
    exact le_of_tendsto hc (Eventually.of_forall (fun N => hSec N y hy hyx))
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) hSlope ?_
  have hcont : ContinuousAt (fun y : ℝ => B * ‖y-x‖) x := by fun_prop
  simpa only [sub_self,norm_zero,mul_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds

end QG.Scalar.Scattering
