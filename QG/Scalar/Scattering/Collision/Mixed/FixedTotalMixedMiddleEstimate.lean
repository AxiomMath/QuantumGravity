import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMeasuredMiddle
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedColumn
import Mathlib.Analysis.Calculus.MeanValue

/-! A finite-occupation generator estimate controls the full middle group on
the angular exit column if its occupation terms have a summable first moment. -/

noncomputable section
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 150000
open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition Spectral

local notation "Rest" => fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future

private theorem stoneGroup_orbit_sub_le {H : Hilbert} {S : Spectrum H}
    (G : BoundedInteraction.Group H) (hG : Stone S G.U)
    {u w : H.E} (hw : Graph S.operator u w) (s : ℝ) :
    ‖G.U s u - u‖ ≤ ‖w‖ * |s| := by
  have hderiv (a : ℝ) :
      HasDerivAt (fun b : ℝ => G.U b u) (Complex.I • G.U a w) a := by
    have h₀ := ((hG.2 u w).mpr hw).scomp_of_eq a
      ((hasDerivAt_id' a).sub_const a) (sub_self a).symm
    have h := ((unitaryOp (G.U a)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt a h₀
    simp only [one_smul] at h
    change HasDerivAt (fun b : ℝ => G.U a (G.U (b-a) u)) (G.U a (Complex.I • w)) a at h
    have he (b : ℝ) : G.U a (G.U (b-a) u) = G.U b u := by
      rw [G.add, show a + (b-a) = b by ring]
    simpa only [he, map_smul] using h
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := (univ : Set ℝ))
    (f := fun a : ℝ => G.U a u) (C := ‖w‖)
    (fun a _ => (hderiv a).differentiableAt)
    (fun a _ => by rw [(hderiv a).deriv, norm_smul, Complex.norm_I, one_mul,
      LinearIsometryEquiv.norm_map]) (convex_univ : Convex ℝ (univ : Set ℝ))
    (mem_univ (0 : ℝ)) (mem_univ s)
  simpa only [G.zero, sub_zero, Real.norm_eq_abs] using h

private theorem compLp_sub_eq {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : E →L[ℂ] E) (f : Lp E 2 μ) :
    U.compLp f - f = (U - ContinuousLinearMap.id ℂ E).compLp f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (U.compLp f) f, U.coeFn_compLp f,
    (U - ContinuousLinearMap.id ℂ E).coeFn_compLp f] with x h₁ h₂ h₃
  rw [h₁, Pi.sub_apply, h₂, h₃]
  rfl

private theorem norm_middle_compLp_sub_le (P : Four) (hP : P ∈ futureCone)
    {S : Spectrum (fixedTotalOccupationSumHilbert P hP)}
    (G : BoundedInteraction.Group (fixedTotalOccupationSumHilbert P hP)) (hG : Stone S G.U)
    (hD : fixedTotalFiniteOccupations P hP ≤ S.operator.domain)
    {K : ℝ} (hK : 0 ≤ K)
    (hcore : ∀ (n : ℕ) (u : fixedTotalFiniteOccupations P hP),
      (∀ m > n, u.val m = 0) →
      ‖S.operator ⟨u.val, hD u.property⟩‖ ≤ K * ((n : ℝ) + 1) * ‖u.val‖)
    (n : ℕ) (T : Lp ℂ 2 (ordinaryRestPhase n) →L[ℂ] Lp ℂ 2 (ordinaryRestPhase n))
    (f : Lp (Lp ℂ 2 (ordinaryRestPhase n)) 2 angularPhase)
    (s : ℝ × ℝ) (hs : s ∈ mixedDuhamelTimes) :
    let J := (fixedTotalRestColumnInclusion n).comp T
    ‖(fixedTotalCrossingMiddle P hP G s).compLp (J.compLp f) - J.compLp f‖ ≤
      K * ((n : ℝ) + 1) * ‖T‖ * ‖f‖ := by
  intro J
  let middle := fixedTotalCrossingMiddle P hP G s
  let delta := middle - ContinuousLinearMap.id ℂ (Rest).E
  let e := fixedTotalOccupationSumUnitary P hP
  have htime : |s.2 - s.1| ≤ 1 := abs_le.mpr ⟨by linarith [hs.2.1], by linarith [hs.1, hs.2.2]⟩
  have hJ (v : Lp ℂ 2 (ordinaryRestPhase n)) : ‖J v‖ ≤ ‖T‖ * ‖v‖ := by
    change ‖fixedTotalRestColumnInclusion n (T v)‖ ≤ _
    exact ((fixedTotalRestColumnInclusion n).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (norm_fixedTotalRestColumnInclusion_le n)).trans
        (T.le_opNorm _))
  have hbound : ‖delta.comp J‖ ≤ K * ((n : ℝ) + 1) * ‖T‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have hv (m : ℕ) (hm : n < m) : (e (J v)) m = 0 := by
      rw [fixedTotalOccupationSumUnitary_apply]
      have hz : J v m = 0 := by
        let a : (fixedTotalOccupationHilbert n (1,0) unitOccupationTotal_future).E →L[ℂ]
            Lp ℂ 2 (ordinaryRestPhase n) := (fixedTotalRestShapeIsometry n).toContinuousLinearMap
        change (lp.single 2 n (a.adjoint (T v)) : (Rest).E) m = 0
        exact lp.single_apply_ne _ _ _ hm.ne'
      rw [hz]
      exact (fixedTotalOccupationUnitary m P hP).map_zero
    let u : fixedTotalFiniteOccupations P hP := ⟨e (J v), ⟨n, hv⟩⟩
    let w := S.operator ⟨u.val, hD u.property⟩
    have hw : Graph S.operator (e (J v)) w := ⟨hD u.property, rfl⟩
    change ‖(fixedTotalRestGroup P hP G).U (s.2-s.1) (J v) - J v‖ ≤ _
    rw [fixedTotalRestGroup_apply]
    change ‖e.symm (G.U (s.2-s.1) (e (J v))) - J v‖ ≤ _
    conv_lhs => arg 1; arg 2; rw [← e.symm_apply_apply (J v)]
    rw [← map_sub, e.symm.norm_map]
    calc
      _ ≤ ‖w‖ * |s.2 - s.1| := stoneGroup_orbit_sub_le G hG hw _
      _ ≤ ‖w‖ := mul_le_of_le_one_right (norm_nonneg _) htime
      _ ≤ K * ((n : ℝ) + 1) * ‖e (J v)‖ := hcore n u hv
      _ ≤ _ := by
        rw [e.norm_map]
        exact (mul_le_mul_of_nonneg_left (hJ v) (by positivity)).trans_eq (by ring)
  have hcomp : delta.compLp (J.compLp f) = (delta.comp J).compLp f := by
    apply Lp.ext
    filter_upwards [delta.coeFn_compLp (J.compLp f), J.coeFn_compLp f,
      (delta.comp J).coeFn_compLp f] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    rfl
  rw [compLp_sub_eq]
  change ‖delta.compLp (J.compLp f)‖ ≤ _
  rw [hcomp]
  exact (ContinuousLinearMap.norm_compLp_le _ _).trans
    (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))


open private spinWeight spinWeight_eq norm_mixedRestSpinAction_le_weight
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedColumn

/-- The full group on the actual undressed exit is controlled by a linear
occupation bound on its generator, with the exit's cubic mass factor. -/
theorem exists_fixedTotalMixedMiddle_sub_le_of_core_bound (cap : ℕ → ℝ)
    (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ c : Constants, ∃ C ≥ (0 : ℝ), ∃ b : ℕ,
        ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) → A.Rs ≤ 1/2 →
        ∀ P : futureCone,
          let z := c.vertex * invariantMass P
          z < 1 →
          ∀ {S : Spectrum (fixedTotalOccupationSumHilbert P P.property)}
            (G : BoundedInteraction.Group (fixedTotalOccupationSumHilbert P P.property)),
            Stone S G.U → ∀ (hD : fixedTotalFiniteOccupations P P.property ≤ S.operator.domain)
              {K : ℝ}, 0 ≤ K →
              (∀ (n : ℕ) (u : fixedTotalFiniteOccupations P P.property),
                (∀ m > n, u.val m = 0) →
                ‖S.operator ⟨u.val, hD u.property⟩‖ ≤ K * ((n : ℝ) + 1) * ‖u.val‖) →
              ∀ s ∈ mixedDuhamelTimes,
                let f := fixedTotalPhysicalMixedColumnLp A c P
                ‖(fixedTotalCrossingMiddle P P.property G s).compLp f - f‖ ≤
                  K * (C * z^3 * (1 + Real.log (1/z))^b) := by
  obtain ⟨R, hR, hRp, hRcap, hBudget⟩ := exists_ordinaryMixedRestColumnLp_weighted_sum cap hcap
  let θ := 2 * Real.log 10 + 1
  have hθ : 0 ≤ θ := by dsimp only [θ]; positivity
  obtain ⟨C, hC, hOrdinary⟩ := hBudget θ hθ
  refine ⟨R, hR, hRp, hRcap, fun c => ?_⟩
  obtain ⟨D, hD₀, b, hMarked⟩ := exists_markedPhysicalRestColumnLp_cubic c
  refine ⟨2*C + 2 * spinWeight 1 * D, by unfold spinWeight; positivity, max 15 b, ?_⟩
  intro A hA hRs P z hz S G hS hDomain K hK hcore s hs
  let L := 1 + Real.log (1/z)
  have hz₀ : 0 < z := mul_pos (vertex_pos c) (invariantMass_pos_of_future P P.property)
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg ((one_le_div hz₀).mpr hz.le))
  let f (n : ℕ) := ordinaryMixedRestColumnLp A c n P
  let w (n : ℕ) := Real.exp (θ * ((n+2 : ℕ) : ℝ)) * ‖f n‖
  obtain ⟨hw, hsum⟩ := hOrdinary A hA c P.property hz.le
  change Summable w at hw
  change (∑' n, w n) ≤ C * z^3 * L^15 at hsum
  let F := fixedTotalPhysicalOrdinaryColumnTerm A c P
  let M := fixedTotalPhysicalAddedColumnTerm A c P
  let U := fixedTotalCrossingMiddle P P.property G s
  let delta := U - ContinuousLinearMap.id ℂ (Rest).E
  let W := delta.compLpL 2 angularPhase
  have hspin (n : ℕ) : ((n : ℝ)+1) * spinWeight n ≤ 2 * Real.exp (θ * ((n+2 : ℕ) : ℝ)) := by
    have he : (n : ℝ)+1 ≤ Real.exp ((n+2 : ℕ) : ℝ) := by
      refine le_trans ?_ (Real.add_one_le_exp ((n+2 : ℕ) : ℝ))
      push_cast
      linarith
    rw [spinWeight_eq]
    have harg : θ * ((n+2 : ℕ) : ℝ) = 2 * Real.log 10 * ((n+2 : ℕ) : ℝ) + ((n+2 : ℕ) : ℝ) := by
      dsimp only [θ]
      ring
    rw [harg, Real.exp_add]
    calc
      _ ≤ Real.exp ((n+2 : ℕ) : ℝ) * (2 * Real.exp (2 * Real.log 10 * ((n+2 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_right he (by positivity)
      _ = _ := by ring
  have hF (n : ℕ) : ‖F n‖ ≤ 2 * w n := by
    change ‖((fixedTotalRestColumnInclusion n).comp (mixedRestSpinAction n P)).compLp (f n)‖ ≤ _
    have h := (ContinuousLinearMap.norm_compLp_le _ _).trans
      (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (norm_fixedTotalRestColumnInclusion_le n)).trans
          (norm_mixedRestSpinAction_le_weight n P))) (norm_nonneg (f n)))
    rw [show 2 * w n = (2 * Real.exp (θ * ((n+2 : ℕ) : ℝ))) * ‖f n‖ by dsimp only [w]; ring]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (le_mul_of_one_le_left (by unfold spinWeight; positivity)
      (le_add_of_nonneg_left (Nat.cast_nonneg n))).trans (hspin n)
  have hFs : Summable F := (hw.mul_left 2).of_norm_bounded hF
  have hWU (n : ℕ) : ‖W (F n)‖ ≤ 2*K*w n := by
    change ‖delta.compLp (F n)‖ ≤ _
    rw [← compLp_sub_eq]
    have h := norm_middle_compLp_sub_le P P.property G hS hDomain hK hcore n
      (mixedRestSpinAction n P) (f n) s hs
    refine h.trans ?_
    calc
      _ ≤ K * (((n : ℝ)+1) * spinWeight n) * ‖f n‖ := by
        rw [mul_assoc K]
        gcongr
        exact norm_mixedRestSpinAction_le_weight n P
      _ ≤ K * (2 * Real.exp (θ * ((n+2 : ℕ) : ℝ))) * ‖f n‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hspin n) hK) (norm_nonneg _)
      _ = _ := by dsimp only [w]; ring
  have hOrd : ‖W (∑' n, F n)‖ ≤ K * (2*C * z^3 * L^15) := by
    rw [W.map_tsum hFs]
    have hN := (hw.mul_left (2*K)).of_nonneg_of_le (fun n => norm_nonneg (W (F n))) hWU
    calc
      _ ≤ ∑' n, ‖W (F n)‖ := norm_tsum_le_tsum_norm hN
      _ ≤ ∑' n, 2*K*w n := hN.tsum_le_tsum hWU (hw.mul_left (2*K))
      _ ≤ _ := by
        rw [tsum_mul_left]
        refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*K)).trans_eq ?_
        ring
  have hMark : ‖W M‖ ≤ K * (2 * spinWeight 1 * D * z^3 * L^b) := by
    change ‖delta.compLp M‖ ≤ _
    rw [← compLp_sub_eq]
    have h := norm_middle_compLp_sub_le P P.property G hS hDomain hK hcore 1
      (mixedRestSpinAction 1 P) (markedPhysicalRestColumnLp A c P) s hs
    simp only [Nat.cast_one] at h
    refine h.trans ?_
    have hMarkedNorm := hMarked A P hRs P.property hz
    have hSpinNorm := norm_mixedRestSpinAction_le_weight 1 P
    have hSpin₀ : 0 ≤ spinWeight 1 := (norm_nonneg _).trans hSpinNorm
    calc
      _ ≤ K * (1 + 1) * spinWeight 1 * (D * z^3 * L^b) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hSpinNorm (by positivity)) hMarkedNorm
          (norm_nonneg _) (by positivity)
      _ = _ := by ring
  dsimp only
  rw [compLp_sub_eq]
  change ‖W ((∑' n, F n) + M)‖ ≤ _
  rw [map_add]
  calc
    _ ≤ K * (2*C * z^3 * L^15) + K * (2 * spinWeight 1 * D * z^3 * L^b) :=
      (norm_add_le _ _).trans (add_le_add hOrd hMark)
    _ ≤ K * (2*C * z^3 * L^(max 15 b)) + K * (2 * spinWeight 1 * D * z^3 * L^(max 15 b)) := by
      have hs₀ : 0 ≤ spinWeight 1 := by unfold spinWeight; positivity
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
    _ = _ := by dsimp only [L]; ring

end QG.Scalar.Scattering
