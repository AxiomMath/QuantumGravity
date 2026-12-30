import QG.Scalar.Measurements.Survey.Rim.PilotRimNormIntegral

/-! Uniform Cartesian mass of the original compact tangential carrier. -/

noncomputable section
open Set Metric MeasureTheory QG.ScalarModel
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory.NativePilotAdmission

set_option autoImplicit false
set_option maxHeartbeats 2400000

private theorem rimCubic_near_tangent {y q p : Space3} {lo r K : ℝ} (hlo : 0 < lo)
    (hK : 0 < K) (hr : r ≤ lo/2) (hy : lo ≤ ‖y‖) (hp : ‖p‖ = K)
    (hTan : ⟪y,p⟫_ℝ = 0) (hq : q ∈ ball y (r/2)) :
    ((lo/2)^4/2)*K^6 ≤ grazingFrobeniusSq (grazingCubicSymbol q p) := by
  have hDist := mem_ball.mp hq
  have hNorm : lo/2 ≤ ‖q‖ := by
    have h := (dist_norm_norm_le y q).trans_lt (dist_comm y q ▸ hDist)
    rw [Real.dist_eq,abs_lt] at h
    linarith only [h.2,hy,hr,hlo]
  have hIp : |⟪q,p⟫_ℝ| ≤ (r/2)*K := by
    have h := abs_real_inner_le_norm (q-y) p
    rw [inner_sub_left,hTan,sub_zero,hp,← dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right hDist.le hK.le)
  have hDen : 0 < ‖q‖*K := mul_pos ((half_pos hlo).trans_le hNorm) hK
  have hFrac : |⟪q,p⟫_ℝ / (‖q‖*K)| ≤ 1/2 := by
    rw [abs_div,abs_of_pos hDen]
    apply (div_le_iff₀ hDen).mpr
    nlinarith only [hIp,mul_le_mul_of_nonneg_right (hr.trans hNorm) hK.le]
  have hAngle : (1/2 : ℝ)*1 ≤ 1 - (⟪q,p⟫_ℝ / (‖q‖*‖p‖))^2 := by
    rw [hp,← sq_abs]
    nlinarith only [pow_le_pow_left₀ (abs_nonneg _) hFrac 2]
  have h := grazingCubicSymbol_annular_lower (y := q) (ξ := p) (K := K)
    (half_pos hlo) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1/2) hK
    (by norm_num : (0 : ℝ) ≤ 1) hNorm (by simp [hp]) hAngle
  exact (show (lo/2)^4/2*K^6 = 2*(lo/2)^4*1^6*(1/2)^2*(K^3*1)^2 by ring).le.trans h

/-- The normalized literal tensor has uniform positive flat square mass.
Undoing its explicit scale yields the `K⁶ r³` bounds for the original
unnormalized Cartesian sine tensor. -/
theorem pilotRimTensor_flat_bounds (χ : ContDiffBump (0 : Space3)) {lo hi : ℝ} (hlo : 0 < lo) :
    ∃ c C L : ℝ, 0 < c ∧ 0 ≤ C ∧ 1 ≤ L ∧
      ∀ (y p : Space3) {r K : ℝ}, lo ≤ ‖y‖ → ‖y‖ ≤ hi → ‖p‖ = K →
      ⟪y,p⟫_ℝ = 0 → (hr : 0 < r) → r ≤ min 1 (lo/2) → L ≤ K*r →
      (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y r, χ.rOut < ‖q‖) →
      let f := pilotRimTensor χ y p hr K hAnn
      let g := pilotRimUnnormalized χ y p hr K hAnn
      (c ≤ flat (f,0) (f,0) ∧ flat (f,0) (f,0) ≤ C) ∧
        (c*(K^6*r^3) ≤ flat (g,0) (g,0) ∧ flat (g,0) (g,0) ≤ C*(K^6*r^3)) := by
  obtain ⟨U,hU,hUpper⟩ := pilotRimTensor_upper χ hi
  obtain ⟨M,hM,hPlateau⟩ := pilotRimTensor_plateau χ (hi+1)
  let A := (lo/2)^4/2
  have hA : 0 < A := by dsimp [A]; positivity
  let L := max (2*Real.pi) (max 1 (12*M/Real.sqrt A))
  let c := ((4*Real.pi/3)/4^3)*(A/2)/4
  let C := 9*U^2*(4*Real.pi/3)
  have hL : 1 ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨c,C,L,hc,hC,hL,?_⟩
  intro y p r K hy hHi hp hTan hr hrUp hKr hAnn f g
  have hK₀ : 0 ≤ K := hp ▸ norm_nonneg p
  have hK : 1 ≤ K := (hL.trans hKr).trans (mul_le_of_le_one_right hK₀ (hrUp.trans (min_le_left _ _)))
  have hKp : 0 < K := zero_lt_one.trans_le hK
  have hTrade : 12*M/Real.sqrt A ≤ K :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans
      (hKr.trans (mul_le_of_le_one_right hK₀ (hrUp.trans (min_le_left _ _))))
  have hError : 2*(18*(M/K)^2) ≤ A/2 := by
    have hErr : M/K ≤ Real.sqrt A/12 := by
      apply (div_le_iff₀ hKp).mpr
      have h := (div_le_iff₀ (Real.sqrt_pos.mpr hA)).mp hTrade
      linarith only [h, show (Real.sqrt A/12)*K = K*Real.sqrt A/12 by ring]
    have hs := pow_le_pow_left₀ (div_nonneg hM hK₀) hErr 2
    rw [show (Real.sqrt A / 12)^2 = A/144 by rw [div_pow, Real.sq_sqrt hA.le]; norm_num] at hs
    linarith only [hs,hA]
  have hSupport : Canonical.StationSources.tensorSite f ⊆ closedBall y r := by
    unfold Canonical.StationSources.tensorSite
    refine iUnion_subset fun i => iUnion_subset fun j => ?_
    refine (grazingLiteralTT_support χ pilotRimTest (isCompact_closedBall 0 1)
      (fun _ hq => pilotRimTest_zero_off hq) y p hr K 1 true hAnn i j).trans ?_
    rintro q ⟨u,hu,rfl⟩
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le]
    exact (mul_le_mul_of_nonneg_left (by simpa [mem_closedBall,dist_zero_right] using hu) hr.le).trans_eq
      (mul_one _)
  have hU' : flat (f,0) (f,0) ≤ C :=
    pilotRimSquare_upper_of_support f y hr hSupport
      (hUpper y p hHi hp hr (hrUp.trans (min_le_left _ _)) hKp (hL.trans hKr) hAnn)
  have hBound (q : Space3) (hq : q ∈ ball y (r/2)) :
      A*(Real.cos ⟪p,q⟫_ℝ)^2 ≤ 2*pilotRimSquare r f q + 18*(M/K)^2 := by
    let z := (Real.cos ⟪p,q⟫_ℝ)^2
    have hz : 0 ≤ z := sq_nonneg _
    have hZ : ‖q‖ ≤ hi+1 := by
      have h := norm_add_le (q-y) y
      rw [sub_add_cancel] at h
      have hDist := mem_ball.mp hq
      rw [dist_eq_norm] at hDist
      linarith only [h,hDist,hHi,hrUp.trans (min_le_left _ _ : min 1 (lo/2) ≤ 1)]
    have hComp (i j : Axis) :
        z * ‖grazingCubicSymbol q p i j‖^2 / K^6 ≤
          2*((r*Real.sqrt r)*f.val i j q)^2 + 2*(M/K)^2 := by
      have h := hPlateau y p hp hK hr hAnn q hq hZ i j
      have hSq := pow_le_pow_left₀ (by positivity) h 2
      rw [div_pow,mul_pow,sq_abs,Real.norm_eq_abs] at hSq
      have ht : (K^3)^2 = K^6 := by ring
      rw [ht] at hSq
      have he := sq_nonneg (|((r*Real.sqrt r)*f.val i j q)| - M/K)
      dsimp only [z, f] at ⊢ he
      nlinarith only [hSq,he,sq_abs (((r*Real.sqrt r)*f.val i j q))]
    have hCubic := rimCubic_near_tangent hlo hKp (hrUp.trans (min_le_right _ _)) hy hp hTan hq
    have hStart : A*z ≤ z*grazingFrobeniusSq (grazingCubicSymbol q p)/K^6 := by
      apply (le_div_iff₀ (pow_pos hKp 6)).mpr
      exact (by ring : A*z*K^6 = z*(A*K^6)).le.trans (mul_le_mul_of_nonneg_left hCubic hz)
    refine hStart.trans ?_
    unfold grazingFrobeniusSq pilotRimSquare
    simp_rw [Finset.mul_sum,Finset.sum_div]
    have hSum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hComp i j))
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, ← Finset.mul_sum, show (3 : ℝ)* (3*(2*(M/K)^2)) = 18*(M/K)^2 by ring]
      using hSum
  have hLow := pilotRimSquare_lower_of_plateau f hr hKp ((le_max_left _ _).trans hKr) hp hBound
  have hL' : c ≤ flat (f,0) (f,0) := by
    have hh := mul_le_mul_of_nonneg_left (show A/2 ≤ A-2*(18*(M/K)^2) by linarith only [hError])
      (show 0 ≤ (4*Real.pi/3)/4^3 by positivity)
    dsimp only [c]
    linarith only [hh,hLow]
  have hG : flat (g,0) (g,0) = (K^6*r^3) * flat (f,0) (f,0) := by
    rw [show ((g,0):Slice) = (r*Real.sqrt r*K^3) • ((f,0):Slice) by
      change ((r*Real.sqrt r*K^3) • f, 0) = (_, (r*Real.sqrt r*K^3) • (0 : Test))
      rw [smul_zero],
      Approximation.flat_eq_inner,map_smul,real_inner_smul_left,real_inner_smul_right,
      ← Approximation.flat_eq_inner]
    rw [← mul_assoc,← pow_two,mul_pow,mul_pow,Real.sq_sqrt hr.le]
    ring
  rw [hG]
  have hScale : 0 ≤ K^6*r^3 := by positivity
  refine ⟨⟨hL',hU'⟩, ?_, ?_⟩
  · rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left hL' hScale
  · rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left hU' hScale

end QG.Scalar.Measurements.Stations
