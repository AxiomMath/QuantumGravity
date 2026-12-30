import QG.Scalar.Measurements.Survey.Rim.PilotRimGridEnergy

/-! Freeze both radial principal weights on the supported normalized tensor. -/

noncomputable section
open Filter Set Metric MeasureTheory QG.ScalarModel QG.ScalarModel.Null
open scoped InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open QG.Geometry QG.Scalar.Laboratory.NativePilotAdmission

set_option autoImplicit false
set_option maxHeartbeats 2400000

def pilotRimDensity (u : Slice) (x : Space3) : ℝ :=
  u.2 x * u.2 x + ∑ i, ∑ j, u.1.val i j x * u.1.val i j x

private theorem rimFreeze_density_nonneg (u : Slice) (q : Space3) : 0 ≤ pilotRimDensity u q :=
  add_nonneg (mul_self_nonneg _) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

private theorem rimFreeze_density_continuous (u : Slice) : Continuous (pilotRimDensity u) :=
  (u.2.continuous.mul u.2.continuous).add (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => (u.1.val i j).continuous.mul (u.1.val i j).continuous)

private theorem rimFreeze_support (χ : ContDiffBump (0 : Space3)) (y p : Space3) {r K : ℝ}
    (hr : 0 < r)
    (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y r, χ.rOut < ‖q‖) :
    let f := pilotRimNormalize (pilotRimTensor χ y p hr K hAnn)
    ∀ i j, tsupport (f.val i j : Space3 → ℝ) ⊆ closedBall y r := by
  intro f i j
  let g := pilotRimTensor χ y p hr K hAnn
  let a := (Real.sqrt (flat (g,0) (g,0)))⁻¹
  change tsupport (fun q => a • (g.val i j q)) ⊆ _
  apply (tsupport_smul_subset_right (fun _ : Space3 => a) (g.val i j : Space3 → ℝ)).trans
  apply (grazingLiteralTT_support χ pilotRimTest (isCompact_closedBall 0 1)
    (fun _ hq => pilotRimTest_zero_off hq) y p hr K 1 true hAnn i j).trans
  rintro q ⟨u,hu,rfl⟩
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le]
  exact (mul_le_mul_of_nonneg_left (by simpa [mem_closedBall,dist_zero_right] using hu) hr.le).trans_eq
    (mul_one _)

private theorem rimFreeze_density_off {E : Set Space3} {f : TT}
    (hF : ∀ i j, tsupport (f.val i j : Space3 → ℝ) ⊆ E)
    (q : Space3) (hq : q ∉ E) : pilotRimDensity (f,0) q = 0 := by
  have hz (i j : Axis) : f.val i j q = 0 := by
    by_contra h
    exact hq (hF i j (subset_tsupport _ h))
  simp [pilotRimDensity,hz]

private theorem rimFreeze_derivative_off {E : Set Space3} {f : TT}
    (hF : ∀ i j, tsupport (f.val i j : Space3 → ℝ) ⊆ E)
    (j : Axis) (q : Space3) (hq : q ∉ E) : pilotRimDensity (sliceD j (f,0)) q = 0 := by
  have hz (a b : Axis) : testD j (f.val a b) q = 0 := by
    rw [testD_apply, partialD]
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hq (hF a b h)), zero_apply]
  change testD j 0 q * testD j 0 q + ∑ a, ∑ b, testD j (f.val a b) q * testD j (f.val a b) q = 0
  simp [hz]

private theorem rimFreeze_integrable {E : Set Space3} (hE : IsCompact E)
    {g : Space3 → ℝ} (hg : ContinuousOn g E) (hOff : ∀ q ∉ E, g q = 0) :
    Integrable g :=
  (integrableOn_iff_integrable_of_support_subset
    (fun q hq => by by_contra h; exact hq (hOff q h))).mp (hg.integrableOn_compact hE)

private theorem rimFreeze_weighted {E : Set Space3} (hE : IsCompact E)
    {g m : Space3 → ℝ} (hg : Continuous g) (hg₀ : ∀ q, 0 ≤ g q)
    (hOff : ∀ q ∉ E, g q = 0) (hm : ContinuousOn m E)
    {a ν : ℝ} (hClose : ∀ q ∈ E, |m q - a| ≤ ν) :
    |(∫ q, m q * g q) - a * (∫ q, g q)| ≤ ν * (∫ q, g q) := by
  have hi := rimFreeze_integrable hE hg.continuousOn hOff
  have hj : Integrable (fun q => m q * g q) :=
    rimFreeze_integrable hE (hm.mul hg.continuousOn) fun q hq => by simp [hOff q hq]
  rw [← integral_const_mul a, ← integral_sub hj (hi.const_mul a)]
  calc
    _ ≤ ∫ q, |m q * g q - a * g q| := abs_integral_le_integral_abs
    _ ≤ ∫ q, ν * g q := integral_mono (hj.sub (hi.const_mul a)).abs (hi.const_mul ν) fun q => by
      by_cases hq : q ∈ E
      · rw [← sub_mul, abs_mul, abs_of_nonneg (hg₀ q)]
        exact mul_le_mul_of_nonneg_right (hClose q hq) (hg₀ q)
      · simp [hOff q hq]
    _ = _ := integral_const_mul _ _

private theorem rimFreeze_radialClose {b C r N : ℝ} {y q : Space3}
    (hy : ‖y‖ ≤ b) (hNear : b-‖y‖ ≤ C/N) (hq : q ∈ closedBall y r) :
    |‖q‖-b| ≤ r + C/N := by
  have hD : |‖q‖-‖y‖| ≤ r :=
    (abs_norm_sub_norm_le _ _).trans (by simpa only [dist_eq_norm] using mem_closedBall.mp hq)
  calc
    _ = |(‖q‖-‖y‖)+(‖y‖-b)| := by ring_nf
    _ ≤ |‖q‖-‖y‖| + |‖y‖-b| := abs_add_le _ _
    _ ≤ _ := by rw [abs_of_nonpos (sub_nonpos.mpr hy), neg_sub]; exact add_le_add hD hNear

theorem pilotRimFreeze (χ : ContDiffBump (0 : Space3))
    {lo b k ρ C : ℝ} (hlo : 0 < lo) (hk : 0 < k) (hρ : 0 < ρ)
    {U : Set Param} (hU : IsCompact U) (A B : Param → ℝ → ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hA : ContinuousOn (fun p : Param × ℝ => A p.1 p.2) (U ×ˢ Icc (b-δ) (b+δ)))
    (hB : ContinuousOn (fun p : Param × ℝ => B p.1 p.2) (U ×ˢ Icc (b-δ) (b+δ))) :
    ∀ ε > (0:ℝ), ∀ᶠ N : ℕ in atTop,
      let K := k*(N:ℝ)^(25/24 : ℝ)
      let r := ρ/(N:ℝ)
      ∀ (y p : Space3), lo ≤ ‖y‖ → ‖y‖ ≤ b → b-‖y‖ ≤ C/(N:ℝ) →
      ‖p‖ = K → ⟪y,p⟫_ℝ = 0 → (hr : 0 < r) →
      (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y r, χ.rOut < ‖q‖) →
      let f := pilotRimNormalize (pilotRimTensor χ y p hr K hAnn)
      ∀ θ ∈ U,
      |(∫ q, A θ ‖q‖ * (∑ j : Axis, pilotRimDensity (sliceD j (f,0)) q))/K^2 - A θ b| ≤ ε ∧
      |(∫ q, B θ ‖q‖ * pilotRimDensity (f,0) q) - B θ b| ≤ ε := by
  intro ε hε
  let S := U ×ˢ Icc (b-δ) (b+δ)
  have hS : IsCompact S := hU.prod isCompact_Icc
  have hRim : b ∈ Icc (b-δ) (b+δ) := ⟨by linarith,by linarith⟩
  obtain ⟨bound,hBound⟩ := hS.bddAbove_image hA.abs
  let M := max 1 bound
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  let η := min 1 (ε/(2*M))
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε (mul_pos (by norm_num) hM))
  have hην : M*η ≤ ε/2 := by
    have h := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) hM)).mp (min_le_right 1 (ε/(2*M)))
    linarith only [h, show η*(2*M) = 2*(M*η) by ring]
  let ν := ε/4
  have hν : 0 < ν := by dsimp [ν]; positivity
  obtain ⟨da,hda,hNearA⟩ := Metric.uniformContinuousOn_iff.mp (hS.uniformContinuousOn_of_continuous hA) ν hν
  obtain ⟨db,hdb,hNearB⟩ := Metric.uniformContinuousOn_iff.mp (hS.uniformContinuousOn_of_continuous hB) ν hν
  have hShrink : Tendsto (fun N : ℕ => (ρ+C)/(N:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (ρ+C)
  filter_upwards [eventually_gt_atTop (0:ℕ), hShrink.eventually_lt_const (lt_min hδ (lt_min hda hdb)),
    pilotRimGridEnergy χ (hi := b) hlo hk hρ η hη,
    pilotRimGridEnergy_physical χ (hi := b) hlo hk hρ η hη]
    with N hN hShrinkN hMassN hGradN
  intro K r y p hy hb hMargin hp hTan hr hAnn f θ hθ
  have hK : 0 < K := mul_pos hk (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)
  have hK₂ : 0 < K^2 := sq_pos_of_pos hK
  let E := closedBall y r
  have hE : IsCompact E := isCompact_closedBall _ _
  have hF : ∀ i j, tsupport (f.val i j : Space3 → ℝ) ⊆ E :=
    rimFreeze_support χ y p hr hAnn
  have hqDist (q : Space3) (hq : q ∈ E) : |‖q‖-b| < min δ (min da db) := by
    apply (rimFreeze_radialClose hb hMargin hq).trans_lt
    change ρ/(N:ℝ) + C/(N:ℝ) < _
    rw [← add_div]
    exact hShrinkN
  have hStrip (q : Space3) (hq : q ∈ E) : (θ,‖q‖) ∈ S := by
    have h := abs_lt.mp ((hqDist q hq).trans_le (min_le_left _ _))
    exact ⟨hθ,⟨by linarith [h.1],by linarith [h.2]⟩⟩
  have hDist (q : Space3) (hq : q ∈ E) :
      dist ((θ,‖q‖) : Param × ℝ) (θ,b) < min da db := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
    exact (hqDist q hq).trans_le (min_le_right _ _)
  have hMap : ContinuousOn (fun q : Space3 => ((θ,‖q‖) : Param × ℝ)) E :=
    (continuous_const.prodMk continuous_norm).continuousOn
  have hCoeffA : ContinuousOn (fun q : Space3 => A θ ‖q‖) E := hA.comp hMap hStrip
  have hCoeffB : ContinuousOn (fun q : Space3 => B θ ‖q‖) E := hB.comp hMap hStrip
  have hCloseA (q : Space3) (hq : q ∈ E) : |A θ ‖q‖ - A θ b| ≤ ν :=
    (show dist (A θ ‖q‖) (A θ b) < ν from
      hNearA (θ,‖q‖) (hStrip q hq) (θ,b) ⟨hθ,hRim⟩ ((hDist q hq).trans_le (min_le_left _ _))).le
  have hCloseB (q : Space3) (hq : q ∈ E) : |B θ ‖q‖ - B θ b| ≤ ν :=
    (show dist (B θ ‖q‖) (B θ b) < ν from
      hNearB (θ,‖q‖) (hStrip q hq) (θ,b) ⟨hθ,hRim⟩ ((hDist q hq).trans_le (min_le_right _ _))).le

  let g := fun q => ∑ j : Axis, pilotRimDensity (sliceD j (f,0)) q
  let m := (∫ q, g q)/K^2
  have hGrad : |m-1| ≤ η := by
    have h := hGradN y p hy hb hp hTan hr hAnn
    change |(∑ j : Axis, flat (sliceD j (f,0)) (sliceD j (f,0)))/K^2 - 1| ≤ η at h
    have hIntegral : (∫ q, g q) = ∑ j : Axis, flat (sliceD j (f,0)) (sliceD j (f,0)) := by
      dsimp only [g]
      rw [integral_finsetSum _ (fun j _ => rimFreeze_integrable hE
        (rimFreeze_density_continuous _).continuousOn (rimFreeze_derivative_off hF j))]
      rfl
    simpa only [m,hIntegral] using h
  have hM₂ : m ≤ 2 := by linarith [(abs_le.mp hGrad).2,min_le_left 1 (ε/(2*M))]
  have hFreezeA := rimFreeze_weighted hE (continuous_finsetSum _ fun j (_ : j ∈ Finset.univ) =>
    rimFreeze_density_continuous (sliceD j (f,0)))
    (fun q => show 0 ≤ g q from Finset.sum_nonneg fun j _ => rimFreeze_density_nonneg (sliceD j (f,0)) q)
    (fun q hq => show g q = 0 by simp [g,rimFreeze_derivative_off hF _ q hq]) hCoeffA hCloseA
  have hFreezeAScaled : |(∫ q, A θ ‖q‖ * g q)/K^2 - A θ b * m| ≤ ν*m := by
    dsimp only [m]
    rw [← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hK₂, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hFreezeA hK₂.le
  have hCoeffBound : |A θ b| ≤ M :=
    (hBound (show |A θ b| ∈ (fun p : Param × ℝ => |A p.1 p.2|) '' S from
      ⟨(θ,b),⟨hθ,hRim⟩,rfl⟩)).trans (le_max_right _ _)
  have hNorm : |A θ b * m - A θ b| ≤ M*η := by
    rw [show A θ b * m - A θ b = A θ b * (m-1) by ring,abs_mul]
    exact mul_le_mul hCoeffBound hGrad (abs_nonneg _) hM.le
  constructor
  · change |(∫ q, A θ ‖q‖ * g q)/K^2 - A θ b| ≤ ε
    calc
      _ ≤ |(∫ q, A θ ‖q‖ * g q)/K^2 - A θ b*m| + |A θ b*m - A θ b| := abs_sub_le _ _ _
      _ ≤ ν*m + M*η := add_le_add hFreezeAScaled hNorm
      _ ≤ ε := by
        have h := mul_le_mul_of_nonneg_left hM₂ hν.le
        linarith only [h,hην,show ν*2 = ε/2 by dsimp [ν]; ring]
  · have hf : (∫ q, pilotRimDensity (f,0) q) = 1 := (hMassN y p hy hb hp hTan hr hAnn).1
    have hFreezeB := rimFreeze_weighted hE (rimFreeze_density_continuous (f,0))
      (rimFreeze_density_nonneg (f,0)) (rimFreeze_density_off hF) hCoeffB hCloseB
    rw [hf,mul_one,mul_one] at hFreezeB
    exact hFreezeB.trans (by dsimp [ν]; linarith)

end QG.Scalar.Measurements.Stations
