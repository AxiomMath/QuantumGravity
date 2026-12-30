import QG.Scalar.Scattering.Collision.Mixed.MixedAdjustmentCoupledZero

/-! Converting physical group variation into the coupled trial secant. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private physicalRestCentre physicalRestCentre_massParameter from
  QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment
open private mixedAdjustmentIsolated_zero_eq profile_zero from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornLimit
open private abs_mixedAdjustmentProfile_le_weight from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornL2
open private abs_re_inner_le from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornSecant
open private tendsto_mixedCorrectionRatio from QG.Scalar.Scattering.Collision.Mixed.MixedAdjustmentCoupledZero
open private measurable_physicalMixedDeflectionWeight norm_physicalMixedDeflectionWeight_le from
  QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedDeflectionWeight

private theorem coupled_norm_secant_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x v y w : H) :
    |(‖x+y‖^2 - ‖x‖^2) - (‖v+w‖^2 - ‖v‖^2)| ≤
      2 * ‖x-v‖ * ‖y‖ + (2 * ‖v‖ + ‖y‖ + ‖w‖) * ‖y-w‖ := by
  have he (f g : H) : ‖f+g‖^2 - ‖f‖^2 = 2 * (⟪f,g⟫_ℂ).re + ‖g‖^2 := by
    rw [norm_add_sq (𝕜 := ℂ)]
    change ‖f‖^2 + 2 * (⟪f,g⟫_ℂ).re + ‖g‖^2 - ‖f‖^2 = _
    ring
  have he' : (‖x+y‖^2 - ‖x‖^2) - (‖v+w‖^2 - ‖v‖^2) =
      2 * (⟪x-v,y⟫_ℂ).re + (2 * (⟪v,y-w⟫_ℂ).re + (‖y‖^2 - ‖w‖^2)) := by
    rw [he, he, inner_sub_left, inner_sub_right, Complex.sub_re, Complex.sub_re]
    ring
  rw [he']
  have habs (f g : H) : |2 * (⟪f,g⟫_ℂ).re| ≤ 2 * ‖f‖ * ‖g‖ := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_re_inner_le f g) (by norm_num)
  have hs : |‖y‖^2 - ‖w‖^2| ≤ (‖y‖ + ‖w‖) * ‖y-w‖ := by
    simpa only [zero_smul, sub_zero, norm_zero, mul_zero, abs_zero, zero_mul, add_zero] using
      (norm_sq_secant_le y w (0 : H) 0 0)
  calc
    _ ≤ |2 * (⟪x-v,y⟫_ℂ).re| +
        (|2 * (⟪v,y-w⟫_ℂ).re| + |‖y‖^2 - ‖w‖^2|) :=
      (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ ≤ (2 * ‖x-v‖) * ‖y‖ + (2 * ‖v‖ * ‖y-w‖ + (‖y‖ + ‖w‖) * ‖y-w‖) :=
      add_le_add (habs _ _) (add_le_add (habs _ _) hs)
    _ = _ := by ring

private theorem exists_isolatedMixedUniform (A : CollisionData) (c : Constants) :
    ∃ e > (0 : ℝ), ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (t : PositiveMassParameter), t.val < e → ∀ {T : ℝ} (r s : MixedAdjustmentTrial T),
        ‖mixedAdjustmentIsolated A c r t‖ ≤ B ∧
        ‖mixedAdjustmentIsolated A c r t - mixedAdjustmentIsolated A c s t‖ ≤
          C * (mixedProfileWeight t * dist r s) := by
  obtain ⟨a, ha, S, W, hS, hW, hControl⟩ := mixedAdjustmentAngularControl_small A c
  let direction := mixedRestBornDirection A c
  let f (t : ℝ) := S * (t * (1 + Real.log (2/t)^2))
  let C := mixedAngularNormFactor * W * (Real.exp 36 - 1) + ‖direction‖
  let B := ‖mixedRestBornBase c‖ + 1 + C
  have hC : 0 ≤ C := by
    have h := sub_nonneg.mpr (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 36))
    exact add_nonneg (mul_nonneg (mul_nonneg mixedAngularNormFactor_nonneg hW) h) (norm_nonneg _)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t ≤ a ∧ f t < 1 ∧ ‖unadjustedMixedRestReading A c t‖ < ‖mixedRestBornBase c‖ + 1 := by
    have hf : Tendsto f (𝓝[>] 0) (𝓝 0) := by simpa only [f, mul_zero] using
      (tendsto_mixedSchurScale_zero.const_mul S)
    filter_upwards [Ioc_mem_nhdsGT ha.1, hf.eventually (gt_mem_nhds zero_lt_one),
      (tendsto_unadjustedMixedRestReading_born A c).norm.eventually
        (gt_mem_nhds (by linarith : ‖mixedRestBornBase c‖ < ‖mixedRestBornBase c‖ + 1))]
      with t hta hf1 hb
    exact ⟨hta.2, hf1, hb⟩
  obtain ⟨e, he, hbound⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  refine ⟨e, he, B, C, by dsimp [B]; positivity, hC, ?_⟩
  intro t ht T r s
  have htpos : 0 < t.val := t.property
  obtain ⟨hta, hf1, hb⟩ := hbound (show t.val ∈ Ioo 0 e from ⟨t.property, ht⟩)
  obtain ⟨R, hR⟩ := hControl t hta
  have hdiff (r s : MixedAdjustmentTrial T) : ∀ d : ℝ,
      d = mixedAdjustmentProfile r t - mixedAdjustmentProfile s t →
      ‖mixedAdjustmentIsolated A c r t - mixedAdjustmentIsolated A c s t‖ ≤ C * |d| := by
    intro d hd
    obtain ⟨hr, hs, hrs⟩ := hR r s
    have hrem := norm_mixedAdjustmentIsolated_sub_born_le A c r s t
      (by positivity) (mul_nonneg hW htpos.le) hr hs hrs
    rw [← hd] at hrem
    have hrem' : ‖mixedAdjustmentIsolated A c r t - mixedAdjustmentIsolated A c s t - d • direction‖ ≤
        (mixedAngularNormFactor * W * (Real.exp 36 - 1)) * |d| := by
      refine hrem.trans ?_
      change mixedAngularNormFactor * (t.val⁻¹ * (W * t.val * |d|) *
        (Real.exp (36 * f t.val) - 1)) ≤ _
      rw [show t.val⁻¹ * (W * t.val * |d|) = W * |d| by field_simp [htpos.ne']]
      calc
        _ ≤ mixedAngularNormFactor * (W * |d| * (Real.exp 36 - 1)) := by
          have hExp := sub_le_sub_right (Real.exp_le_exp.mpr
            (mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 36) hf1.le)) 1
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hExp (mul_nonneg hW (abs_nonneg _)))
            mixedAngularNormFactor_nonneg
        _ = _ := by ring
    have h := norm_sub_le_norm_sub_add_norm_sub
      (mixedAdjustmentIsolated A c r t - mixedAdjustmentIsolated A c s t) (d • direction) 0
    simp only [sub_zero] at h
    refine h.trans ((add_le_add hrem' le_rfl).trans_eq ?_)
    rw [norm_smul, Real.norm_eq_abs]
    dsimp [C]
    ring
  have hx := hdiff r 0 _ rfl
  rw [mixedAdjustmentIsolated_zero_eq, profile_zero, sub_zero] at hx
  have hw : mixedProfileWeight t ≤ 1 :=
    Real.rpow_le_one htpos.le (hta.trans ha.2) (by norm_num)
  have hx' : ‖mixedAdjustmentIsolated A c r t - unadjustedMixedRestReading A c t‖ ≤ C :=
    hx.trans ((mul_le_mul_of_nonneg_left ((abs_mixedAdjustmentProfile_le_weight r t).trans hw) hC).trans_eq (mul_one C))
  constructor
  · have h := norm_sub_le_norm_sub_add_norm_sub
      (mixedAdjustmentIsolated A c r t) (unadjustedMixedRestReading A c t) 0
    simp only [sub_zero] at h
    exact h.trans ((add_le_add hx' hb.le).trans_eq (by dsimp [B]; ring))
  · exact (hdiff r s _ rfl).trans
      (mul_le_mul_of_nonneg_left (by simpa only [mul_comm (dist r s)] using mixedAdjustmentProfile_sub_le r s t) hC)

private theorem exists_mixedExitBudgetTrialWeight (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (c : Constants), ∀ δ > (0 : ℝ), ∃ e > (0 : ℝ),
        ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) → A.Rs ≤ 1/2 →
          ∀ (t : PositiveMassParameter), t.val < e →
          2 * t.val⁻¹ * ‖fixedTotalPhysicalMixedColumnLp A c (physicalRestCentre c t)‖^2 *
              mixedDuhamelMeasure.real univ ≤ δ * mixedProfileWeight t := by
  obtain ⟨R, hR, hRp, hRc, hExit⟩ := exists_fixedTotalPhysicalMixedColumnLp cap hcap
  refine ⟨R, hR, hRp, hRc, fun c δ hδ => ?_⟩
  obtain ⟨C, hC, b, hCol⟩ := hExit c
  let k := c.vertex * c.mass
  let V := mixedDuhamelMeasure.real univ
  let D := 2 * C^2 * k^6 * V
  have hk : 0 < k := mul_pos (vertex_pos c) (planck_pos c)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hz1 : ∀ᶠ t : ℝ in 𝓝[>] 0, k * Real.sqrt t < 1 := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h : Tendsto (fun t : ℝ => k * Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
        ((Real.continuous_sqrt.tendsto 0).comp ht).const_mul k
    exact h.eventually (gt_mem_nhds zero_lt_one)
  have hratio := (tendsto_mixedCorrectionRatio k hk (2*b)).const_mul (D/k)
  rw [mul_zero] at hratio
  obtain ⟨e, he, hle⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hz1.and (hratio.eventually (gt_mem_nhds hδ)))
  refine ⟨e, he, fun A hA hRs t ht => ?_⟩
  have htpos : 0 < t.val := t.property
  obtain ⟨hz1, hδ'⟩ := hle (show t.val ∈ Ioo 0 e from ⟨t.property, ht⟩)
  let z := k * Real.sqrt t.val
  let L := 1 + Real.log (1/z)
  have hz : 0 < z := mul_pos hk (Real.sqrt_pos.mpr t.property)
  have hL : 0 ≤ L := by
    have h := Real.log_nonneg ((one_le_div hz).2 hz1.le)
    exact add_nonneg zero_le_one h
  have hz_eq : c.vertex * invariantMass (physicalRestCentre c t) = z := by
    have h := mul_nonneg (planck_pos c).le (Real.sqrt_nonneg t.val)
    change c.vertex * invariantMass (c.mass * Real.sqrt t.val, 0) = z
    rw [invariantMass_rest _ h]
    exact (mul_assoc _ _ _).symm
  have hcol := (hCol A hA hRs (physicalRestCentre c t) (hz_eq.symm ▸ hz1)).2.2
  rw [hz_eq] at hcol
  have hpow : z ≤ z^(1/4 : ℝ) := by
    calc
      z = z ^ (1 : ℝ) := (Real.rpow_one z).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hz hz1.le (by norm_num)
  have hrat : (D / k) * (z * L ^ (2*b)) ≤ δ :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (pow_nonneg hL _))
      (div_nonneg hD hk.le)).trans hδ'.le
  have htZ : t.val⁻¹ * z^6 = k^6 * t.val^2 := by
    have hsq := Real.sq_sqrt htpos.le
    dsimp [z]
    rw [mul_pow, show Real.sqrt t.val ^ 6 = (Real.sqrt t.val ^ 2)^3 by ring, hsq]
    field_simp [htpos.ne']
  have hweight : t.val^2 = Real.sqrt t.val * mixedProfileWeight t := by
    rw [mixedProfileWeight, Real.sqrt_eq_rpow, ← Real.rpow_add t.property,
      show (1/2 : ℝ) + 3/2 = 2 by norm_num, Real.rpow_ofNat]
  calc
    _ ≤ 2 * t.val⁻¹ * (C * z^3 * L^b)^2 * V := by
      change ‖fixedTotalPhysicalMixedColumnLp A c (physicalRestCentre c t)‖ ≤ C*z^3*L^b at hcol
      gcongr
    _ = (2*C^2*V) * (t.val⁻¹ * z^6) * L^(2*b) := by rw [pow_mul]; ring
    _ = ((D / k) * (z * L^(2*b))) * mixedProfileWeight t := by
      rw [htZ, hweight]
      dsimp [D]
      rw [show z = k * Real.sqrt t.val from rfl]
      field_simp [hk.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right hrat (Real.rpow_nonneg htpos.le _)

/-- The coupled defect has the trial Lipschitz bound once the physical
unitary groups have the full-occupation submass perturbation bound. The
latter bound is the conclusion of
`trialOccupationGroup_sub_le_of_bounded_profiles` on its common graph core. -/
theorem exists_mixedAdjustmentCoupledDefect_sub_le_uniform
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (c : Constants) (base : CollisionData), ∀ K ≥ (0 : ℝ), ∃ e > (0 : ℝ),
        ∀ widths : CollisionData, (∀ d, widths.R d ≤ R d) → widths.Rs ≤ 1/2 →
          let A := withExitRadii base widths
          ∀ {T : ℝ} (G : MixedAdjustmentGroups c T)
          (r s : MixedAdjustmentTrial T) (t : PositiveMassParameter), t.val < e →
          (∀ q v, ‖(G r t).U q v - (G s t).U q v‖ ≤
            |q| * (K * (dist r s * t.val ^ (5/2 : ℝ))) * ‖v‖) →
          |mixedAdjustmentCoupledDefect A c G r t - mixedAdjustmentCoupledDefect A c G s t| ≤
            (physicalMixedAdjustmentSlope A * mixedProfileWeight t) / 4 * dist r s := by
  obtain ⟨R, hR, hRp, hRc, hBudget⟩ := exists_mixedExitBudgetTrialWeight cap hcap
  refine ⟨R, hR, hRp, hRc, fun c base K hK => ?_⟩
  obtain ⟨e₀, he₀, B, C, hB, hC, hIso⟩ := exists_isolatedMixedUniform base c
  obtain ⟨J, hJ, hCorrSub⟩ := exists_norm_fixedTotalMixedDeflectionCorrection_sub_le_uniform base c
  let H := K + J
  let M := 2*C + (2*B+2)*H
  let κ := physicalMixedAdjustmentSlope base
  let δ := min 1 (κ / (4*(M+1)))
  have hH : 0 ≤ H := add_nonneg hK hJ
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hκ : 0 < κ := physicalMixedAdjustmentSlope_pos base
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hκ (by positivity))
  obtain ⟨e₁, he₁, hExit⟩ := hBudget c δ hδ
  refine ⟨min e₀ (min e₁ 1), lt_min he₀ (lt_min he₁ zero_lt_one), ?_⟩
  intro widths hA hRs A T G r s t ht hGroup
  have htpos : 0 < t.val := t.property
  have ht₀ := ht.trans_le (min_le_left e₀ (min e₁ 1))
  have ht₁ := ht.trans_le ((min_le_right e₀ (min e₁ 1)).trans (min_le_left e₁ 1))
  have ht1 : t.val ≤ 1 := (ht.trans_le ((min_le_right e₀ (min e₁ 1)).trans (min_le_right e₁ 1))).le
  let P := physicalRestCentre c t
  let x := mixedAdjustmentIsolated A c r t
  let v := mixedAdjustmentIsolated A c s t
  let y := mixedAdjustmentCorrection A c G r t
  let w := mixedAdjustmentCorrection A c G s t
  let U := mixedProfileWeight t
  let d := dist r s
  let L := 2 * t.val⁻¹ * ‖fixedTotalPhysicalMixedColumnLp A c P‖^2 * mixedDuhamelMeasure.real univ
  have hL : 0 ≤ L := by
    have hV : 0 ≤ mixedDuhamelMeasure.real univ := ENNReal.toReal_nonneg
    dsimp [L]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (inv_nonneg.mpr htpos.le)) (sq_nonneg _)) hV
  have hU : 0 ≤ U := Real.rpow_nonneg htpos.le _
  have hU1 : U ≤ 1 := Real.rpow_le_one htpos.le ht1 (by norm_num)
  have hd : 0 ≤ d := dist_nonneg
  have hLle : L ≤ δ * U := hExit A hA hRs t ht₁
  have hCorr (p : MixedAdjustmentTrial T) : ‖mixedAdjustmentCorrection A c G p t‖ ≤ L := by
    have h := norm_fixedTotalPhysicalMixedDuhamel_le A c (mixedAdjustmentProfile p)
      (continuousOn_mixedAdjustmentProfile p) P (G p t)
      measurable_physicalMixedDeflectionWeight.aestronglyMeasurable (by norm_num : (0 : ℝ) ≤ 2)
      (ae_of_all _ norm_physicalMixedDeflectionWeight_le)
    unfold mixedAdjustmentCorrection fixedTotalMixedDeflectionCorrection
    rw [physicalRestCentre_massParameter, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htpos.le)]
    refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr htpos.le)).trans_eq ?_
    dsimp [L, P]
    ring
  have hy : ‖y‖ ≤ δ*U := (hCorr r).trans hLle
  have hw : ‖w‖ ≤ δ*U := (hCorr s).trans hLle
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδU1 : δ*U ≤ 1 := (mul_le_of_le_one_right hδ.le hU1).trans hδ1
  have hI := hIso t ht₀ r s
  have hv : ‖v‖ ≤ B := (hIso t ht₀ s r).1
  have hX : ‖x-v‖ ≤ C*d := hI.2.trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hd hU1) hC)
  have hYW : ‖y-w‖ ≤ (δ*U)*(H*d) := by
    let ε := K * (d * t.val^(5/2 : ℝ))
    have hε : 0 ≤ ε := mul_nonneg hK
      (mul_nonneg hd (Real.rpow_nonneg htpos.le _))
    have h := hCorrSub widths (mixedAdjustmentProfile r) (mixedAdjustmentProfile s)
      (continuousOn_mixedAdjustmentProfile r) (continuousOn_mixedAdjustmentProfile s) P
      (G r t) (G s t) hε hGroup
    change ‖y-w‖ ≤ _ at h
    dsimp only [P] at h
    rw [physicalRestCentre_massParameter] at h
    have hp : |mixedAdjustmentProfile r t - mixedAdjustmentProfile s t| ≤ d :=
      (mixedAdjustmentProfile_sub_le r s t).trans (mul_le_of_le_one_right hd hU1)
    have hεle : ε ≤ K*d := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right hd (Real.rpow_le_one htpos.le ht1 (by norm_num))) hK
    have hp' : t.val * |mixedAdjustmentProfile r t - mixedAdjustmentProfile s t| ≤ d :=
      (mul_le_of_le_one_left (abs_nonneg _) ht1).trans hp
    have hJle := add_le_add hεle (mul_le_mul_of_nonneg_left hp' hJ)
    have hh : ε + J * (t.val * |mixedAdjustmentProfile r t - mixedAdjustmentProfile s t|) ≤ H*d :=
      hJle.trans_eq (by dsimp [H]; ring)
    refine h.trans ?_
    calc
      _ = L * (ε + J * (t.val * |mixedAdjustmentProfile r t - mixedAdjustmentProfile s t|)) := by
        dsimp [L, P]
        ring
      _ ≤ L * (H*d) := mul_le_mul_of_nonneg_left hh hL
      _ ≤ _ := mul_le_mul_of_nonneg_right hLle (mul_nonneg hH hd)
  change |(‖x+y‖^2 - ‖x‖^2) - (‖v+w‖^2 - ‖v‖^2)| ≤ (κ * U)/4*d
  have hδM : 4*(M+1)*δ ≤ κ := by
    have hh : δ ≤ κ / (4*(M+1)) := min_le_right _ _
    simpa only [mul_comm δ (4*(M+1))] using (le_div_iff₀ (by positivity : 0 < 4*(M+1))).mp hh
  have hMδ : M*δ ≤ κ/4 := by nlinarith only [hδM, hδ.le]
  calc
    _ ≤ 2 * ‖x-v‖ * ‖y‖ + (2 * ‖v‖ + ‖y‖ + ‖w‖) * ‖y-w‖ := coupled_norm_secant_le x v y w
    _ ≤ 2*(C*d)*(δ*U) + (2*B+1+1)*((δ*U)*(H*d)) := by
      gcongr
      · exact hy.trans hδU1
      · exact hw.trans hδU1
    _ = (M*δ)*(U*d) := by dsimp [M]; ring
    _ ≤ (κ/4)*(U*d) := mul_le_mul_of_nonneg_right hMδ (mul_nonneg hU hd)
    _ = _ := by ring

theorem exists_mixedAdjustmentCoupledDefect_sub_le
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (c : Constants) (A : CollisionData), (∀ d, A.R d ≤ R d) → A.Rs ≤ 1/2 →
        ∀ K ≥ (0 : ℝ), ∃ e > (0 : ℝ), ∀ {T : ℝ} (G : MixedAdjustmentGroups c T)
          (r s : MixedAdjustmentTrial T) (t : PositiveMassParameter), t.val < e →
          (∀ q v, ‖(G r t).U q v - (G s t).U q v‖ ≤
            |q| * (K * (dist r s * t.val ^ (5/2 : ℝ))) * ‖v‖) →
          |mixedAdjustmentCoupledDefect A c G r t - mixedAdjustmentCoupledDefect A c G s t| ≤
            (physicalMixedAdjustmentSlope A * mixedProfileWeight t) / 4 * dist r s := by
  obtain ⟨R,ha,hp,hc,h⟩ := exists_mixedAdjustmentCoupledDefect_sub_le_uniform cap hcap
  refine ⟨R,ha,hp,hc,fun c A hA hs K hK => ?_⟩
  obtain ⟨e,he,hsub⟩ := h c A K hK
  exact ⟨e,he,hsub A hA hs⟩

end QG.Scalar.Scattering
