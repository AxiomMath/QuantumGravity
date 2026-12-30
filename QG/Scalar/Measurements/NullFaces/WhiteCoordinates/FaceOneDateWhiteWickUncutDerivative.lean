import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickDifferential

noncomputable section
open Filter Set
open scoped Classical ContDiff Topology
open QG.ScalarModel QG.Boson
open QG.Scalar.Evaporation.TerminalActualShearJets

namespace QG.Scalar.Laboratory

open private LegWeights WeightedShell scaleLegs scaleLegs_apply weightedRadius shapeSymbol
  shapeSymbol_contDiffAt shapeSymbol_fderiv_le uncutWhiteSymbol_scaleLegs
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearRatioJets

set_option maxHeartbeats 900000

private theorem wick_uncut_normalized_fderiv_le (c : Constants) {M : ℝ} (hM : 0 ≤ M) (n : ℕ) :
    ∃ C ≥ 0, ∀ (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ (k : Shell 3),
      (∀ j, δ ≤ ‖k j‖ ∧ ‖k j‖ ≤ M) → ∀ (a : Spins 3),
      ‖iteratedFDeriv ℝ n (fun l => uncutWhiteSymbol c l a) k‖ ≤
        C * δ⁻¹ ^ (n + 2) := by
  obtain ⟨C, hC, hBound⟩ := shapeSymbol_fderiv_le c n
  refine ⟨3 * M * C, by positivity, fun δ hδ hδ₁ k hk a => ?_⟩
  let ρ : LegWeights := fun j => ‖k j‖
  let R := ∑ j, ρ j
  let α : LegWeights := fun j => ρ j / R
  let β : LegWeights := fun j => (ρ j)⁻¹
  let z := scaleLegs β k
  let A := R / Real.sqrt (∏ j, ρ j)
  let F := fun x : WeightedShell => shapeSymbol c x a
  have hρ (j : Fin 3) : 0 < ρ j := hδ.trans_le (hk j).1
  have hR : 0 < R := Finset.sum_pos (fun j _ => hρ j) Finset.univ_nonempty
  have hz (j : Fin 3) : ‖z j‖ = 1 := by
    change ‖scaleLegs β k j‖ = 1
    rw [scaleLegs_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hρ j).le)]
    exact inv_mul_cancel₀ (hρ j).ne'
  have hSum : (∑ j, α j) = 1 := by
    change (∑ j, ρ j / R) = 1
    rw [← Finset.sum_div, div_self hR.ne']
  have hAlpha : ‖α‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonempty α).mpr
    intro j
    rw [Real.norm_of_nonneg (div_nonneg (hρ j).le hR.le), ← hSum]
    exact Finset.single_le_sum (fun i _ => div_nonneg (hρ i).le hR.le) (Finset.mem_univ j)
  have hRadius : weightedRadius (α, z) = 1 := by
    change (∑ j, α j * ‖z j‖) = 1
    simpa only [hz, mul_one] using hSum
  have hF : ContDiffAt ℝ ∞ F (α, z) :=
    shapeSymbol_contDiffAt c a (fun j => norm_ne_zero_iff.mp ((hz j).trans_ne one_ne_zero))
      (hRadius.trans_ne one_ne_zero)
  let L : Shell 3 →L[ℝ] WeightedShell := (0 : Shell 3 →L[ℝ] LegWeights).prod (scaleLegs β)
  let y : WeightedShell := (α, 0)
  have hAffine (l : Shell 3) : y + L l = (α, scaleLegs β l) := by
    change (α + 0, 0 + scaleLegs β l) = _
    rw [add_zero, zero_add]
  have hFL : ContDiffAt ℝ ∞ F (y + L k) := by rwa [hAffine]
  have hLocal : (fun l => uncutWhiteSymbol c l a) =ᶠ[𝓝 k]
      (fun l => A • F (y + L l)) := by
    have hNear : ∀ᶠ l : Shell 3 in 𝓝 k, ∀ j, scaleLegs β l j ≠ 0 :=
      Filter.eventually_all.mpr fun j => by
        have hc : ContinuousAt (fun l => scaleLegs β l j) k :=
          ((continuous_apply j).comp (scaleLegs β).continuous).continuousAt
        exact hc.tendsto.eventually (eventually_ne_nhds
          (norm_ne_zero_iff.mp ((hz j).trans_ne one_ne_zero)))
    filter_upwards [hNear] with l hl
    have hInverse : scaleLegs ρ (scaleLegs β l) = l := by
      funext j
      rw [scaleLegs_apply, scaleLegs_apply, smul_smul, show ρ j * β j = 1 from mul_inv_cancel₀ (hρ j).ne',
        one_smul]
    have he := uncutWhiteSymbol_scaleLegs c a ρ hρ (scaleLegs β l) hl
    rw [hInverse] at he
    rw [hAffine]
    exact he
  have hComp : ContDiffAt ℝ ∞ (fun l => F (y + L l)) k :=
    ContDiffAt.comp (g := F) (f := fun l => y + L l) k hFL
      (contDiffAt_const.add L.contDiff.contDiffAt)
  have hL : ‖L‖ ≤ δ⁻¹ := by
    apply L.opNorm_le_bound (inv_nonneg.mpr hδ.le)
    intro u
    change ‖((0 : LegWeights), scaleLegs β u)‖ ≤ δ⁻¹ * ‖u‖
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    change ‖scaleLegs β u‖ ≤ δ⁻¹ * ‖u‖
    apply (pi_norm_le_iff_of_nonempty _).mpr
    intro j
    rw [scaleLegs_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hρ j).le)]
    exact mul_le_mul ((inv_le_inv₀ (hρ j) hδ).mpr (hk j).1) (norm_le_pi_norm _ j)
      (norm_nonneg _) (inv_nonneg.mpr hδ.le)
  have hALe : A ≤ 3 * M * δ⁻¹ ^ 2 := by
    have hRLe : R ≤ 3 * M := by
      change (∑ j, ‖k j‖) ≤ 3 * M
      rw [Fin.sum_univ_three]
      linarith [(hk 0).2, (hk 1).2, (hk 2).2]
    have hP : δ ^ 4 ≤ ∏ j, ρ j := by
      calc
        δ ^ 4 = δ ^ 3 * δ := rfl
        _ ≤ δ ^ 3 := mul_le_of_le_one_right (by positivity) hδ₁
        _ = ∏ _ : Fin 3, δ := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hδ.le) (fun j _ => (hk j).1)
    have hS : δ ^ 2 ≤ Real.sqrt (∏ j, ρ j) := by
      apply (Real.le_sqrt (by positivity) (Finset.prod_nonneg fun j _ => (hρ j).le)).mpr
      simpa only [← pow_mul] using hP
    calc
      A ≤ (3 * M) / Real.sqrt (∏ j, ρ j) :=
        div_le_div_of_nonneg_right hRLe (Real.sqrt_nonneg _)
      _ ≤ (3 * M) / δ ^ 2 := by
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hS
      _ = _ := by rw [div_eq_mul_inv, inv_pow]
  rw [(hLocal.iteratedFDeriv ℝ n).eq_of_nhds,
    iteratedFDeriv_const_smul_apply' (hComp.of_le (by simp)), norm_smul,
    Real.norm_of_nonneg (div_nonneg hR.le (Real.sqrt_nonneg _))]
  have hFD : ‖iteratedFDeriv ℝ n F (α, z)‖ ≤ C := hBound (α, z) hSum hAlpha hz a
  have hAffineBound := wick_fderiv_affine_le L y k n hFL
  rw [hAffine] at hAffineBound
  have hBound' : ‖iteratedFDeriv ℝ n (fun l => F (y + L l)) k‖ ≤ C * δ⁻¹ ^ n :=
    hAffineBound.trans
      (mul_le_mul hFD (pow_le_pow_left₀ (norm_nonneg _) hL _) (by positivity) hC)
  calc
    _ ≤ (3 * M * δ⁻¹ ^ 2) * (C * δ⁻¹ ^ n) :=
      mul_le_mul hALe hBound' (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_add]; ring

/-- Full derivative of the literal uncut coefficient, uniform in the
smallest ratio and in the overall physical radius. -/
theorem oneDate_whiteWick_uncut_fderiv_le (c : Constants) {M : ℝ} (hM : 0 ≤ M) (n : ℕ) :
    ∃ C ≥ 0, ∀ (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ (r : ℝ), 0 < r →
      ∀ (k : Shell 3), (∀ j, δ * r ≤ ‖k j‖ ∧ ‖k j‖ ≤ M * r) → ∀ (a : Spins 3),
      ‖iteratedFDeriv ℝ n (fun l => uncutWhiteSymbol c l a) k‖ ≤
        C * δ⁻¹ ^ (n + 2) * r ^ (-1 / 2 - (n : ℝ)) := by
  obtain ⟨C, hC, hBound⟩ := wick_uncut_normalized_fderiv_le c hM n
  refine ⟨C, hC, fun δ hδ hδ₁ r hr k hk a => ?_⟩
  let L : Shell 3 →L[ℝ] Shell 3 := r⁻¹ • ContinuousLinearMap.id ℝ _
  let z := L k
  have hz (j : Fin 3) : δ ≤ ‖z j‖ ∧ ‖z j‖ ≤ M := by
    change δ ≤ ‖(r⁻¹ • k) j‖ ∧ ‖(r⁻¹ • k) j‖ ≤ M
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul]
    exact ⟨(le_div_iff₀ hr).mpr (hk j).1, (div_le_iff₀ hr).mpr (hk j).2⟩
  have hz₀ (j : Fin 3) : z j ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hz j).1)
  let F := fun l : Shell 3 => uncutWhiteSymbol c l a
  have hs : ContDiffAt ℝ ∞ F z := uncutWhiteSymbol_contDiffAt c a hz₀
  have hComp : ContDiffAt ℝ ∞ (fun l => F (L l)) k :=
    ContDiffAt.comp (f := L) (g := F) k hs L.contDiff.contDiffAt
  have hLocal : F =ᶠ[𝓝 k] fun l => (r ^ (-1/2 : ℝ)) • F (L l) := by
    have hNear : ∀ᶠ l : Shell 3 in 𝓝 k, ∀ j, (L l) j ≠ 0 :=
      Filter.eventually_all.mpr fun j => by
        have hc : ContinuousAt (fun l => L l j) k :=
          ((continuous_apply j).comp L.continuous).continuousAt
        exact hc.tendsto.eventually (eventually_ne_nhds (hz₀ j))
    filter_upwards [hNear] with l hl
    have hScale : r • L l = l := by
      change r • r⁻¹ • l = l
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    simpa only [F, hScale] using uncutWhiteSymbol_dilation c hr (L l) hl a
  have hL : ‖L‖ ≤ r⁻¹ := by
    apply L.opNorm_le_bound (inv_nonneg.mpr hr.le)
    intro u
    change ‖r⁻¹ • u‖ ≤ r⁻¹ * ‖u‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  have hAff := wick_fderiv_affine_le L 0 k n (f := F) (by simpa only [zero_add] using hs)
  simp only [zero_add] at hAff
  have hApprox := hAff.trans
    (mul_le_mul (hBound δ hδ hδ₁ z hz a) (pow_le_pow_left₀ (norm_nonneg _) hL _)
      (by positivity) (by positivity))
  rw [(hLocal.iteratedFDeriv ℝ n).eq_of_nhds,
    iteratedFDeriv_const_smul_apply' (hComp.of_le (by simp)), norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
  refine (mul_le_mul_of_nonneg_left hApprox (Real.rpow_nonneg hr.le _)).trans_eq ?_
  rw [show (-1/2-(n : ℝ)) = -1/2 + -(n : ℝ) by ring, Real.rpow_add hr,
    Real.rpow_neg hr.le, Real.rpow_natCast, inv_pow]
  ring

end QG.Scalar.Laboratory
