import QG.Scalar.Scattering.LateTime.Angles.LateShellMap
import QG.Scalar.Scattering.LateTime.Angles.LateRestBoost

/-! Cartesian jets of the laboratory rest-spin transport and log mass. -/

noncomputable section

open Set
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Canonical.LogMass

open private lateShellMap_total_lipschitz lateShellMap_total_smooth lateShellReverse
  lateShellReverse_future lateShellReverse_mass from QG.Scalar.Scattering.LateTime.Angles.LateShellMap
open private lateSpinMassSq lateSpinMassSq_smooth lateSpin_mass_eq lateSpin_mass_smoothAt
  lateSpin_compact_jet lateSpin_total_unit from QG.Scalar.Scattering.LateTime.Angles.LateSpinJet
open private shell_leg_norm_le_total from QG.Scalar.Scattering.Collision.Occupation.MarkedPointwise

private theorem lateLabSpin_log_jet (r : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ q : Shell r,
      total q ∈ futureCone → (total q).1 ≤ 1 → δ ≤ invariantMass (total q) →
      (∀ a, q a ≠ 0) →
      (let f := fun z : Shell r => Real.log (invariantMass (total z))
       ContDiffAt ℝ 1 f q ∧ ‖fderiv ℝ f q‖ ≤ B / δ ^ 2) := by
  obtain ⟨B, hB, hSqJet⟩ := lateSpin_compact_jet lateSpinMassSq_smooth
  refine ⟨B * r, by positivity, ?_⟩
  intro δ hδ q hP hE hm hn
  let M := invariantMass (total q)
  let S := lateSpinMassSq ∘ (total : Shell r → Four)
  have hM : 0 < M := hδ.1.trans_le hm
  have hTot := lateShellMap_total_smooth hn
  have hDiff : ContDiffAt ℝ 1 (fun z : Shell r => invariantMass (total z)) q :=
    (lateSpin_mass_smoothAt hP).comp q hTot
  have hSq : 0 < S q := by
    change 0 < lateSpinMassSq (total q)
    rw [lateSpinMassSq, ← invariantMass_sq_of_future (total q) hP]
    exact sq_pos_of_pos hM
  have hTot' : ‖fderiv ℝ (total : Shell r → Four) q‖ ≤ (r : ℝ) := by
    simpa only [NNReal.coe_natCast] using
      norm_fderiv_le_of_lipschitz ℝ (x₀ := q) (lateShellMap_total_lipschitz r)
  have hS : ‖fderiv ℝ S q‖ ≤ B * r := by
    rw [((lateSpinMassSq_smooth.differentiable one_ne_zero _).hasFDerivAt.comp q
      (hTot.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hSqJet _ (lateSpin_total_unit hP hE)).2 hTot' (norm_nonneg _) hB)
  have hDS : HasFDerivAt S (fderiv ℝ S q) q :=
    (lateSpinMassSq_smooth.contDiffAt.comp q hTot).differentiableAt one_ne_zero |>.hasFDerivAt
  have hDM : HasFDerivAt (fun z : Shell r => invariantMass (total z))
      ((1 / (2 * M)) • fderiv ℝ S q) q := by
    simpa only [lateSpin_mass_eq, S, M, Function.comp_apply] using hDS.sqrt hSq.ne'
  refine ⟨hDiff.log hM.ne', ?_⟩
  rw [(hDM.log hM.ne').fderiv]
  change ‖M⁻¹ • ((1 / (2 * M)) • fderiv ℝ S q)‖ ≤ _
  rw [smul_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hInv : M⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ.1 hm
  have hHalf : 1 / (2 * M) ≤ δ⁻¹ := by
    rw [← one_div δ]
    exact div_le_div_of_nonneg_left zero_le_one hδ.1 (by linarith)
  calc
    _ ≤ (δ⁻¹ * δ⁻¹) * (B * r) :=
      mul_le_mul (mul_le_mul hInv hHalf (div_nonneg zero_le_one (by positivity))
        (inv_nonneg.mpr hδ.1.le)) hS (norm_nonneg _) (mul_nonneg
          (inv_nonneg.mpr hδ.1.le) (inv_nonneg.mpr hδ.1.le))
    _ = B * r / δ ^ 2 := by simp only [div_eq_mul_inv]; ring

/-- Uniform Cartesian first jets of log invariant mass and each laboratory
rest-spin coefficient on a positive mass and leg floor. -/
theorem late_lab_spin_jet (r : ℕ) :
    ∃ b : ℕ, ∃ C ≥ (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ q : Shell r,
      total q ∈ futureCone → (total q).1 ≤ 1 → δ ≤ invariantMass (total q) →
      (∀ a, δ ≤ ‖q a‖) →
      (let f := fun z : Shell r => Real.log (invariantMass (total z))
       ContDiffAt ℝ 1 f q ∧ ‖fderiv ℝ f q‖ ≤ C / δ ^ b) ∧
      ∀ i j, (let g := fun z : Shell r => lateRestSpin (total z) z i j
              ContDiffAt ℝ 1 g q ∧ ‖g q‖ ≤ C / δ ^ b ∧ ‖fderiv ℝ g q‖ ≤ C / δ ^ b) := by
  obtain ⟨b, J, hJ, hSpin⟩ := late_spin_jet r
  obtain ⟨B, hB, hLog⟩ := lateLabSpin_log_jet r
  let L : NNReal := max (r : NNReal) 1
  let C := max 1 (max B (J * L))
  refine ⟨max 2 b, C, zero_le_one.trans (le_max_left _ _), ?_⟩
  intro δ hδ q hP hE hm hLeg
  have hWiden {D : ℝ} {k : ℕ} (hD : 0 ≤ D) (hDC : D ≤ C) (hk : k ≤ max 2 b) :
      D / δ ^ k ≤ C / δ ^ max 2 b :=
    (div_le_div_of_nonneg_left hD (pow_pos hδ.1 _)
      (pow_le_pow_of_le_one hδ.1.le hδ.2 hk)).trans
        (div_le_div_of_nonneg_right hDC (pow_nonneg hδ.1.le _))
  have hN (a : Fin r) : q a ≠ 0 := norm_pos_iff.mp (hδ.1.trans_le (hLeg a))
  obtain ⟨hf, hf'⟩ := hLog δ hδ q hP hE hm hN
  refine ⟨⟨hf, hf'.trans (hWiden hB ((le_max_left _ _).trans (le_max_right _ _))
    (le_max_left _ _))⟩, ?_⟩
  let G := fun z : Shell r => (lateShellReverse (total z), z)
  have hTot := lateShellMap_total_smooth hN
  have hG : ContDiffAt ℝ 1 G q :=
    ((contDiffAt_fst.comp q hTot).prodMk (contDiffAt_snd.comp q hTot).neg).prodMk contDiffAt_id
  have hLip : LipschitzWith L G := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hRev : ‖lateShellReverse (total x) - lateShellReverse (total y)‖ = ‖total x - total y‖ := by
      simp only [lateShellReverse, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, neg_sub_neg, norm_sub_rev]
    rw [dist_eq_norm, dist_eq_norm]
    change max ‖lateShellReverse (total x) - lateShellReverse (total y)‖ ‖x - y‖ ≤ _
    rw [hRev]
    refine max_le (((lateShellMap_total_lipschitz r).norm_sub_le x y).trans ?_) ?_
    · exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left _ _)) (norm_nonneg _)
    · have hL : (1 : ℝ) ≤ L := by
        exact_mod_cast (show (1 : NNReal) ≤ L from le_max_right _ _)
      exact le_mul_of_one_le_left (norm_nonneg _) hL
  have hG' := norm_fderiv_le_of_lipschitz ℝ (x₀ := q) hLip
  have hR := lateShellReverse_future hP
  have hLeg' (a : Fin r) : ‖q a‖ ∈ Icc δ 1 := ⟨hLeg a, (shell_leg_norm_le_total q a).trans hE⟩
  intro i j
  let F := fun z : Four × Shell r => fixedTotalSpinCoeff z.1 z.2 i j
  obtain ⟨hs, hs'⟩ := hSpin hδ hR hE (by rwa [lateShellReverse_mass]) hLeg' i j
  change ContDiffAt ℝ 1 F (G q) at hs
  change ‖fderiv ℝ F (G q)‖ ≤ J / δ ^ b at hs'
  change ContDiffAt ℝ 1 (F ∘ G) q ∧ ‖F (G q)‖ ≤ _ ∧ ‖fderiv ℝ (F ∘ G) q‖ ≤ _
  refine ⟨hs.comp q hG, (norm_fixedTotalSpinCoeff_le_one hR hN i j).trans ?_, ?_⟩
  · exact (by simp : (1 : ℝ) = 1 / δ ^ (0 : ℕ)) ▸
      hWiden zero_le_one (le_max_left _ _) (Nat.zero_le _)
  rw [((hs.differentiableAt one_ne_zero).hasFDerivAt.comp q
    (hG.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
  calc
    _ ≤ ‖fderiv ℝ F (G q)‖ * ‖fderiv ℝ G q‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (J / δ ^ b) * L := mul_le_mul hs' hG' (norm_nonneg _) (div_nonneg hJ (pow_nonneg hδ.1.le _))
    _ = (J * L) / δ ^ b := by ring
    _ ≤ C / δ ^ max 2 b := hWiden (mul_nonneg hJ L.coe_nonneg)
      ((le_max_right _ _).trans (le_max_right _ _)) (le_max_right _ _)

end QG.Scalar.Scattering
