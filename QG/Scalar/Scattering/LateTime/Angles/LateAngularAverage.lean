import QG.Scalar.Scattering.LateTime.Angles.LateAngularTurn
import QG.Scalar.Scattering.LateTime.Groups.LateSphereCancel

/-! Averaging a phase on the pair rest sphere by measure-preserving turns. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private clusterSphere_cis_norm clusterSphere_cis_add clusterSphere_cis_continuous
  from QG.Scalar.Scattering.Clustering.ClusterSphere

private local instance : IsFiniteMeasure phaseTwo :=
  ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩

theorem late_angular_average {t η D L : ℝ} (hη : η ∈ Ioc (0:ℝ) 1)
    (ht : 1 ≤ |t| * η^8) (hD : 0 ≤ D) (hL : 0 ≤ L) (hl : L ≤ D*(|t| * η^3))
    (F : Angle → ℂ) (φ : Angle → ℝ) (hφ : Measurable φ) (hf : Measurable F)
    (hb : ∀ x, ‖F x‖ ≤ D) (hd : ∀ x y, ‖F x-F y‖ ≤ L*‖x.val-y.val‖)
    (hg : ∀ x, F x ≠ 0 → ∃ v : Space3, ‖v‖ ≤ 2 ∧
      η^2 ≤ ‖v‖^2 - ⟪v,x.val⟫_ℝ^2 ∧
      ∀ y : Angle, |φ y-φ x-⟪v,y.val-x.val⟫_ℝ| ≤ η⁻¹*‖y.val-x.val‖^2) :
    ‖∫ x, cis (-t*φ x)*F x ∂phaseTwo‖ ≤ 64*phaseTwo.real univ*D*η := by
  let δ := (|t| * η^2)⁻¹
  have hTpos : 0 < |t| := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h (pow_nonneg hη.1.le _)))
      (zero_lt_one.trans_le ht)
  have hden : 0 < |t| * η^2 := mul_pos hTpos (pow_pos hη.1 _)
  have hδpos : 0 < δ := inv_pos.mpr hden
  have hδ6 : δ ≤ η^6 := by
    dsimp only [δ]
    rw [← one_div]
    exact (div_le_iff₀ hden).mpr (ht.trans_eq (by ring))
  have hδ4 : δ ≤ η^4 := hδ6.trans
    (pow_le_pow_of_le_one hη.1.le hη.2 (by decide : 4 ≤ 6))
  have hδ : δ ∈ Ioc (0:ℝ) 1 :=
    ⟨hδpos, hδ4.trans (pow_le_one₀ hη.1.le hη.2)⟩
  have hscale : |t| * η^2*δ = 1 := mul_inv_cancel₀ hden.ne'
  have hphaseScale : |t| * δ = (η^2)⁻¹ := by
    rw [← one_div, eq_div_iff (pow_pos hη.1 2).ne']
    linear_combination hscale
  have hInv : 1 ≤ η⁻¹ := by
    rw [← one_div, le_div_iff₀ hη.1, one_mul]
    exact hη.2
  have hPhaseBudget : |t| * (24*δ^2*η⁻¹) ≤ 24*η := by
    calc
      _ = (|t| * δ)*(24*δ*η⁻¹) := by ring
      _ ≤ (|t| * δ)*(24*η^4*η⁻¹) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ4 (by norm_num))
            (inv_nonneg.mpr hη.1.le))
          (mul_nonneg (abs_nonneg _) hδpos.le)
      _ = _ := by
        rw [hphaseScale]
        field_simp [hη.1.ne']
  obtain ⟨S, hSMeas, hS, hDist, hTurn⟩ := late_angular_turn hδ
  let H (x : Angle) := cis (-t*φ x)*F x
  let G (z : Angle × Angle) := H (S z.1 z.2)
  let B (_ : Angle) := 32*D*η
  have hH : Measurable H :=
    (clusterSphere_cis_continuous.measurable.comp (hφ.const_mul (-t))).mul hf
  have hHnorm (x : Angle) : ‖H x‖ ≤ D := by
    simpa only [H,norm_mul,clusterSphere_cis_norm,one_mul] using hb x
  have hG : Measurable G := hH.comp hSMeas
  have hGI : Integrable G (phaseTwo.prod phaseTwo) :=
    Integrable.of_bound hG.aestronglyMeasurable D (.of_forall fun z => hHnorm (S z.1 z.2))
  have hI (a : Angle) : (∫ x, G (a,x) ∂phaseTwo) = ∫ x, H x ∂phaseTwo := by
    calc
      _ = ∫ x, H x ∂Measure.map (S a) phaseTwo :=
        (integral_map (hS a).measurable.aemeasurable
          ((hS a).map_eq.symm ▸ hH.aestronglyMeasurable)).symm
      _ = _ := by rw [(hS a).map_eq]
  have hAmp (a x : Angle) : ‖F (S a x) - F x‖ ≤ 4*D*η := by
    calc
      _ ≤ L*‖(S a x).val-x.val‖ := hd _ _
      _ ≤ L*(4*δ) := mul_le_mul_of_nonneg_left (hDist a x) hL
      _ ≤ (D*(|t| * η^3))*(4*δ) := mul_le_mul_of_nonneg_right hl (by positivity)
      _ = 4*D*η*(|t| * η^2*δ) := by ring
      _ = _ := by rw [hscale,mul_one]
  have hModel (x : Angle) : ∃ (w : Space3) (z : ℂ), ‖z‖ ≤ ‖w‖ * B x ∧
      ∀ a : Angle, ‖G (a,x) - cis ⟪w,a.val⟫_ℝ * z‖ ≤ B x := by
    by_cases hx : F x = 0
    · refine ⟨0, 0, by simp, fun a => ?_⟩
      have h := hAmp a x
      rw [hx, sub_zero] at h
      simpa only [G,H,mul_zero,sub_zero,norm_mul,clusterSphere_cis_norm,one_mul] using
        h.trans (show 4*D*η ≤ B x by dsimp only [B]; nlinarith only [mul_nonneg hD hη.1.le])
    obtain ⟨v, hv, hfloor, hTaylor⟩ := hg x hx
    obtain ⟨w, hw, hTurnError⟩ := hTurn x v
    let w' := (-t*δ) • w
    have hwFloor : η ≤ ‖w‖ :=
      (sq_le_sq₀ hη.1.le (norm_nonneg _)).mp (hfloor.trans_eq hw.symm)
    have hw' : ‖w'‖ = (η^2)⁻¹ * ‖w‖ := by
      dsimp only [w']
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos hδpos,hphaseScale]
    have hwScale : 1 ≤ ‖w'‖*η := by
      rw [hw',mul_assoc,inv_mul_eq_div,le_div_iff₀ (pow_pos hη.1 _),one_mul,pow_two]
      exact mul_le_mul_of_nonneg_right hwFloor hη.1.le
    refine ⟨w', H x, ?_, fun a => ?_⟩
    · calc
        ‖H x‖ ≤ D := hHnorm x
        _ = D*1 := (mul_one _).symm
        _ ≤ D*(‖w'‖*η) := mul_le_mul_of_nonneg_left hwScale hD
        _ = ‖w'‖*(D*η) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp only [B]; nlinarith only [mul_nonneg hD hη.1.le]) (norm_nonneg _)
    have hTaylor' : |φ (S a x)-φ x-δ*⟪w,a.val⟫_ℝ| ≤ 24*δ^2*η⁻¹ := by
      calc
        _ = |(φ (S a x)-φ x-⟪v,(S a x).val-x.val⟫_ℝ) +
            (⟪v,(S a x).val-x.val⟫_ℝ-δ*⟪w,a.val⟫_ℝ)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ η⁻¹*(4*δ)^2 + 4*δ^2*2 := add_le_add
          ((hTaylor _).trans (mul_le_mul_of_nonneg_left
            ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hDist a x))
            (inv_nonneg.mpr hη.1.le)))
          ((hTurnError a).trans (mul_le_mul_of_nonneg_left hv (by positivity)))
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left hInv (show 0 ≤ 8*δ^2 by positivity)
          nlinarith only [h]
    have hPhase : |(-t)*φ (S a x) - (⟪w',a.val⟫_ℝ + -t*φ x)| ≤ 24*η := by
      dsimp only [w']
      rw [real_inner_smul_left,show -t*φ (S a x) - ((-t*δ)*⟪w,a.val⟫_ℝ + -t*φ x) =
        -t*(φ (S a x)-φ x-δ*⟪w,a.val⟫_ℝ) by ring,abs_mul,abs_neg]
      exact (mul_le_mul_of_nonneg_left hTaylor' (abs_nonneg _)).trans hPhaseBudget
    dsimp only [G,H]
    rw [← mul_assoc,← clusterSphere_cis_add]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (cis (-t*φ (S a x))*F x) _).trans ?_
    rw [← mul_sub,← sub_mul,norm_mul,norm_mul,clusterSphere_cis_norm,one_mul]
    have hcis := (late_cis_difference (-t*φ (S a x)) (⟪w',a.val⟫_ℝ + -t*φ x)).trans hPhase
    exact (add_le_add (hAmp a x) (mul_le_mul hcis (hb x) (norm_nonneg _)
      (mul_nonneg (by norm_num) hη.1.le))).trans
      (by dsimp only [B]; nlinarith only [mul_nonneg hD hη.1.le])
  refine (late_sphere_cancel hGI hI (integrable_const (32*D*η)) (.of_forall hModel)).trans_eq ?_
  simp only [integral_const,smul_eq_mul]
  ring

end QG.Scalar.Scattering
