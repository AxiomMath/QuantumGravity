import QG.Scalar.Scattering.Collision.Generators.OrdinaryBalancedSchur
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationWeightedPairing

/-! Balanced Schur rows for the ordinary block on the physical occupation fibres. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel

open private balanced_fibre_constant massBalance_inv from QG.Scalar.Scattering.Collision.Generators.OrdinaryBalancedSchur
open private measurable_mixedFibreDensity mixedFibreDensity_perm from QG.Scalar.Scattering.Collision.Mixed.MixedFibrePairing

private theorem fixedTotal_balanced_rows (a b : ℕ) (N : KernelRS (2+a) (2+b))
    (i : Spins (2+a)) (j : Spins (2+b)) {D B : ℝ} (hB : 0 ≤ B)
    (hpoint : ∀ p q, total p = total q → (total p).1 ≤ D →
      ‖N p q i j‖ * invariantMass (total p)^(a+b) ≤ B)
    (Q : Four) (hQD : Q.1 ≤ D) :
    (∀ᵐ p ∂occupationFibreMeasure a Q,
      (∫⁻ q, ENNReal.ofReal (‖N p q i j‖ * ordinaryMassBalance a b (p,q))
        ∂occupationFibreMeasure b Q) ≤ ENNReal.ofReal B * occupationRestMeasure b univ) ∧
    (∀ᵐ q ∂occupationFibreMeasure b Q,
      (∫⁻ p, ENNReal.ofReal (‖N p q i j‖ * (ordinaryMassBalance a b (p,q))⁻¹)
        ∂occupationFibreMeasure a Q) ≤ ENNReal.ofReal B * occupationRestMeasure a univ) := by
  by_cases hQ : Q ∈ futureCone
  · constructor
    · filter_upwards [ae_occupationFibreMeasure_total a Q] with p hp
      simp only [ordinaryMassBalance, hp]
      apply balanced_fibre_constant Q hQ hB
      filter_upwards [ae_occupationFibreMeasure_total b Q] with q hq
      simpa only [hp] using hpoint p q (hp.trans hq.symm) (hp.symm ▸ hQD)
    · filter_upwards [ae_occupationFibreMeasure_total b Q] with q hq
      rw [lintegral_congr_ae (g := fun p => ENNReal.ofReal
        (‖N p q i j‖ * ordinaryMassBalance b a (q,p))) (by
          filter_upwards [ae_occupationFibreMeasure_total a Q] with p hp
          simp only [ordinaryMassBalance, hp, hq, massBalance_inv])]
      simp only [ordinaryMassBalance, hq]
      apply balanced_fibre_constant Q hQ hB
      filter_upwards [ae_occupationFibreMeasure_total a Q] with p hp
      simpa only [hp, add_comm a b] using hpoint p q (hp.trans hq.symm) (hp.symm ▸ hQD)
  · have hz (k : ℕ) : occupationFibreMeasure k Q = 0 := by
      ext S hS
      change occupationFibreMeasure k Q S = 0
      rw [← lintegral_indicator_one hS,
        lintegral_occupationFibreMeasure k Q (measurable_one.indicator hS)]
      exact occupationFibreIntegral_eq_zero_outside k hQ _
    simp only [hz, ae_zero, Filter.eventually_bot, and_self]

private theorem fixedTotal_active_energy_budget (a n : ℕ) {P : Four} (hP : P ∈ futureCone)
    (u : FixedTotalOccupationSum P hP) (C : ℝ≥0∞) :
    let d := Fintype.card (Fin (2+a) ↪ Fin (2+(a+n)))
    (d : ℝ≥0∞) * (∫⁻ p, (C * ENNReal.ofReal (activeEnergyProduct (spectatorActiveShell a n p))) *
      mixedFibreDensity (fixedTotalOccupationSumWave u (a+n)) p ∂occupationFibreMeasure (a+n) P) ≤
      C * ENNReal.ofReal (P.1^(2+a)) * ENNReal.ofReal (‖u (a+n)‖^2) := by
  intro d
  let F := mixedFibreDensity (fixedTotalOccupationSumWave u (a+n))
  let e (p : Shell (2+a)) := ENNReal.ofReal (activeEnergyProduct p)
  have hF : Measurable F :=
    measurable_mixedFibreDensity (measurable_fixedTotalOccupationWave (u (a+n)))
  have he : Measurable e := continuous_activeEnergyProduct.measurable.ennreal_ofReal
  let G (p : Shell (2+(a+n))) := e (spectatorActiveShell a n p) * F p
  have hG : Measurable G := (he.comp (measurable_spectatorActiveShell a n)).mul hF
  simp_rw [mul_assoc C]
  change (d : ℝ≥0∞) * (∫⁻ p, C * G p ∂occupationFibreMeasure (a+n) P) ≤ _
  rw [lintegral_const_mul _ hG, mul_left_comm (d : ℝ≥0∞)]
  exact mul_le_mul' le_rfl (by
    exact (lintegral_fixedTotal_active_energy_product_le a n hP hF
      (mixedFibreDensity_perm (fixedTotalOccupationWave_perm (u (a+n))))).trans_eq
        (congrArg (ENNReal.ofReal (P.1^(2+a)) * ·) (fixedTotalOccupationWave_norm (u (a+n)))))

set_option maxHeartbeats 850000 in
private theorem fixedTotal_balanced_entry (M : BlockLaw) (a b n : ℕ)
    (N : KernelRS (2+a) (2+b)) (i : Spins (2+a)) (j : Spins (2+b))
    (hN : Measurable (fun z : Shell (2+a) × Shell (2+b) => N z.1 z.2 i j))
    (hm : Measurable (fun z : Shell (2+a) × Shell (2+b) => M (2+a) (2+b) z.1 z.2 i j))
    (heq : ∀ p q, M (2+a) (2+b) p q i j =
      N p q i j * (Real.sqrt (activeEnergyProduct p) * Real.sqrt (activeEnergyProduct q) : ℝ))
    {D B : ℝ} (hB : 0 ≤ B)
    (hpoint : ∀ p q, total p = total q → (total p).1 ≤ D →
      ‖N p q i j‖ * invariantMass (total p)^(a+b) ≤ B)
    {P : Four} (hP : P ∈ futureCone) (hPD : P.1 ≤ D) (u v : FixedTotalOccupationSum P hP) :
    let f := fixedTotalEntry M a b n (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v) i j
    let μ := fixedTotalSpectatorMeasure a b n P
    let da := Fintype.card (Fin (2+a) ↪ Fin (2+(a+n)))
    let db := Fintype.card (Fin (2+b) ↪ Fin (2+(b+n)))
    let C := ENNReal.ofReal B * occupationRestMeasure b univ
    let E := ENNReal.ofReal B * occupationRestMeasure a univ
    Integrable f μ ∧
      (da : ℝ≥0∞)^(1/2 : ℝ) * (db : ℝ≥0∞)^(1/2 : ℝ) *
        (∫⁻ z, ‖f z‖ₑ ∂μ) ≤
      (C * ENNReal.ofReal (P.1^(2+a)) * ENNReal.ofReal (‖u (a+n)‖^2))^(1/2 : ℝ) *
        (E * ENNReal.ofReal (P.1^(2+b)) * ENNReal.ofReal (‖v (b+n)‖^2))^(1/2 : ℝ) := by
  intro f μ da db C E
  let Z := Shell (2+a) × Shell (2+b)
  let θ := ordinaryMassBalance a b
  let W (z : Z) := ‖N z.1 z.2 i j‖
  let e {r : ℕ} (p : Shell r) := activeEnergyProduct p
  let K (z : Z) := ENNReal.ofReal (W z * θ z * e z.1)
  let L (z : Z) := ENNReal.ofReal (W z * (θ z)⁻¹ * e z.2)
  let U := fixedTotalOccupationSumWave u
  let V := fixedTotalOccupationSumWave v
  have hθ (z : Z) : 0 < θ z := positive_ordinaryMassBalance a b z
  have he {r : ℕ} : Measurable (e (r := r)) := continuous_activeEnergyProduct.measurable
  have hW : Measurable W := hN.norm
  have hW₀ (z : Z) : 0 ≤ W z := norm_nonneg _
  have hp := measurable_ordinaryMassBalance a b
  have hk : Measurable K := ((hW.mul hp).mul (he.comp measurable_fst)).ennreal_ofReal
  have hl : Measurable L := ((hW.mul hp.inv).mul (he.comp measurable_snd)).ennreal_ofReal
  have hfactor (p : Shell (2+a)) (q : Shell (2+b)) :
      ‖M (2+a) (2+b) p q i j‖ₑ ≤ K (p,q) ^ (1/2 : ℝ) * L (p,q) ^ (1/2 : ℝ) := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    dsimp only [K, L]
    have hK₀ : 0 ≤ W (p,q) * θ (p,q) * e p :=
      mul_nonneg (mul_nonneg (hW₀ _) (hθ _).le) (activeEnergyProduct_nonneg p)
    have hL₀ : 0 ≤ W (p,q) * (θ (p,q))⁻¹ * e q :=
      mul_nonneg (mul_nonneg (hW₀ _) (inv_nonneg.mpr (hθ _).le)) (activeEnergyProduct_nonneg q)
    rw [← ENNReal.ofReal_mul hK₀,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hK₀ hL₀) (by norm_num)]
    have hw : W (p,q) * θ (p,q) * e p * (W (p,q) * (θ (p,q))⁻¹ * e q) =
        W (p,q)^2 * (e p * e q) := by
      calc
        _ = (θ (p,q) * (θ (p,q))⁻¹) * (W (p,q)^2 * (e p * e q)) := by ring
        _ = _ := by rw [mul_inv_cancel₀ (hθ (p,q)).ne', one_mul]
    rw [hw, ← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hW₀ (p,q)),
      Real.sqrt_mul (activeEnergyProduct_nonneg p), ← ofReal_norm, heq, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hin (Q : Four) (hQ : Q.1 ≤ D) : ∀ᵐ p ∂occupationFibreMeasure a Q,
      (∫⁻ q, K (p,q) ∂occupationFibreMeasure b Q) ≤ C * ENNReal.ofReal (e p) := by
    filter_upwards [(fixedTotal_balanced_rows a b N i j hB hpoint Q hQ).1] with p h
    have heq (q : Shell (2+b)) : K (p,q) =
        ENNReal.ofReal (W (p,q) * θ (p,q)) * ENNReal.ofReal (e p) :=
      ENNReal.ofReal_mul (mul_nonneg (hW₀ _) (hθ _).le)
    simp only [heq]
    have hRow : Measurable (fun q : Shell (2+b) => ENNReal.ofReal (W (p,q) * θ (p,q))) :=
      ((hW.mul hp).ennreal_ofReal).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_mul_const'' _ hRow.aemeasurable]
    exact mul_le_mul' h le_rfl
  have hout (Q : Four) (hQ : Q.1 ≤ D) : ∀ᵐ q ∂occupationFibreMeasure b Q,
      (∫⁻ p, L (p,q) ∂occupationFibreMeasure a Q) ≤ E * ENNReal.ofReal (e q) := by
    filter_upwards [(fixedTotal_balanced_rows a b N i j hB hpoint Q hQ).2] with q h
    have heq (p : Shell (2+a)) : L (p,q) =
        ENNReal.ofReal (W (p,q) * (θ (p,q))⁻¹) * ENNReal.ofReal (e q) :=
      ENNReal.ofReal_mul (mul_nonneg (hW₀ _) (inv_nonneg.mpr (hθ _).le))
    simp only [heq]
    have hCol : Measurable (fun p : Shell (2+a) => ENNReal.ofReal (W (p,q) * (θ (p,q))⁻¹)) :=
      ((hW.mul hp.inv).ennreal_ofReal).comp (measurable_id.prodMk measurable_const)
    rw [lintegral_mul_const'' _ hCol.aemeasurable]
    exact mul_le_mul' h le_rfl
  have ht := fixedTotalOccupationEntry_weighted_bound M a b n hPD U V i j hk hl
    (Eventually.of_forall fun z => hfactor (spectatorActiveShell a n z.1) (spectatorActiveShell b n z.2))
    (measurable_const.mul he.ennreal_ofReal) (measurable_const.mul he.ennreal_ofReal)
    hin hout (measurable_fixedTotalOccupationWave (u (a+n)))
    (measurable_fixedTotalOccupationWave (v (b+n)))
  have hscaled := mul_le_mul' (a := (da : ℝ≥0∞)^(1/2 : ℝ) * (db : ℝ≥0∞)^(1/2 : ℝ)) le_rfl ht
  have h (x y : ℝ≥0∞) :
      ((da : ℝ≥0∞)^(1/2 : ℝ) * (db : ℝ≥0∞)^(1/2 : ℝ)) * (x^(1/2 : ℝ) * y^(1/2 : ℝ)) =
        ((da : ℝ≥0∞) * x)^(1/2 : ℝ) * ((db : ℝ≥0∞) * y)^(1/2 : ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    ac_rfl
  dsimp only [Pi.mul_apply] at hscaled
  rw [h] at hscaled
  have hfbound := hscaled.trans (mul_le_mul'
    (ENNReal.rpow_le_rpow (fixedTotal_active_energy_budget a n hP u C) (by norm_num : 0 ≤ (1/2 : ℝ)))
    (ENNReal.rpow_le_rpow (fixedTotal_active_energy_budget b n hP v E) (by norm_num : 0 ≤ (1/2 : ℝ))))
  refine ⟨?_, hfbound⟩
  have hf : Measurable f := by
    unfold f fixedTotalEntry
    apply Finset.measurable_sum _ fun k _ => ?_
    have hu := (measurable_fixedTotalOccupationWave (u (a+n)) (appendSpins a n i k)).comp (measurable_fst : Measurable (Prod.fst : SpectatorShells a b n → _))
    have hv := (measurable_fixedTotalOccupationWave (v (b+n)) (appendSpins b n j k)).comp (measurable_snd : Measurable (Prod.snd : SpectatorShells a b n → _))
    have hp' := (measurable_spectatorActiveShell a n).comp (measurable_fst : Measurable (Prod.fst : SpectatorShells a b n → _))
    have hq' := (measurable_spectatorActiveShell b n).comp (measurable_snd : Measurable (Prod.snd : SpectatorShells a b n → _))
    exact ((Complex.continuous_conj.measurable.comp hv).mul (hm.comp (hp'.prodMk hq'))).mul hu
  have hcard (k : ℕ) : 0 < Fintype.card (Fin (2+k) ↪ Fin (2+(k+n))) :=
    Fintype.card_pos_iff.mpr ⟨⟨Fin.castLE (by omega), Fin.castLE_injective _⟩⟩
  have hda : 0 < da := hcard a
  have hdb : 0 < db := hcard b
  refine ⟨hf.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  apply lt_top_iff_ne_top.mpr
  intro htop
  rw [htop, ENNReal.mul_top (by positivity)] at hfbound
  exact not_le_of_gt (lt_top_iff_ne_top.mpr (by
    have hfin (k : ℕ) : ENNReal.ofReal B * occupationRestMeasure k univ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    exact ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (hfin b) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top))
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (hfin a) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)))) hfbound

end QG.Scalar.Scattering
