import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.FlatMarkerJets
/-! Rapid spatial exterior for the original normalized three-scalar marker. -/

noncomputable section

open Filter MeasureTheory Set LineDeriv QG.ScalarModel QG.ScalarModel.BH
open scoped ContDiff FourierTransform SchwartzMap Topology

namespace QG.Scalar.Microscopic.FlatMarkerExterior

open QG.Scalar.Laboratory
open FlatMarkerEnvelope FlatMarkerComoving FlatMarkerJets

open private markerWidth marker_zero from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCorrelatedMarker
open private markerWidth_le_twentieth from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerConstantMass
open private markerSupportRadius markerSupportRadius_pos from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerExterior
open private markerBallExterior_subset from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerBall

private theorem markerComoving_support {a ρ : ℝ} (ha : 1 ≤ a) :
    Function.support (flatComovingValue a ρ) ⊆
      Metric.closedBall 0 (markerSupportRadius * a) := by
  intro p hp
  have ha' : 0 < a := zero_lt_one.trans_le ha
  let q := oneDateMarkerCartesianChart (a⁻¹ • p)
  have hR : a ^ (-1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)
  have hq : ‖q‖ ≤ 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => by
    by_contra! hi
    have hBand : (a ^ (-1 / 2 : ℝ) + markerWidth a) ≤ ‖q i‖ := by
      linarith [markerWidth_le_twentieth ha]
    exact hp (by
      rw [flatComovingValue, oneDateMarkerWave_formula]
      change ((Real.sqrt (a⁻¹ ^ Module.finrank ℝ OneDateMarkerCartesian) *
        (flatEnvelope ρ (∑ i, q i) *
          (∏ i, Body.marker a false ‖q i‖) / Real.sqrt (oneDateMarkerMass a (∑ i, q i))) : ℝ) : ℂ) = 0
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (marker_zero ha' hBand), mul_zero, zero_div,
        mul_zero, Complex.ofReal_zero])
  have hpq : a • oneDateMarkerCartesianChart.symm q = p := by
    dsimp [q]
    rw [oneDateMarkerCartesianChart.symm_apply_apply, smul_smul, mul_inv_cancel₀ ha'.ne', one_smul]
  rw [Metric.mem_closedBall, dist_zero_right, ← hpq, norm_smul, Real.norm_of_nonneg ha'.le]
  calc
    _ ≤ a * (‖oneDateMarkerCartesianChart.symm.toContinuousLinearMap‖ * ‖q‖) :=
      mul_le_mul_of_nonneg_left (oneDateMarkerCartesianChart.symm.toContinuousLinearMap.le_opNorm q) ha'.le
    _ ≤ markerSupportRadius * a := by
      rw [markerSupportRadius, mul_comm _ a, mul_comm 2]
      gcongr
      exact le_max_right _ _

private theorem markerDerivative_apply {a ρ : ℝ} (ha : 1 ≤ a) (hρ : 0 < ρ)
    (hw : ρ < (20 * a ^ (3 / 4 : ℝ))⁻¹) (u p : OneDateMarkerCartesian) (j : ℕ) :
    ((lineDerivOp u)^[j] (flatComoving ha hρ hw)) p =
      iteratedFDeriv ℝ j (flatComovingValue a ρ) p (fun _ => u) := by
  rw [← iteratedLineDerivOp_const_eq_iter_lineDerivOp, SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
  rfl

private theorem markerDirectional_l2 (j : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ a ρ r : ℝ, ∀ (ha : 1 ≤ a) (hρ : 0 < ρ)
      (hw : ρ < (20 * a ^ (3 / 4 : ℝ))⁻¹), a⁻¹ ≤ ρ →
        a ^ (-1 / 4 : ℝ) ≤ r → ρ⁻¹ * a⁻¹ ≤ r →
        ∀ u : OneDateMarkerCartesian, ‖u‖ ≤ 1 →
          (∫ p, ‖((lineDerivOp u)^[j] (flatComoving ha hρ hw)) p‖ ^ 2) ≤
            C * a ^ 9 * r ^ (2 * j) := by
  obtain ⟨M, hM, hJet⟩ := flatComoving_jet j
  let d := markerSupportRadius
  let V := volume.real (Metric.ball (0 : OneDateMarkerCartesian) 1)
  have hd : 0 < d := markerSupportRadius_pos
  refine ⟨M ^ 2 * d ^ 9 * V,
    mul_nonneg (mul_nonneg (sq_nonneg M) (pow_nonneg hd.le _)) ENNReal.toReal_nonneg, ?_⟩
  intro a ρ r ha hρ hw hρmin hAnn hR u hu
  have hr : 0 ≤ r := (Real.rpow_nonneg (zero_le_one.trans ha) _).trans hAnn
  let S := Metric.closedBall (0 : OneDateMarkerCartesian) (d * a)
  let g : 𝓢(OneDateMarkerCartesian, ℂ) := (lineDerivOp u)^[j] (flatComoving ha hρ hw)
  have hS : MeasurableSet S := measurableSet_closedBall
  have hSn : volume S ≠ ⊤ := (isCompact_closedBall _ _).measure_ne_top
  have hG : Integrable (fun p => ‖g p‖ ^ 2) :=
    (memLp_two_iff_integrable_sq g.continuous.aestronglyMeasurable.norm).mp (g.memLp 2).norm
  have hDom (p : OneDateMarkerCartesian) : ‖g p‖ ^ 2 ≤ S.indicator (fun _ => (M * r ^ j) ^ 2) p := by
    rw [show g p = iteratedFDeriv ℝ j (flatComovingValue a ρ) p (fun _ => u) from
      markerDerivative_apply ha hρ hw u p j]
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have h := (iteratedFDeriv ℝ j (flatComovingValue a ρ) p).le_opNorm (fun _ => u)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
      exact (h.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu))).trans
        (hJet a ρ r ha hρmin hw.le hAnn hR j le_rfl p)
    · rw [indicator_of_notMem hp]
      have he : flatComovingValue a ρ =ᶠ[𝓝 p] fun _ => (0 : ℂ) := by
        have hClosed : IsClosed S := Metric.isClosed_closedBall
        filter_upwards [hClosed.isOpen_compl.mem_nhds (show p ∈ Sᶜ from hp)] with z hz
        exact Function.notMem_support.mp fun hs => hz (markerComoving_support ha hs)
      rw [(he.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero]
      simp
  have h := integral_mono hG (integrable_indicator_iff hS |>.mpr (integrableOn_const hSn)) hDom
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul] at h
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have hVol : volume.real S = (d * a) ^ 9 * V := by
    rw [show S = Metric.closedBall (0 : OneDateMarkerCartesian) (d * a) from rfl,
      Measure.addHaar_real_closedBall volume _ (mul_pos hd ha').le]
    simp [OneDateMarkerCartesian, finrank_euclideanSpace, V]
  rw [hVol] at h
  exact h.trans_eq (by rw [mul_comm 2 j, pow_mul]; ring)

/-- In the full joint nine-dimensional position law, the squared tail
of the normalized marker outside the Cartesian collar is bounded by
a fixed momentum-volume power times the derivative scale divided by
the collar radius, to any chosen even power. -/
theorem flatComoving_exterior_bound (j : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ a ρ r b : ℝ, ∀ (ha : 1 ≤ a) (hρ : 0 < ρ)
      (hw : ρ < (20 * a ^ (3 / 4 : ℝ))⁻¹), a⁻¹ ≤ ρ →
        a ^ (-1 / 4 : ℝ) ≤ r → ρ⁻¹ * a⁻¹ ≤ r → 0 < b →
        (∫ x in {x : OneDateMarkerCartesian | ∃ i : Fin 3 × Fin 3, b ≤ |x i|},
          ‖𝓕⁻ (flatComoving ha hρ hw) x‖ ^ 2) ≤
            C * a ^ 9 * r ^ (2 * j) / b ^ (2 * j) := by
  obtain ⟨C, hC, hL⟩ := markerDirectional_l2 j
  refine ⟨9 * C, by positivity, ?_⟩
  intro a ρ r b ha hρ hw hρmin hAnn hR hb
  let f := flatComoving ha hρ hw
  let t := ∫ x in {x : OneDateMarkerCartesian | ∃ i : Fin 3 × Fin 3, b ≤ |x i|}, ‖𝓕⁻ f x‖ ^ 2
  have ht : 0 ≤ t := integral_nonneg (fun _ => sq_nonneg _)
  have hB : b ≤ 2 * Real.pi * b := by
    conv_lhs => rw [← one_mul b]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) hb.le
  apply (le_div_iff₀ (pow_pos hb _)).mpr
  calc
    _ = b ^ (2 * j) * t := mul_comm _ _
    _ ≤ (2 * Real.pi * b) ^ (2 * j) * t :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le hB _) ht
    _ ≤ _ := flatComoving_tail ha hρ hw hb j
    _ ≤ ∑ _i : Fin 3 × Fin 3, C * a ^ 9 * r ^ (2 * j) := by
      refine Finset.sum_le_sum fun i _ => hL a ρ r ha hρ hw hρmin hAnn hR _ ?_
      simp [EuclideanSpace.single, PiLp.norm_single]
    _ = _ := by simp [Fintype.card_prod]; ring

/-- For the original total-momentum radius, every fixed positive
comoving Cartesian collar has rapid squared exterior mass, uniformly
in sufficiently large scales. It also holds along the registered dates. -/
theorem flatComoving_exterior_rapid {τ b : ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1 / 8) (hb : 0 < b) (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ a : ℝ in atTop,
      ∃ (ha : 1 ≤ a) (hρ : 0 < a ^ (-1 + τ))
        (hw : a ^ (-1 + τ) < (20 * a ^ (3 / 4 : ℝ))⁻¹),
        (∫ x in {x : OneDateMarkerCartesian | ∃ i : Fin 3 × Fin 3, b ≤ |x i|},
          ‖𝓕⁻ (flatComoving ha hρ hw) x‖ ^ 2) ≤ C * a ^ (-(N : ℝ)) := by
  obtain ⟨j, hj⟩ := exists_nat_ge (((N : ℝ) + 9) / (2 * τ))
  have hJ := (div_le_iff₀ (show 0 < 2 * τ by positivity)).mp hj
  obtain ⟨C, hC, h⟩ := flatComoving_exterior_bound j
  refine ⟨C / b ^ (2 * j), by positivity, ?_⟩
  filter_upwards [oneDateMarkerRadius_strict_eventually hτ'] with a ha
  rcases ha with ⟨ha, hρ, hw⟩
  have hp : 0 < a := zero_lt_one.trans_le ha
  have hmin : a⁻¹ ≤ a ^ (-1 + τ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le ha (by linarith)
  have hAnn : a ^ (-1 / 4 : ℝ) ≤ a ^ (-τ) := Real.rpow_le_rpow_of_exponent_le ha (by linarith)
  have hRate : (a ^ (-1 + τ))⁻¹ * a⁻¹ = a ^ (-τ) := by
    rw [← Real.rpow_neg hp.le, ← Real.rpow_neg_one, ← Real.rpow_add hp]
    congr 1
    ring
  refine ⟨ha, hρ, hw, (h a _ _ b ha hρ hw hmin hAnn hRate.le hb).trans ?_⟩
  calc
    _ = (C / b ^ (2 * j)) * a ^ (9 + (-τ) * ((2 * j : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast (a ^ (-τ)), ← Real.rpow_mul hp.le, ← Real.rpow_natCast a 9,
        mul_assoc C, ← Real.rpow_add hp, div_mul_eq_mul_div]
      norm_num
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ha _) (by positivity)
      push_cast
      nlinarith [hJ]


/-- The squared joint position norm outside every fixed positive
comoving Euclidean ball is rapid for the exact normalized marker. -/
theorem flatComoving_ball_exterior_rapid {τ b : ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1 / 8) (hb : 0 < b) (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ a : ℝ in atTop,
      ∃ (ha : 1 ≤ a) (hρ : 0 < a ^ (-1 + τ))
        (hw : a ^ (-1 + τ) < (20 * a ^ (3 / 4 : ℝ))⁻¹),
        (∫ x in {x : OneDateMarkerCartesian | b ≤ ‖x‖},
          ‖𝓕⁻ (flatComoving ha hρ hw) x‖ ^ 2) ≤ C * a ^ (-(N : ℝ)) := by
  obtain ⟨C, hC, h⟩ := flatComoving_exterior_rapid hτ hτ' (b := b / 4) (by positivity) N
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with a ha
  obtain ⟨ha, hρ, hw, hTail⟩ := ha
  let g := 𝓕⁻ (flatComoving ha hρ hw)
  have hG : Integrable (fun x => ‖g x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq g.continuous.aestronglyMeasurable.norm).mp (g.memLp 2).norm
  refine ⟨ha, hρ, hw, (setIntegral_mono_set hG.integrableOn ?_ ?_).trans hTail⟩
  · exact Eventually.of_forall (fun _ => sq_nonneg _)
  · exact Eventually.of_forall (markerBallExterior_subset hb)

end QG.Scalar.Microscopic.FlatMarkerExterior
