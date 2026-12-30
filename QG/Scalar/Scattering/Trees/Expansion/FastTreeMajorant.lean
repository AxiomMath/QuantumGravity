import QG.Scalar.Fields.Returns.Laws.RareIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-! Local domination in independent internal momenta for the three-cubic tree. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private localPole_integrable from QG.Scalar.Fields.Returns.Laws.RareIntegral

/-- The common dominating density in the two independent internal momenta. -/
def fastTree_envelope (k : Shell 4) : ℝ :=
  1 + (‖k 0‖ ^ 2)⁻¹ + (‖k 1‖ ^ 2)⁻¹

private theorem envelope_nonneg (k : Shell 4) : 0 ≤ fastTree_envelope k := by
  unfold fastTree_envelope
  positivity

/-- Each inverse-square pole is locally integrable in its own three-dimensional
coordinate, with the remaining coordinates restricted to a finite-volume box. -/
theorem fastTree_envelope_integrable {S : Set (Shell 4)} (hS : IsCompact S) :
    IntegrableOn fastTree_envelope S volume := by
  obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
  let D := ball (0 : Space3) (R + 1)
  have hBox : S ⊆ Set.univ.pi (fun _ : Fin 4 => D) := by
    intro k hk
    refine Set.mem_pi.mpr fun i _ => ?_
    exact mem_ball_zero_iff.mpr ((norm_le_pi_norm k i).trans_lt (by linarith [hR k hk]))
  have hD : IntegrableOn (fun q : Space3 => (‖q‖ ^ 2)⁻¹) D volume :=
    (integrable_indicator_iff measurableSet_ball).mp (localPole_integrable (R + 1))
  let ν : Fin 4 → Measure Space3 := fun _ => volume.restrict D
  have hFinite : ∀ i, IsFiniteMeasure (ν i) :=
    fun _ => isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hPole (i : Fin 4) : IntegrableOn (fun k : Shell 4 => (‖k i‖ ^ 2)⁻¹) S volume := by
    refine IntegrableOn.mono_set (t := Set.univ.pi (fun _ : Fin 4 => D)) ?_ hBox
    change Integrable _ ((Measure.pi (fun _ : Fin 4 => (volume : Measure Space3))).restrict
      (Set.univ.pi (fun _ : Fin 4 => D)))
    rw [Measure.restrict_pi_pi]
    exact @integrable_comp_eval _ _ _ _ ν _ _ hFinite i _ hD
  have hOne : IntegrableOn (fun _ : Shell 4 => (1 : ℝ)) S volume :=
    integrableOn_const hS.measure_lt_top.ne
  exact (hOne.add (hPole 0)).add (hPole 1)

private theorem power_product_bound {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) * (1 + t ^ 3) ≤ 4 * (1 + t ^ 4) := by
  by_cases ht1 : t ≤ 1
  · have h3 : t ^ 3 ≤ 1 := pow_le_one₀ ht ht1
    calc
      _ ≤ (2 : ℝ) * 2 := mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
      _ ≤ _ := by nlinarith [pow_nonneg ht 4]
  · have h1t : 1 ≤ t := le_of_not_ge ht1
    have h3 : 1 ≤ t ^ 3 := one_le_pow₀ h1t
    calc
      _ ≤ (2 * t) * (2 * t ^ 3) := by gcongr <;> linarith
      _ ≤ _ := by linarith

/-- If either internal length is bounded below, only the smaller edge supplies
a singularity and its two participating vertices together cost its inverse square. -/
theorem fastTree_majorant {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {h0 h1 : ℝ}, 0 < h0 → 0 < h1 → δ ≤ max h0 h1 →
      ∀ {x y z : ℂ}, ‖x‖ ≤ C * (1 + (Real.sqrt h0)⁻¹) →
        ‖y‖ ≤ C * (1 + (Real.sqrt h1)⁻¹) →
        ‖z‖ ≤ C * (1 + (min h0 h1 * Real.sqrt (min h0 h1))⁻¹) →
        ‖x * y * z‖ ≤ B * (1 + (h0 ^ 2)⁻¹ + (h1 ^ 2)⁻¹) := by
  let D := 1 + (Real.sqrt δ)⁻¹
  refine ⟨4 * C ^ 3 * D, by dsimp [D]; positivity, ?_⟩
  intro h0 h1 hh0 hh1 hsep x y z hx hy hz
  let m := min h0 h1
  let t := (Real.sqrt m)⁻¹
  let e (h : ℝ) := 1 + (Real.sqrt h)⁻¹
  have hm : 0 < m := lt_min hh0 hh1
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hsplit : e h0 * e h1 = e m * e (max h0 h1) := by
    rcases le_total h0 h1 with h | h
    · simp only [m, min_eq_left h, max_eq_right h]
    · simp only [m, min_eq_right h, max_eq_left h, mul_comm]
  have hLarge : e (max h0 h1) ≤ D :=
    add_le_add_right (inv_anti₀ (Real.sqrt_pos.2 hδ) (Real.sqrt_le_sqrt hsep)) 1
  have hcube : (m * Real.sqrt m)⁻¹ = t ^ 3 := by
    dsimp [t]
    rw [inv_pow, pow_succ, Real.sq_sqrt hm.le]
  have hfourth : t ^ 4 = (m ^ 2)⁻¹ := by
    dsimp [t]
    rw [inv_pow, show (Real.sqrt m) ^ 4 = ((Real.sqrt m) ^ 2) ^ 2 by ring,
      Real.sq_sqrt hm.le]
  have hpoles : (m ^ 2)⁻¹ ≤ (h0 ^ 2)⁻¹ + (h1 ^ 2)⁻¹ := by
    rcases le_total h0 h1 with h | h
    · rw [show m = h0 from min_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
    · rw [show m = h1 from min_eq_right h]
      exact le_add_of_nonneg_left (by positivity)
  calc
    ‖x * y * z‖ ≤ (C * e h0) * (C * e h1) * (C * (1 + t ^ 3)) := by
      rw [norm_mul, norm_mul]
      rw [← hcube]
      exact mul_le_mul (mul_le_mul hx hy (norm_nonneg _) (by dsimp [e]; positivity)) hz
        (norm_nonneg _) (by dsimp [e]; positivity)
    _ = C ^ 3 * (e m * e (max h0 h1)) * (1 + t ^ 3) := by
      rw [← hsplit]
      ring
    _ ≤ C ^ 3 * (e m * D) * (1 + t ^ 3) := by
      gcongr
    _ = C ^ 3 * D * ((1 + t) * (1 + t ^ 3)) := by
      change C ^ 3 * ((1 + t) * D) * (1 + t ^ 3) = _
      ring
    _ ≤ (4 * C ^ 3 * D) * (1 + t ^ 4) := by
      have h := mul_le_mul_of_nonneg_left (power_product_bound ht)
        (show 0 ≤ C ^ 3 * D by dsimp [D]; positivity)
      convert h using 1
      ring
    _ ≤ _ := by
      rw [hfourth]
      exact mul_le_mul_of_nonneg_left (by linarith only [hpoles]) (by dsimp [D]; positivity)

/-- Remove both small-edge regions at once. -/
def fastTree_nearZero (η : ℝ) : Set (Shell 4) :=
  {k | min ‖k 0‖ ‖k 1‖ ≤ η}

private theorem nearZero_measurable (η : ℝ) : MeasurableSet (fastTree_nearZero η) := by
  exact measurableSet_le (by fun_prop) measurable_const

private theorem leg_ae_nonzero (i : Fin 4) {S : Set (Shell 4)} :
    ∀ᵐ k : Shell 4 ∂(volume.restrict S), k i ≠ 0 :=
  ae_restrict_of_ae (Measure.ae_eval_ne (fun _ : Fin 4 => (volume : Measure Space3)) i 0)

/-- Dominated convergence for the common tail envelope in product Lebesgue measure. -/
theorem fastTree_cutoff_tendsto {S : Set (Shell 4)} (hS : IsCompact S)
    {B : ℝ} (hB : 0 ≤ B) :
    Tendsto (fun η : ℝ => ∫ k in S ∩ fastTree_nearZero η, B * fastTree_envelope k)
      (𝓝[>] 0) (𝓝 0) := by
  let M : Shell 4 → ℝ := fun k => B * fastTree_envelope k
  let μ : Measure (Shell 4) := volume.restrict S
  have hM : Integrable M μ := (fastTree_envelope_integrable hS).const_mul B
  have hMn (k) : 0 ≤ M k := mul_nonneg hB (envelope_nonneg k)
  have hDCT :
      Tendsto (fun η : ℝ => ∫ k, (fastTree_nearZero η).indicator M k ∂μ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (F := fun η k => (fastTree_nearZero η).indicator M k) (f := fun _ => (0 : ℝ)) M
      (.of_forall fun η => hM.aestronglyMeasurable.indicator (nearZero_measurable η))
      (.of_forall fun η => .of_forall fun k => by
        by_cases hk : k ∈ fastTree_nearZero η
        · rw [indicator_of_mem hk, Real.norm_of_nonneg (hMn k)]
        · rw [indicator_of_notMem hk, norm_zero]
          exact hMn k)
      hM (by
        filter_upwards [leg_ae_nonzero 0 (S := S), leg_ae_nonzero 1 (S := S)] with k hk0 hk1
        have hmin : 0 < min ‖k 0‖ ‖k 1‖ := lt_min (norm_pos_iff.mpr hk0) (norm_pos_iff.mpr hk1)
        have hEventually : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < min ‖k 0‖ ‖k 1‖ :=
          mem_of_superset (nhdsWithin_le_nhds (Iio_mem_nhds hmin)) fun _ hη => hη
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hEventually] with η hη
        have hk : k ∉ fastTree_nearZero η := not_le_of_gt hη
        exact (indicator_of_notMem hk M).symm)
  convert hDCT using 1
  funext η
  rw [integral_indicator (nearZero_measurable η)]
  change _ = ∫ k, M k ∂((volume.restrict S).restrict (fastTree_nearZero η))
  rw [Measure.restrict_restrict (nearZero_measurable η), inter_comm (fastTree_nearZero η) S]

/-- A single vanishing bound controls the absolute tails of all measurable products
satisfying the same separation and vertex bounds almost everywhere on the compact set. -/
theorem fastTree_integrable_uniform {S : Set (Shell 4)} (hS : IsCompact S)
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) :
    ∃ r : ℝ → ℝ, Tendsto r (𝓝[>] 0) (𝓝 0) ∧
      ∀ (x y z : Shell 4 → ℂ),
        AEStronglyMeasurable (fun k => x k * y k * z k) (volume.restrict S) →
        (∀ᵐ k : Shell 4 ∂(volume.restrict S),
          δ ≤ max ‖k 0‖ ‖k 1‖ ∧
          ‖x k‖ ≤ C * (1 + (Real.sqrt ‖k 0‖)⁻¹) ∧
          ‖y k‖ ≤ C * (1 + (Real.sqrt ‖k 1‖)⁻¹) ∧
          ‖z k‖ ≤ C * (1 + (min ‖k 0‖ ‖k 1‖ * Real.sqrt (min ‖k 0‖ ‖k 1‖))⁻¹)) →
        IntegrableOn (fun k => x k * y k * z k) S volume ∧
        ∀ η, (∫ k in S ∩ fastTree_nearZero η, ‖x k * y k * z k‖) ≤ r η := by
  obtain ⟨B, hB, hMajorant⟩ := fastTree_majorant hδ hC
  let M : Shell 4 → ℝ := fun k => B * fastTree_envelope k
  refine ⟨fun η => ∫ k in S ∩ fastTree_nearZero η, M k, fastTree_cutoff_tendsto hS hB, ?_⟩
  intro x y z hm h
  have hM : IntegrableOn M S volume := (fastTree_envelope_integrable hS).const_mul B
  have hDom : ∀ᵐ k : Shell 4 ∂(volume.restrict S), ‖x k * y k * z k‖ ≤ M k := by
    filter_upwards [leg_ae_nonzero 0 (S := S), leg_ae_nonzero 1 (S := S), h] with k h0 h1 hk
    exact hMajorant (norm_pos_iff.mpr h0) (norm_pos_iff.mpr h1) hk.1 hk.2.1 hk.2.2.1 hk.2.2.2
  have hI : IntegrableOn (fun k => x k * y k * z k) S volume := hM.mono' hm hDom
  refine ⟨hI, fun η => ?_⟩
  exact integral_mono_ae (IntegrableOn.mono_set hI.norm inter_subset_left) (hM.mono_set inter_subset_left)
    (ae_restrict_of_ae_restrict_of_subset inter_subset_left hDom)

end QG.Scalar.Scattering
