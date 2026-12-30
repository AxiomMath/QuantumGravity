import QG.Scalar.Scattering.LateTime.Waves.LateDilationAverage
import QG.Scalar.Scattering.LateTime.Waves.LateGapStrip
import QG.Scalar.Scattering.Clustering.FieldSplitSector

/-! Quantitative cancellation in a Cartesian sector at opposite signed dates. -/

noncomputable section
open MeasureTheory Set
open scoped BigOperators ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

open private split_phase_integrable split_conj_phase from QG.Scalar.Scattering.Clustering.FieldSplitSector

/-- For opposite signed dates, a split arm with date magnitude at least `T` controls
the small-phase volume. The remaining contribution is bounded by a common dilation
modulus and the inverse frequency on its complement. -/
theorem late_split_pair (n : ℕ) : ∃ C ≥ (0 : ℝ),
    ∀ (c : Constants) (p q : SignedPhasePartition n),
      IsSignedPhasePartition p → IsSignedPhasePartition q →
      ∀ (t s T h ε D M : ℝ), t ≤ 0 → 0 ≤ s → 0 < T → 0 < h →
        ε ∈ Ioc 0 1 → 0 ≤ D →
        ((IsSplitPartition p ∧ T ≤ -t) ∨ (IsSplitPartition q ∧ T ≤ s)) →
        ∀ (u v : Sector n),
          (∀ i, Integrable (fun k => conj (v k i) * u k i)) →
          (∀ i, ∀ᵐ k ∂volume, ‖conj (v k i) * u k i‖ ≤ D) →
          (∀ i, ∀ᵐ k ∂volume, 1 < ‖k‖ → conj (v k i) * u k i = 0) →
          (∀ i, ∀ r ∈ Icc 1 (1 + h),
            (∫ k, ‖(r ^ Module.finrank ℝ (Shell n) : ℝ) •
              (conj (v (r • k) i) * u (r • k) i) - conj (v k i) * u k i‖) ≤ M) →
          ‖sectorInner (fun k i => cis (s * splitGap c q k) * v k i)
              (fun k i => cis (t * splitGap c p k) * u k i)‖ ≤
            (Fintype.card (Spins n) : ℝ) * M + C * D * (ε + 1 / (h * T * ε^4)) := by
  classical
  obtain ⟨Cg, hCg, hstrip⟩ := late_gap_strip n
  let B := Metric.closedBall (0 : Shell n) 1
  let V : ℝ := (volume : Measure (Shell n)).real B
  let N : ℝ := Fintype.card (Spins n)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hN : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨N * (Cg + 2 * V), mul_nonneg hN (by positivity), ?_⟩
  intro c p q hp hq t s T h ε D M ht hs hT hh hε hD hsplit u v hf hbound hsupp hdil
  let e (k : Shell n) : ℝ := t * splitGap c p k - s * splitGap c q k
  let A : ℝ := T * ε^4
  let L : Set (Shell n) := {k | |e k| ≤ A}
  let f (i : Spins n) (k : Shell n) : ℂ := conj (v k i) * u k i
  have hA : 0 < A := mul_pos hT (pow_pos hε.1 _)
  have he : Measurable e :=
    ((splitGap_continuous c p).measurable.const_mul t).sub
      ((splitGap_continuous c q).measurable.const_mul s)
  have he_smul (r : ℝ) (hr : 0 < r) (k : Shell n) : e (r • k) = r * e k := by
    dsimp only [e]
    rw [splitGap_smul c p r hr k, splitGap_smul c q r hr k]
    ring
  have hL : MeasurableSet L := measurableSet_le he.abs measurable_const
  have hB : (volume : Measure (Shell n)) B < ⊤ := measure_closedBall_lt_top
  have hmem (k : Shell n) : k ∈ B ↔ ‖k‖ ≤ 1 := by
    simp [B, Metric.mem_closedBall, dist_zero_right]
  have he_abs (k : Shell n) : |e k| = (-t) * splitGap c p k + s * splitGap c q k := by
    have hpk := mul_nonpos_of_nonpos_of_nonneg ht (splitGap_nonneg c hp k)
    have hqk := mul_nonneg hs (splitGap_nonneg c hq k)
    rw [abs_of_nonpos (sub_nonpos.mpr (hpk.trans hqk))]
    ring
  have hsmall {a : SignedPhasePartition n} (ha : IsSplitPartition a)
      (hle : ∀ k, T * splitGap c a k ≤ |e k|) :
      (volume : Measure (Shell n)) (L ∩ B) ≤ ENNReal.ofReal (Cg * ε) := by
    refine (measure_mono ?_).trans (hstrip c a ha ε hε)
    intro k hk
    refine ⟨(hmem k).mp hk.2, le_of_mul_le_mul_left ?_ hT⟩
    exact (hle k).trans hk.1
  have hvol : (volume : Measure (Shell n)).real (L ∩ B) ≤ Cg * ε := by
    have hvol' : (volume : Measure (Shell n)) (L ∩ B) ≤ ENNReal.ofReal (Cg * ε) := by
      rcases hsplit with ⟨hp', htp⟩ | ⟨hq', hsq⟩
      · refine hsmall hp' fun k => ?_
        rw [he_abs]
        exact (mul_le_mul_of_nonneg_right htp (splitGap_nonneg c hp k)).trans
          (le_add_of_nonneg_right (mul_nonneg hs (splitGap_nonneg c hq k)))
      · refine hsmall hq' fun k => ?_
        rw [he_abs]
        exact (mul_le_mul_of_nonneg_right hsq (splitGap_nonneg c hq k)).trans
          (le_add_of_nonneg_left (mul_nonneg (neg_nonneg.mpr ht) (splitGap_nonneg c hp k)))
    simpa [Measure.real, ENNReal.toReal_ofReal (mul_nonneg hCg hε.1.le)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol'
  have hbound_on (i : Spins n) {S : Set (Shell n)}
      (hS : (volume : Measure (Shell n)) S ≠ ⊤) :
      (∫ k in S, ‖f i k‖) ≤ (volume : Measure (Shell n)).real S * D := by
    rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_ae (hf i).norm.integrableOn (integrableOn_const hS) (hbound i)
  have hzero (i : Spins n) : ∀ᵐ k ∂volume, k ∉ B → ‖f i k‖ = 0 := by
    filter_upwards [hsupp i] with k hk hnot
    exact norm_eq_zero.mpr (hk (lt_of_not_ge fun h => hnot ((hmem k).mpr h)))
  have hlow (i : Spins n) : (∫ k in L, ‖f i k‖) ≤ Cg * ε * D := by
    have hcut : (∫ k in L, ‖f i k‖) = ∫ k in L ∩ B, ‖f i k‖ := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hL.nullMeasurableSet inter_subset_left ?_
      filter_upwards [hzero i] with k hk hdiff
      exact hk (fun hb => hdiff.2 ⟨hdiff.1, hb⟩)
    rw [hcut]
    exact (hbound_on i ((measure_mono inter_subset_right).trans_lt hB).ne).trans
      (mul_le_mul_of_nonneg_right hvol hD)
  have hfull (i : Spins n) : (∫ k, ‖f i k‖) ≤ V * D := by
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (hzero i)]
    exact hbound_on i hB.ne
  have hpoint (k : Shell n) (i : Spins n) :
      conj (cis (s * splitGap c q k) * v k i) * (cis (t * splitGap c p k) * u k i) =
        cis (e k) * f i k := by
    rw [map_mul]
    calc
      _ = (conj (cis (s * splitGap c q k)) * cis (t * splitGap c p k)) * f i k := by
        dsimp only [f]
        ring
      _ = _ := by rw [split_conj_phase]
  let R : ℝ := 1 / (h * T * ε^4)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hcoeff : 2 / (h * A) = 2 * R := by
    dsimp only [A, R]
    rw [mul_assoc h T, div_eq_mul_inv, one_div]
  have hterm (i : Spins n) :
      ‖∫ k, cis (e k) * f i k‖ ≤ M + (Cg + 2 * V) * D * (ε + R) := by
    calc
      _ ≤ M + (∫ k in L, ‖f i k‖) + 2 / (h * A) * ∫ k, ‖f i k‖ :=
        late_dilation_average he he_smul (hf i) hh hA (hdil i)
      _ ≤ M + Cg * ε * D + (2 * R) * (V * D) := by
        rw [hcoeff]
        gcongr
        · exact hlow i
        · exact hfull i
      _ ≤ _ := by
        have hcross₁ : 0 ≤ Cg * D * R := by positivity
        have hcross₂ : 0 ≤ 2 * V * D * ε :=
          mul_nonneg (by positivity) hε.1.le
        linarith only [hcross₁, hcross₂]
  simp only [sectorInner, hpoint]
  rw [integral_finsetSum _ (fun i _ => split_phase_integrable he (hf i))]
  calc
    _ ≤ ∑ i : Spins n, ‖∫ k, cis (e k) * f i k‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Spins n, (M + (Cg + 2 * V) * D * (ε + R)) :=
      Finset.sum_le_sum (fun i _ => hterm i)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change N * (M + (Cg + 2 * V) * D * (ε + R)) =
        N * M + N * (Cg + 2 * V) * D * (ε + R)
      ring

end QG.Scalar.Scattering
