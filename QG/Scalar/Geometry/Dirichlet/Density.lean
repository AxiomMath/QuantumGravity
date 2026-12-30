import QG.Scalar.Geometry.Normalization.Blocks
import QG.Approximation.Symbols.Moments
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A countable annular cutoff family with total projected coordinate polynomials. -/

noncomputable section
open QG.ScalarModel QG.Boson.TensorTests MeasureTheory Filter Metric
open scoped Topology ContDiff ComplexConjugate

namespace QG.Scalar.Geometry

private theorem pair_projected {f : Amp} (hf : Amplitude f) (a : Component) (b : Space3 → ℝ) :
    pairAmp (fun k => (b k : ℂ) • screenCoordinate a k) f =
      ∫ k, b k • f k a := by
  apply integral_congr_ae
  filter_upwards [hf.2, Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hsk hk
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, mul_assoc,
    ← Finset.mul_sum, Complex.real_smul]
  rw [screenCoordinate_pair hk hsk]

private def weightedIntegral {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] (μ : Measure K) {g : K → ℂ}
    (hg : Integrable g μ) : C(K, ℝ) →L[ℝ] ℂ := by
  let integrable (z : C(K, ℝ)) : Integrable (fun k => z k • g k) μ :=
    hg.bdd_smul ‖z‖ z.continuous.aestronglyMeasurable
      (Eventually.of_forall z.norm_coe_le_norm)
  let L : C(K, ℝ) →ₗ[ℝ] ℂ :=
    { toFun := fun z => ∫ k, z k • g k ∂μ
      map_add' := fun z w => by
        simpa only [ContinuousMap.add_apply, add_smul] using
          (integral_add (integrable z) (integrable w))
      map_smul' := fun r z => by
        simpa only [ContinuousMap.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply] using
          (integral_smul r (fun k => z k • g k) (μ := μ)) }
  refine L.mkContinuous (∫ k, ‖g k‖ ∂μ) fun z => ?_
  change ‖∫ k, z k • g k ∂μ‖ ≤ (∫ k, ‖g k‖ ∂μ) * ‖z‖
  rw [mul_comm, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hg.norm.const_mul _)
  exact Eventually.of_forall fun k => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (z.norm_coe_le_norm k) (norm_nonneg _)

private theorem integrable_zero_of_polynomial_tests {g : Space3 → ℂ} {R : ℝ}
    (hg : Integrable g volume) (hout : ∀ k, R < ‖k‖ → g k = 0)
    (hpoly : ∀ d (t : Fin d → Axis), (∫ k, (∏ i, k (t i)) • g k) = 0) :
    g =ᵐ[volume] 0 := by
  let K : Set Space3 := closedBall 0 R
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let μ : Measure K := Measure.comap Subtype.val volume
  have hmeas : MeasurableSet K := measurableSet_closedBall
  have hlocal : Integrable (fun k : K => g k) μ :=
    (integrableOn_iff_comap_subtypeVal hmeas).mp hg.integrableOn
  let L := weightedIntegral μ hlocal
  have hL (z : C(K, ℝ)) : L z = ∫ k : K, z k • g k ∂μ := rfl
  have hchange (z : Space3 → ℝ) :
      (∫ k : K, z k • g k ∂μ) = ∫ k, z k • g k := by
    change (∫ k : K, z k • g k ∂Measure.comap Subtype.val volume) = _
    refine (integral_subtype_comap hmeas (μ := volume) (fun k : Space3 => z k • g k)).trans ?_
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro k hk
    have hr : R < ‖k‖ := by
      simpa [K, mem_closedBall, dist_zero_right, not_le] using hk
    rw [hout k hr, smul_zero]
  let coord (i : Axis) : C(K, ℝ) :=
    ⟨fun k => (k : Space3) i, (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val⟩
  have hsep (x y : K) (hxy : x ≠ y) : ∃ i, coord i x ≠ coord i y := by
    by_contra! he
    exact hxy (Subtype.ext (PiLp.ext he))
  have htotal (z : C(K, ℝ)) : L z = 0 := by
    change z ∈ L.ker
    apply QG.Approximation.products_total coord hsep L.isClosed_ker
    intro d t
    change L (∏ i, coord (t i)) = 0
    rw [hL]
    simp_rw [ContinuousMap.prod_apply]
    exact (hchange (fun k => ∏ i, k (t i))).trans (hpoly d t)
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hg.locallyIntegrable
  intro z hz _
  let zK : C(K, ℝ) := ⟨fun k => z k, hz.continuous.comp continuous_subtype_val⟩
  calc
    _ = ∫ k : K, z k • g k ∂μ := (hchange z).symm
    _ = L zK := (hL zK).symm
    _ = 0 := htotal zK

private theorem weighted_amplitude_zero (χ : AnnularCutoff) {f : Amp} (hf : Amplitude f)
    (h : ∀ d g, g ∈ polynomialBlock χ d → pairAmp g f = 0) (a : Component) :
    ∀ᵐ k ∂volume, χ.profile ‖k‖ • f k a = 0 := by
  let b (k : Space3) : ℂ := χ.profile ‖k‖
  have hvanish (k : Space3) (hk : χ.outerRadius < ‖k‖) : b k = 0 :=
    Complex.ofReal_eq_zero.mpr (χ.vanishes _ (fun hi => (not_le_of_gt hk) hi.2))
  have hb : MemLp b 2 volume := by
    have hc : Continuous b := Complex.continuous_ofReal.comp (χ.smooth.continuous.comp continuous_norm)
    apply hc.memLp_of_hasCompactSupport
    apply HasCompactSupport.intro' (isCompact_closedBall (0 : Space3) χ.outerRadius)
      Metric.isClosed_closedBall
    intro k hk
    exact hvanish k (by simpa [mem_closedBall, dist_zero_right, not_le] using hk)
  let g (k : Space3) : ℂ := b k * f k a
  have hg : Integrable g volume := hb.integrable_mul (hf.1 a)
  have he (k : Space3) : g k = χ.profile ‖k‖ • f k a := rfl
  simp_rw [← he]
  apply integrable_zero_of_polynomial_tests hg (fun k hk => by
    change b k * f k a = 0
    rw [hvanish k hk, zero_mul])
  intro d t
  let w : Monomial d := fun i => some (t i)
  have htest := h d _ (polynomialGenerator_mem χ w a)
  change pairAmp (fun k => (↑(χ.profile ‖k‖ * monomial w k) : ℂ) • screenCoordinate a k) f = 0 at htest
  rw [pair_projected hf] at htest
  convert htest using 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro k
  simp [g, b, monomial, w, Complex.real_smul, mul_assoc, mul_left_comm]

private def cutoffLower (n : ℕ) : ℝ := ((n : ℝ) + 2)⁻¹
private def cutoffUpper (n : ℕ) : ℝ := (n : ℝ) + 2

private theorem cutoff_family :
    ∃ χ : ℕ → AnnularCutoff, ∀ r > 0, ∃ n, (χ n).profile r ≠ 0 := by
  have hex (n : ℕ) := IsOpen.exists_contDiff_support_eq (n := ⊤)
    (isOpen_Ioo : IsOpen (Set.Ioo (cutoffLower n) (cutoffUpper n)))
  choose profile hsupport hsmooth _ using hex
  let χ (n : ℕ) : AnnularCutoff :=
    { profile := profile n
      smooth := hsmooth n
      innerRadius := cutoffLower n
      outerRadius := cutoffUpper n
      inner_pos := by unfold cutoffLower; positivity
      inner_lt_outer := by
        have h : 1 < (n : ℝ) + 2 :=
          (show (1 : ℝ) < 2 by norm_num).trans_le (le_add_of_nonneg_left (Nat.cast_nonneg n))
        exact ((inv_lt_one₀ (by positivity : 0 < (n : ℝ) + 2)).mpr h).trans h
      vanishes := fun r hr => by
        by_contra hne
        apply hr
        have hm : r ∈ (profile n).support := hne
        rw [hsupport] at hm
        exact ⟨hm.1.le, hm.2.le⟩ }
  refine ⟨χ, fun r hr => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max r r⁻¹)
  have hn₂ : max r r⁻¹ < (n : ℝ) + 2 := hn.trans (lt_add_of_pos_right _ (by norm_num))
  have hrhi : r < (n : ℝ) + 2 := (le_max_left _ _).trans_lt hn₂
  have hrlo : r⁻¹ < (n : ℝ) + 2 := (le_max_right _ _).trans_lt hn₂
  have hlt : cutoffLower n < r := by
    simpa only [cutoffLower, inv_inv] using inv_strictAnti₀ (inv_pos.mpr hr) hrlo
  refine ⟨n, ?_⟩
  change r ∈ (profile n).support
  rw [hsupport]
  exact ⟨hlt, hrhi⟩

theorem exhaustiveCutoffs :
    ∃ χ : ℕ → AnnularCutoff, ∀ f, Amplitude f →
      (∀ n d g, g ∈ polynomialBlock (χ n) d → pairAmp g f = 0) → f =ᵐ[volume] 0 := by
  obtain ⟨χ, hχ⟩ := cutoff_family
  refine ⟨χ, fun f hf h => ?_⟩
  have hz (a : Component) (n : ℕ) : ∀ᵐ k ∂volume, (χ n).profile ‖k‖ • f k a = 0 :=
    weighted_amplitude_zero (χ n) hf (h n) a
  filter_upwards [ae_all_iff.2 fun a => ae_all_iff.2 (hz a),
    Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk hk0
  obtain ⟨n, hn⟩ := hχ ‖k‖ (norm_pos_iff.mpr hk0)
  funext a
  exact (smul_eq_zero.mp (hk a n)).resolve_left hn

end QG.Scalar.Geometry
