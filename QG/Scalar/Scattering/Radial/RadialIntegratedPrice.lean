import QG.Scalar.Scattering.Radial.RadialBandCompression
import QG.Scalar.Scattering.Radial.RadialProductFree
import QG.Scalar.Scattering.Radial.OccupationLogMassProduct

/-! Integration of the quantitative signed estimate over the exact radial
half-density fibre, including time-dependent choices of compact cuts. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass QG.Canonical.ActiveBands

open private radialBochner_norm_sq from QG.Scalar.Scattering.Radial.RadialProductFree
open private norm_sq_radialL2 from QG.Scalar.Scattering.Radial.RadialFreeLimit

/-- The canonical fixed-width transform compressed at both radial endpoints. -/
def compressedRadialBandOperator (ϑ : Cutoff) (w : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) : RadialScalarL2 →L[ℂ] RadialScalarL2 :=
  let P := (radialBandProjection hS).mkContinuous 1 fun u => by
    simpa only [one_mul] using radialBandProjection_norm_le hS u
  P.comp ((radialFourierOperator ϑ w).comp P)

private theorem freeRadialSchwartz_zero_sq (ϑ : Cutoff) (v : Space3) {a b : ℝ} {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hfs : ∀ y ∉ Ioo a b, f y = 0) :
    ‖(freeRadialSchwartz ϑ v 0 hf hfs).toLp 2 volume‖ ^ 2 = ∫ y, ‖f y‖ ^ 2 := by
  rw [norm_sq_radialL2]
  apply integral_congr_ae
  filter_upwards [(freeRadialSchwartz ϑ v 0 hf hfs).coeFn_toLp 2 volume] with y hy
  rw [hy]
  change ‖freeRadialColumn ϑ v f 0 y‖ ^ 2 = _
  simp [freeRadialColumn, cis]

/-- The squared signed error integrates over the true product measure.
The compact band, energy and mass thresholds, and amplitude bounds can all
be chosen anew at each physical scale. The spectral price uses no angular
derivatives. -/
theorem activeBand_product_signed_moving_price (d : Data) (ϑ : Cutoff) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X : Type} [MeasurableSpace X] (μ : Measure X)
      {v : X → Space3} (hv : Measurable v) (j : ℕ) {a b : ℝ} (_hab : a < b)
      {S : Set ℝ} (hS : MeasurableSet S) (_hInc : Ioo a b ⊆ S)
      (u : RadialProductL2 μ) {m₀ E₁ : ℝ} (_hm₀ : 0 < m₀) (_hE₁ : 0 < E₁)
      (F₀ F₁ : X → ℝ),
      let m := m₀^2 / E₁
      Integrable (fun x => ((b-a) * (F₁ x + F₀ x * (2*E₁) / (m/2)))^2) μ →
      (∀ᵐ x ∂μ, 0 ≤ F₀ x ∧ 0 ≤ F₁ x ∧ ∃ (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
        (hfs : ∀ y ∉ Ioo a b, f y = 0),
        radialSection u x = (freeRadialSchwartz ϑ (v x) 0 hf hfs).toLp 2 volume ∧
        ∀ y ∈ Icc a b, m₀ ≤ massAt ϑ y ∧ (momentumAt ϑ (v x) y).1 ≤ E₁ ∧
          ‖f y‖ ≤ F₀ x ∧ ‖deriv f y‖ ≤ F₁ x) →
      ∀ t ≠ (0 : ℝ),
      let z := if 0 < t then Complex.I else -Complex.I
      ‖productRadialConjugate ϑ hv (compressedRadialBandOperator ϑ (width d j) hS) t u - z • u‖^2 ≤
        (C / (width d j * (|t| * m / (4 * Real.pi)))^(n+1))^2 * ‖u‖^2 +
        ((radialMultiplierBound ϑ + 1)^2 / (|t| * m / 2)) *
          ∫ x, ((b-a) * (F₁ x + F₀ x * (2*E₁) / (m/2)))^2 ∂μ := by
  obtain ⟨C, hC, h⟩ := activeBand_compressed_signed_moving_price d ϑ n
  refine ⟨C, hC, ?_⟩
  intro X inst μ v hv j a b hab S hS hInc u m₀ E₁ hm₀ hE₁ F₀ F₁
  dsimp only
  intro hInt hcol t ht
  let m := m₀^2 / E₁
  let z := if 0 < t then Complex.I else -Complex.I
  let T := compressedRadialBandOperator ϑ (width d j) hS
  let L := (C / (width d j * (|t| * m / (4 * Real.pi)))^(n+1))^2
  let D := (radialMultiplierBound ϑ + 1)^2 / (|t| * m / 2)
  let J := fun x => ((b-a) * (F₁ x + F₀ x * (2*E₁) / (m/2)))^2
  let U := radialFubini μ u
  let V := radialFubini μ (productRadialConjugate ϑ hv T t u)
  let R := radialFubini μ (productRadialConjugate ϑ hv T t u - z • u)
  have hR : R = V - z • U := by simp only [R, V, U, map_sub, map_smul]
  have hpoint : ∀ᵐ x ∂μ, ‖R x‖^2 ≤ L * ‖U x‖^2 + D * J x := by
    rw [hR]
    filter_upwards [hcol, Lp.coeFn_sub V (z • U), Lp.coeFn_smul z U, ae_radialFubini u,
      ae_radialFubini (productRadialConjugate ϑ hv T t u),
      ae_productRadialConjugate_section ϑ hv T t u] with x hx hs hz hU hV hT
    obtain ⟨hF₀, hF₁, f, hf, hfs, hu, hb⟩ := hx
    have hbnd := h j (v x) hab hS hInc hf hfs hm₀ hE₁ hF₀ hF₁ hb t ht
    rw [hs, Pi.sub_apply, hz, Pi.smul_apply]
    change ‖V x - z • U x‖ ^ 2 ≤ _
    rw [show V x = _ from hV, show U x = _ from hU, hT, hu]
    change ‖freeRadialPhase ϑ (v x) (-t) (T (freeRadialPhase ϑ (v x) t
        ((freeRadialSchwartz ϑ (v x) 0 hf hfs).toLp 2 volume))) -
          z • ((freeRadialSchwartz ϑ (v x) 0 hf hfs).toLp 2 volume)‖^2 ≤ _
    rw [freeRadialSchwartz_zero_sq]
    refine hbnd.trans_eq ?_
    change L * (∫ y, ‖f y‖ ^ 2) +
      (radialMultiplierBound ϑ + 1)^2 * (J x / (|t| * m / 2)) = _
    dsimp only [D]
    ring
  have hRInt : Integrable (fun x => ‖R x‖^2) μ := (Lp.memLp R).integrable_norm_pow (by norm_num)
  have hUInt : Integrable (fun x => ‖U x‖^2) μ := (Lp.memLp U).integrable_norm_pow (by norm_num)
  have hJInt : Integrable J μ := hInt
  have hsum := integral_mono_ae hRInt ((hUInt.const_mul L).add (hJInt.const_mul D)) hpoint
  change (∫ x, ‖R x‖^2 ∂μ) ≤ ∫ x, L * ‖U x‖^2 + D * J x ∂μ at hsum
  rw [integral_add (hUInt.const_mul L) (hJInt.const_mul D), integral_const_mul, integral_const_mul,
    ← radialBochner_norm_sq, ← radialBochner_norm_sq] at hsum
  change ‖productRadialConjugate ϑ hv T t u - z • u‖ ^ 2 ≤ L * ‖u‖ ^ 2 + D * ∫ x, J x ∂μ
  simpa only [R, U, (radialFubini μ).norm_map] using hsum

/-- The exact finite-arithmetic-count angular carrier at a fixed laboratory
spatial total. The radial coordinate retains its Lebesgue half-density law. -/
abbrev FixedLabRadialL2 (k : ℕ) := RadialProductL2 (occupationRestMeasure k)

/-- A compact joint mass and lab-energy cut inside the retained radial cell. -/
def movingPhysicalRadialBand (ϑ : Cutoff) (v : Space3) (a b m₀ E₁ : ℝ) : Set ℝ :=
  Icc a b ∩ {y | m₀ ≤ massAt ϑ y ∧ (momentumAt ϑ v y).1 ≤ E₁}

theorem movingPhysicalRadialBand_compact (ϑ : Cutoff) (v : Space3) (a b m₀ E₁ : ℝ) :
    IsCompact (movingPhysicalRadialBand ϑ v a b m₀ E₁) := by
  unfold movingPhysicalRadialBand
  apply isCompact_Icc.inter_right
  have hm : Continuous (massAt ϑ) := by unfold massAt; fun_prop
  have hE : Continuous (fun y => (momentumAt ϑ v y).1) :=
    continuous_iff_continuousAt.mpr (fun y => (hasDerivAt_momentumAt_energy ϑ v y).continuousAt)
  exact (isClosed_le continuous_const hm).inter (isClosed_le hE continuous_const)

theorem movingPhysicalRadialBand_contains (ϑ : Cutoff) (v : Space3) (a b m₀ E₁ : ℝ)
    (h : ∀ y ∈ Icc a b, m₀ ≤ massAt ϑ y ∧ (momentumAt ϑ v y).1 ≤ E₁) :
    Ioo a b ⊆ movingPhysicalRadialBand ϑ v a b m₀ E₁ := by
  intro y hy
  exact ⟨Ioo_subset_Icc_self hy, h y (Ioo_subset_Icc_self hy)⟩

/-- Matrix-entry control for any bounded fibre kernel on the exact two
occupation rest measures, using the integrated radial residual. -/
theorem fixedLabRadial_matrix_residual_le {r s : ℕ}
    (K : FixedLabRadialL2 r →L[ℂ] FixedLabRadialL2 s)
    (u e : FixedLabRadialL2 r) (v : FixedLabRadialL2 s)
    {B : ℝ} (hB : ‖e‖^2 ≤ B) :
    ‖⟪v, K (u + e)⟫_ℂ - ⟪v, K u⟫_ℂ‖ ≤ ‖v‖ * ‖K‖ * Real.sqrt B := by
  have he := Real.sqrt_le_sqrt hB
  rw [Real.sqrt_sq (norm_nonneg _)] at he
  rw [map_add, inner_add_right, add_sub_cancel_left]
  calc
    _ ≤ ‖v‖ * ‖K e‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖K‖ * ‖e‖) := mul_le_mul_of_nonneg_left (K.le_opNorm e) (norm_nonneg _)
    _ ≤ ‖v‖ * (‖K‖ * Real.sqrt B) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (norm_nonneg _)) (norm_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

/-- The matrix-entry prices can be summed over any retained finite count
and spin set, with the exact angular measure in each summand. -/
theorem fixedLabRadial_finite_count_matrix_residual_le {J : Type} (I : Finset J)
    (r s : J → ℕ) (K : ∀ j, FixedLabRadialL2 (r j) →L[ℂ] FixedLabRadialL2 (s j))
    (u e : ∀ j, FixedLabRadialL2 (r j)) (v : ∀ j, FixedLabRadialL2 (s j))
    (B : J → ℝ) (hB : ∀ j ∈ I, ‖e j‖^2 ≤ B j) :
    ‖∑ j ∈ I, (⟪v j, K j (u j + e j)⟫_ℂ - ⟪v j, K j (u j)⟫_ℂ)‖ ≤
      ∑ j ∈ I, ‖v j‖ * ‖K j‖ * Real.sqrt (B j) :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj =>
    fixedLabRadial_matrix_residual_le (K j) (u j) (e j) (v j) (hB j hj))

end QG.Scalar.Scattering
