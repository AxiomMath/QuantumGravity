import QG.Scalar.Scattering.Radial.RadialSignedPrice
import QG.Scalar.Scattering.Radial.RadialActiveBands

/-! The signed radial price on the actual finite-band widths after restriction
to a measurable log-mass fibre interval. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass QG.Canonical.ActiveBands

private abbrev RadialL2 := Lp ℂ 2 (volume : Measure ℝ)

private def radialCutValue {S : Set ℝ} (hS : MeasurableSet S) (u : RadialL2) : RadialL2 :=
  ((Lp.memLp u).indicator hS.nullMeasurableSet).toLp (S.indicator u)

private theorem radialCutValue_ae {S : Set ℝ} (hS : MeasurableSet S) (u : RadialL2) :
    ⇑(radialCutValue hS u) =ᵐ[volume] S.indicator u :=
  ((Lp.memLp u).indicator hS.nullMeasurableSet).coeFn_toLp

/-- Multiplication by the indicator of a measurable radial band on the
Lebesgue half-density space. -/
def radialBandProjection {S : Set ℝ} (hS : MeasurableSet S) : RadialL2 →ₗ[ℂ] RadialL2 where
  toFun := radialCutValue hS
  map_add' u v := by
    apply Lp.ext
    filter_upwards [radialCutValue_ae hS (u+v), radialCutValue_ae hS u, radialCutValue_ae hS v,
      Lp.coeFn_add u v, Lp.coeFn_add (radialCutValue hS u) (radialCutValue hS v)] with y ha hu hv h₁ h₂
    by_cases hy : y ∈ S
    · simp only [ha, hu, hv, h₁, h₂, indicator_of_mem hy, Pi.add_apply]
    · simp only [ha, hu, hv, h₂, indicator_of_notMem hy, Pi.add_apply, add_zero]
  map_smul' z u := by
    apply Lp.ext
    filter_upwards [radialCutValue_ae hS (z • u), radialCutValue_ae hS u,
      Lp.coeFn_smul z u, Lp.coeFn_smul z (radialCutValue hS u)] with y ha hu h₁ h₂
    by_cases hy : y ∈ S
    · simp only [ha, hu, h₁, h₂, indicator_of_mem hy, Pi.smul_apply, RingHom.id_apply]
    · simp only [ha, hu, h₂, indicator_of_notMem hy, Pi.smul_apply, RingHom.id_apply, smul_zero]

theorem radialBandProjection_norm_le {S : Set ℝ} (hS : MeasurableSet S) (u : RadialL2) :
    ‖radialBandProjection hS u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [radialCutValue_ae hS u] with y hy
  change ‖radialCutValue hS u y‖ ≤ ‖u y‖
  rw [hy]
  by_cases h : y ∈ S
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h, norm_zero]
    exact norm_nonneg _

private theorem radialBandProjection_fixed {S : Set ℝ} (hS : MeasurableSet S) (u : RadialL2)
    (hu : ∀ᵐ y ∂volume, y ∉ S → u y = 0) : radialBandProjection hS u = u := by
  apply Lp.ext
  filter_upwards [radialCutValue_ae hS u, hu] with y h h₀
  change radialCutValue hS u y = u y
  rw [h]
  by_cases hy : y ∈ S
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy, h₀ hy]

theorem radialBandProjection_free_commute {S : Set ℝ} (hS : MeasurableSet S)
    (ϑ : Cutoff) (v : Space3) (t : ℝ) (u : RadialL2) :
    radialBandProjection hS (freeRadialPhase ϑ v t u) =
      freeRadialPhase ϑ v t (radialBandProjection hS u) := by
  change radialCutValue hS (freeRadialPhase ϑ v t u) =
    freeRadialPhase ϑ v t (radialCutValue hS u)
  apply Lp.ext
  filter_upwards [radialCutValue_ae hS (freeRadialPhase ϑ v t u), radialCutValue_ae hS u,
    freeRadialPhase_ae ϑ v t u, freeRadialPhase_ae ϑ v t (radialCutValue hS u)] with y ha hu h₁ h₂
  by_cases hy : y ∈ S
  · rw [ha, indicator_of_mem hy, h₁, h₂]
    simp only [freeRadialColumn, hu, indicator_of_mem hy]
  · rw [ha, indicator_of_notMem hy, h₂, freeRadialColumn, hu, indicator_of_notMem hy, mul_zero]

/-- Any prescribed finite set of retained angular bands has a common positive
width floor in the actual canonical width schedule. -/
theorem activeBand_finite_width_floor (d : Data) (N : ℕ) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ j ≤ N, w₀ ≤ width d j := by
  obtain ⟨j, -, hj⟩ := (Finset.range (N+1)).exists_min_image (width d)
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
  exact ⟨width d j, (width_bounds d j).1,
    fun k hk => hj k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))⟩

/-- Both-end measurable radial compression on the canonical active-band width
has the same quantitative signed price on a compact smooth band column. -/
theorem activeBand_compressed_signed_moving_price (d : Data) (ϑ : Cutoff) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (v : Space3) {a b : ℝ} (_hab : a < b)
      {S : Set ℝ} (hS : MeasurableSet S) (_hInc : Ioo a b ⊆ S) {f : ℝ → ℂ}
      (hf : ContDiff ℝ ∞ f) (hfs : ∀ y ∉ Ioo a b, f y = 0)
      {m₀ E₁ F₀ F₁ : ℝ} (_hm₀ : 0 < m₀) (_hE₁ : 0 < E₁) (_hF₀ : 0 ≤ F₀) (_hF₁ : 0 ≤ F₁),
      (∀ y ∈ Icc a b, m₀ ≤ massAt ϑ y ∧ (momentumAt ϑ v y).1 ≤ E₁ ∧
        ‖f y‖ ≤ F₀ ∧ ‖deriv f y‖ ≤ F₁) → ∀ t ≠ (0 : ℝ),
      let u := (freeRadialSchwartz ϑ v 0 hf hfs).toLp 2 volume
      let P := radialBandProjection hS
      let m := m₀^2/E₁
      let sign := if 0 < t then Complex.I else -Complex.I
      ‖freeRadialPhase ϑ v (-t) (P (radialFourierOperator ϑ (width d j)
          (P (freeRadialPhase ϑ v t u)))) - sign • u‖ ^ 2 ≤
        (C/((width d j)*(|t| * m/(4*Real.pi)))^(n+1))^2 * (∫ y, ‖f y‖ ^ 2) +
        (radialMultiplierBound ϑ + 1)^2 *
          (((b-a)*(F₁+F₀*(2*E₁)/(m/2)))^2 / (|t| * m/2)) := by
  obtain ⟨C, hC, h⟩ := radialPV_signed_moving_band_price ϑ n
  refine ⟨C, hC, ?_⟩
  intro j v a b hab S hS hInc f hf hfs m₀ E₁ F₀ F₁ hm₀ hE₁ hF₀ hF₁ hband t ht
  let u := (freeRadialSchwartz ϑ v 0 hf hfs).toLp 2 volume
  let g := (freeRadialSchwartz ϑ v t hf hfs).toLp 2 volume
  let P := radialBandProjection hS
  let z := if 0 < t then Complex.I else -Complex.I
  let T := radialFourierOperator ϑ (width d j)
  have heq : freeRadialPhase ϑ v t u = g := by
    apply Lp.ext
    filter_upwards [freeRadialPhase_ae ϑ v t u,
      (freeRadialSchwartz ϑ v 0 hf hfs).coeFn_toLp 2 volume,
      (freeRadialSchwartz ϑ v t hf hfs).coeFn_toLp 2 volume] with y ht' h₀ hₜ
    change (freeRadialPhase ϑ v t u) y = g y
    rw [ht', freeRadialColumn, show u y = _ from h₀, show g y = _ from hₜ]
    change cis (-(t * (momentumAt ϑ v y).1)) * freeRadialColumn ϑ v f 0 y =
      freeRadialColumn ϑ v f t y
    simp [freeRadialColumn, cis]
  have hPg : P g = g := by
    apply radialBandProjection_fixed hS
    filter_upwards [(freeRadialSchwartz ϑ v t hf hfs).coeFn_toLp 2 volume] with y hy hnot
    change g y = 0
    rw [show g y = _ from hy]
    change freeRadialColumn ϑ v f t y = 0
    rw [freeRadialColumn, hfs y (fun hmem => hnot (hInc hmem)), mul_zero]
  have hu : freeRadialPhase ϑ v (-t) g = u := by
    rw [← heq, freeRadialPhase_neg_apply]
  have he : freeRadialPhase ϑ v (-t) (P (T (P (freeRadialPhase ϑ v t u)))) - z • u =
      freeRadialPhase ϑ v (-t) (P (T g - z • g)) := by
    rw [heq, hPg, map_sub, map_smul, hPg, map_sub, map_smul, hu]
  change ‖freeRadialPhase ϑ v (-t) (P (T (P (freeRadialPhase ϑ v t u)))) - z • u‖ ^ 2 ≤ _
  rw [he, (freeRadialPhase ϑ v (-t)).norm_map]
  exact (pow_le_pow_left₀ (norm_nonneg _) (radialBandProjection_norm_le hS (T g - z • g)) 2).trans
    (h v hab hf hfs hm₀ hE₁ hF₀ hF₁ hband (width d j) (width_bounds d j).1 t ht)

end QG.Scalar.Scattering
