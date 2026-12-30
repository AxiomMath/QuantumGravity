import QG.Scalar.Scattering.Radial.RadialL1Price
import QG.Scalar.Scattering.Radial.OccupationRadialPhase
import QG.Scalar.Scattering.Radial.RadialSpectator

/-! The derivative graph consumed by the moving-band radial estimate. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass QG.Canonical.ActiveBands

open private norm_sq_radialL2 from QG.Scalar.Scattering.Radial.RadialFreeLimit
open private freeRadialSchwartz_zero_sq from QG.Scalar.Scattering.Radial.RadialIntegratedPrice
open private radialBochner_norm_sq from QG.Scalar.Scattering.Radial.RadialProductFree

private theorem intervalIntegral_sq_le_length_mul_sq {a b : ℝ} (hab : a < b)
    {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ y in a..b, g y)^2 ≤ (b-a) * (∫ y in a..b, (g y)^2) := by
  let L := b-a
  let A := ∫ y in a..b, g y
  let c := A/L
  have hL : 0 < L := sub_pos.mpr hab
  have hI {f : ℝ → ℝ} (h : Continuous f) : IntervalIntegrable f volume a b :=
    h.intervalIntegrable a b
  have hlin : (∫ y in a..b, (g y-c)^2) = (∫ y in a..b, (g y)^2) - 2*c*A + L*c^2 := by
    calc
      _ = ∫ y in a..b, (g y)^2 - (2*c)*g y + c^2 := by
        apply intervalIntegral.integral_congr
        intro y _
        ring
      _ = _ := by
        have hadd := intervalIntegral.integral_add
          (f := fun y => (g y)^2 - (2*c)*g y) (g := fun _ => c^2)
          (hI ((hg.pow 2).sub (continuous_const.mul hg))) (hI continuous_const)
        have hsub := intervalIntegral.integral_sub
          (f := fun y => (g y)^2) (g := fun y => (2*c)*g y)
          (hI (hg.pow 2)) (hI (continuous_const.mul hg))
        rw [hadd, hsub, intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  have hnon := intervalIntegral.integral_nonneg (μ := volume) hab.le (fun y _ => sq_nonneg (g y-c))
  rw [hlin] at hnon
  have hmul := mul_nonneg hL.le hnon
  have he : L * ((∫ y in a..b, (g y)^2) - 2*c*A + L*c^2) =
      L * (∫ y in a..b, (g y)^2) - A^2 := by
    dsimp only [c]
    field_simp [hL.ne']
    ring
  rw [he, sub_nonneg] at hmul
  exact hmul

/-- A compact radial section needs an integrated first derivative and its
ordinary square norm to supply the L¹ numerator. -/
theorem radial_l1_numerator_sq_le_graph {a b k : ℝ} (hab : a < b)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) :
    (∫ y in a..b, ‖deriv f y‖ + ‖f y‖ * k)^2 ≤
      2 * (b-a) * ((∫ y in a..b, ‖deriv f y‖^2) + k^2 * (∫ y in a..b, ‖f y‖^2)) := by
  have h₁ := hf.continuous_deriv_one.norm
  have h₀ := hf.continuous.norm
  let g : ℝ → ℝ := fun y => ‖deriv f y‖ + ‖f y‖ * k
  have hg : Continuous g := h₁.add (h₀.mul_const k)
  have hI {F : ℝ → ℝ} (h : Continuous F) : IntervalIntegrable F volume a b :=
    h.intervalIntegrable a b
  refine (intervalIntegral_sq_le_length_mul_sq hab hg).trans ?_
  have hpt : ∀ y ∈ Icc a b, g y ^ 2 ≤ 2*(‖deriv f y‖^2 + k^2*‖f y‖^2) := by
    intro y _
    dsimp only [g]
    nlinarith only [sq_nonneg (‖deriv f y‖ - k * ‖f y‖)]
  have hmono := intervalIntegral.integral_mono_on hab.le (hI (hg.pow 2))
    (hI (continuous_const.mul ((h₁.pow 2).add (continuous_const.mul (h₀.pow 2))))) hpt
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply] at hmono
  have hadd := intervalIntegral.integral_add
    (f := fun y => ‖deriv f y‖^2) (g := fun y => k^2*‖f y‖^2)
    (hI (h₁.pow 2)) (hI (continuous_const.mul (h₀.pow 2)))
  rw [intervalIntegral.integral_const_mul, hadd, intervalIntegral.integral_const_mul] at hmono
  exact (mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hab.le)).trans_eq (by ring)

/-- Quantitative bound on the exact product graph of an unmodulated radial
column and its first radial derivative. The derivative is an L² section;
no pointwise derivative supremum is required. -/
theorem activeBand_product_signed_radial_graph_price (d : Data) (ϑ : Cutoff) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X : Type} [MeasurableSpace X] (μ : Measure X)
      {v : X → Space3} (hv : Measurable v) (j : ℕ) {a b : ℝ} (_hab : a < b)
      {S : Set ℝ} (hS : MeasurableSet S) (_hInc : Ioo a b ⊆ S)
      (u g : RadialProductL2 μ) {m₀ E₁ : ℝ} (_hm₀ : 0 < m₀) (_hE₁ : 0 < E₁),
      (∀ᵐ x ∂μ, radialSection u x = 0 ∨ ∃ (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
        (hfs : ∀ y ∉ Ioo a b, f y = 0),
        radialSection u x = (freeRadialSchwartz ϑ (v x) 0 hf hfs).toLp 2 volume ∧
        (∀ᵐ y ∂volume, radialSection g x y = deriv f y) ∧
        ∀ y ∈ Icc a b, m₀ ≤ massAt ϑ y ∧ (momentumAt ϑ (v x) y).1 ≤ E₁) →
      ∀ t ≠ (0 : ℝ),
      let m := m₀^2/E₁
      let k := (2*E₁)/(m/2)
      let z := if 0 < t then Complex.I else -Complex.I
      ‖productRadialConjugate ϑ hv (compressedRadialBandOperator ϑ (width d j) hS) t u - z • u‖^2 ≤
        (C / (width d j * (|t| * m / (4 * Real.pi)))^(n+1))^2 * ‖u‖^2 +
        ((radialMultiplierBound ϑ + 1)^2 / (|t| * m / 2)) *
          (2 * (b-a) * (‖g‖^2 + k^2 * ‖u‖^2)) := by
  obtain ⟨C, hC, hp⟩ := activeBand_product_signed_moving_l1_price d ϑ n
  refine ⟨C, hC, ?_⟩
  intro X _ μ v hv j a b hab S hS hInc u g m₀ E₁ hm₀ hE₁ hcol t ht
  let m := m₀^2/E₁
  let k := (2*E₁)/(m/2)
  have hk : 0 ≤ k := by dsimp [k, m]; positivity
  let U := radialFubini μ u
  let G := radialFubini μ g
  let B x := 2 * (b-a) * (‖G x‖^2 + k^2 * ‖U x‖^2)
  let N x := Real.sqrt (B x)
  have hB x : 0 ≤ B x := by dsimp [B]; positivity [sub_nonneg.mpr hab.le]
  have hN x : N x ^ 2 = B x := Real.sq_sqrt (hB x)
  have hU : Integrable (fun x => ‖U x‖^2) μ := (Lp.memLp U).integrable_norm_pow (by norm_num)
  have hG : Integrable (fun x => ‖G x‖^2) μ := (Lp.memLp G).integrable_norm_pow (by norm_num)
  have hInt : Integrable (fun x => N x ^ 2) μ := by
    simp only [hN]
    exact (hG.add (hU.const_mul (k^2))).const_mul (2*(b-a))
  have hcol' : ∀ᵐ x ∂μ, radialSection u x = 0 ∨ 0 ≤ N x ∧ ∃ (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
      (hfs : ∀ y ∉ Ioo a b, f y = 0),
      radialSection u x = (freeRadialSchwartz ϑ (v x) 0 hf hfs).toLp 2 volume ∧
      (∀ y ∈ Icc a b, m₀ ≤ massAt ϑ y ∧ (momentumAt ϑ (v x) y).1 ≤ E₁) ∧
      (∫ y in a..b, ‖deriv f y‖ + ‖f y‖*(2*E₁)/(m/2)) ≤ N x := by
    filter_upwards [hcol, ae_radialFubini u, ae_radialFubini g] with x hx hu hg
    rcases hx with hzero | ⟨f, hf, hfs, hfx, hdx, hphase⟩
    · exact Or.inl hzero
    refine Or.inr ⟨Real.sqrt_nonneg _, f, hf, hfs, hfx, hphase, ?_⟩
    have hdx' : (∫ y : ℝ, ‖deriv f y‖ ^ 2) = ‖G x‖^2 := by
      rw [show G x = radialSection g x from hg, norm_sq_radialL2]
      exact integral_congr_ae (hdx.mono fun y h => by simp only [h])
    have hfx' : (∫ y : ℝ, ‖f y‖ ^ 2) = ‖U x‖^2 := by
      rw [show U x = radialSection u x from hu, hfx, freeRadialSchwartz_zero_sq]
    have hGI : Integrable (fun y : ℝ => ‖deriv f y‖^2) := by
      apply ((Lp.memLp (radialSection g x)).integrable_norm_pow (by norm_num : 2 ≠ 0)).congr
      exact hdx.mono fun y h => by simp only [h]
    have hUI : Integrable (fun y : ℝ => ‖f y‖^2) := by
      have h := ((freeRadialSchwartz ϑ (v x) 0 hf hfs).memLp 2 volume).integrable_norm_pow
        (by norm_num : 2 ≠ 0)
      convert h using 1
      ext y
      change ‖f y‖^2 = ‖freeRadialColumn ϑ (v x) f 0 y‖^2
      simp [freeRadialColumn, cis]
    have hder : (∫ y in a..b, ‖deriv f y‖^2) ≤ ‖G x‖^2 := by
      rw [← hdx', intervalIntegral.integral_of_le hab.le]
      exact setIntegral_le_integral hGI (Eventually.of_forall fun _ => sq_nonneg _)
    have hfct : (∫ y in a..b, ‖f y‖^2) ≤ ‖U x‖^2 := by
      rw [← hfx', intervalIntegral.integral_of_le hab.le]
      exact setIntegral_le_integral hUI (Eventually.of_forall fun _ => sq_nonneg _)
    have hA : 0 ≤ ∫ y in a..b, ‖deriv f y‖ + ‖f y‖*k :=
      intervalIntegral.integral_nonneg hab.le (fun _ _ => by positivity)
    have hSq := (radial_l1_numerator_sq_le_graph hab (hf.of_le (by simp))).trans
      (mul_le_mul_of_nonneg_left (add_le_add hder (mul_le_mul_of_nonneg_left hfct (sq_nonneg k)))
        (mul_nonneg (by norm_num) (sub_nonneg.mpr hab.le)))
    have hs := Real.sqrt_le_sqrt hSq
    rw [Real.sqrt_sq hA] at hs
    simpa only [N, B, k, mul_div_assoc] using hs
  have hprice := hp μ hv j hab hS hInc u hm₀ hE₁ N hInt hcol' t ht
  have hi : (∫ x, N x^2 ∂μ) = 2 * (b-a) * (‖g‖^2 + k^2 * ‖u‖^2) := by
    simp only [hN, B]
    rw [integral_const_mul, integral_add hG (hU.const_mul _), integral_const_mul, ← radialBochner_norm_sq,
      ← radialBochner_norm_sq, (radialFubini μ).norm_map, (radialFubini μ).norm_map]
  rwa [hi] at hprice

end QG.Scalar.Scattering
