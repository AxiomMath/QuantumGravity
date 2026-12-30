import QG.Canonical.ProperChange
import QG.Canonical.EnergyFlux
import QG.Geometry.Constraints.FluxLimit
import QG.Scalar.Geometry.Dirichlet.FirstVariationParts
import QG.Scalar.Geometry.Dirichlet.PerturbHolder
import QG.Scalar.Geometry.Dirichlet.RateExpansion

/-! ADM charges on an unrestricted constrained slice of the laboratory. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical QG.Geometry
open scoped Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open QG.Canonical.ProperChange

/-- The unit-lapse density uses only the actual physical metric, its
spatial derivative, and the canonical matter and gravitational rates. -/
theorem slice_bulk_eq_ratePair (c : Constants) (A : SliceData) (x : Space3) :
    Energy.bulk c (sliceFields c A) slicePotentials x =
      canonicalBulkPart c (densityValues c (sliceFields c A) slicePotentials slicePotentials x)
        (densityRates c (sliceFields c A) slicePotentials slicePotentials x) := by
  unfold Energy.bulk canonicalBulkPart densityRatePair Fields.kinetic
  simp only [densityValues, densityRates, noShiftValues, noShiftRates, connectionOfRates,
    gamma_formula, flatGamma, connectionPair, connBulk, connFlux, densInv, metricLieOfRates,
    Matrix.of_apply, Pi.zero_apply, pow_two, add_zero, zero_mul, mul_zero, one_mul,
    Finset.sum_const_zero, zero_div, dot3]

private theorem slice_lapse_flux (c : Constants) (A : SliceData)
    (hc : SliceConstrained c A) (hh : MatSmooth 2 A.1) (hs : ∀ x, (A.1 x).IsSymm)
    (hd : ∀ x, 0 < (A.1 x).det) :
    divergence (Energy.flux A.1) = fun x => c.gamma *
      Energy.bulk c (sliceFields c A) slicePotentials x := by
  let z := sliceFields c A
  let p := slicePotentials
  have hH : z.metric c p = A.1 := sliceFields_metric c A
  funext x
  have he := Energy.lapse_eq c z p 1 (hH ▸ hh) (hH ▸ hs) (hH ▸ hd) contDiff_const x
  rw [(hc x).1, hH] at he
  have hOne (k : Axis) : partialD (1 : Function3) k x = 0 := by
    change fderiv ℝ (fun _ : Space3 => (1 : ℝ)) x (axis k) = 0
    simp
  simp only [Energy.lapse, Pi.one_apply, one_mul, hOne, zero_mul,
    Finset.sum_const_zero, zero_div, add_zero, zero_add] at he
  change Energy.bulk c z p x = divergence (Energy.flux A.1) x / c.gamma at he
  rw [eq_div_iff (gamma_pos c).ne'] at he
  rw [mul_comm, he]

/-- The outgoing translation sign is carried by the charge readout. -/
def sliceTranslationDensity (A : SliceData) (i : Axis) (x : Space3) : ℝ :=
  A.2.2.2 x * partialD A.2.2.1 i x +
    ∑ k, ∑ l, A.2.1 x k l * entryD A.1 i k l x

private theorem integral_product_change {f₀ f₁ g₀ g₁ : Function3} {T₀ T₁ Δ : ℝ}
    (hf₀ : MemLp f₀ 2 volume) (hf₁ : MemLp f₁ 2 volume)
    (hg₀ : MemLp g₀ 2 volume) (hg₁ : MemLp g₁ 2 volume)
    (hf₀T : lpNorm f₀ 2 volume ≤ T₀) (hg₁T : lpNorm g₁ 2 volume ≤ T₁)
    (hfΔ : lpNorm (f₁ - f₀) 2 volume ≤ Δ) (hgΔ : lpNorm (g₁ - g₀) 2 volume ≤ Δ) :
    |∫ x, (f₁ * g₁ - f₀ * g₀) x| ≤ Δ * (T₁ + T₀) := by
  have h₁ := spatial_holder_pair (hf₁.sub hf₀) hg₁
  have h₂ := spatial_holder_pair hf₀ (hg₁.sub hg₀)
  have he : f₁ * g₁ - f₀ * g₀ = (f₁ - f₀) * g₁ + f₀ * (g₁ - g₀) := by
    funext x
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
    ring
  rw [he]
  change |∫ x, ((f₁ - f₀) * g₁) x + (f₀ * (g₁ - g₀)) x| ≤ _
  rw [integral_add h₁.1 h₂.1]
  have hΔ : 0 ≤ Δ := lpNorm_nonneg.trans hfΔ
  calc
    _ ≤ |∫ x, ((f₁ - f₀) * g₁) x| + |∫ x, (f₀ * (g₁ - g₀)) x| := abs_add_le _ _
    _ ≤ Δ * T₁ + T₀ * Δ := add_le_add
      (h₁.2.trans (mul_le_mul hfΔ hg₁T lpNorm_nonneg hΔ))
      (h₂.2.trans (mul_le_mul hf₀T hgΔ lpNorm_nonneg (lpNorm_nonneg.trans hf₀T)))
    _ = _ := by ring

/-- The translation densities of the old and changed physical slices have
integrable quadratic rates, with the same spatial L² change price as the mass. -/
theorem slice_translation_price (c : Constants) (A₀ A₁ : SliceData) {T₀ T₁ Δ : ℝ}
    (h₀ : ∀ i, let f := fun x => (densityRates c (sliceFields c A₀) slicePotentials slicePotentials x).entry i
      MemLp f 2 volume ∧ lpNorm f 2 volume ≤ T₀)
    (h₁ : ∀ i, let f := fun x => (densityRates c (sliceFields c A₁) slicePotentials slicePotentials x).entry i
      MemLp f 2 volume ∧ lpNorm f 2 volume ≤ T₁)
    (hΔ : ∀ i, lpNorm (fun x =>
      (densityRates c (sliceFields c A₁) slicePotentials slicePotentials x).entry i -
      (densityRates c (sliceFields c A₀) slicePotentials slicePotentials x).entry i) 2 volume ≤ Δ)
    (i : Axis) :
    Integrable (sliceTranslationDensity A₀ i) ∧ Integrable (sliceTranslationDensity A₁ i) ∧
      |(∫ x, sliceTranslationDensity A₁ i x) - (∫ x, sliceTranslationDensity A₀ i x)| ≤
        10 * Δ * (T₁ + T₀) := by
  let R (A : SliceData) (j : RateIndex) := fun x =>
    (densityRates c (sliceFields c A) slicePotentials slicePotentials x).entry j
  let π : RateIndex := .inr (.inr (.inl ()))
  let ψ : RateIndex := .inr (.inr (.inr (.inl i)))
  let p (k l : Axis) : RateIndex := .inr (.inl (k,l))
  let h (k l : Axis) : RateIndex := .inl (i,k,l)
  have hRead (A : SliceData) :
      sliceTranslationDensity A i = fun x => (R A π * R A ψ) x +
        ∑ k, ∑ l, (R A (p k l) * R A (h k l)) x := by
    funext x
    simp only [sliceTranslationDensity, R, π, ψ, p, h, Pi.mul_apply, DensityRates.entry,
      densityRates, sliceFields_metric, sliceFields_momentum]
    rfl
  have hint (A : SliceData) (hRate : ∀ j, MemLp (R A j) 2 volume) :
      Integrable (sliceTranslationDensity A i) := by
    rw [hRead]
    exact (spatial_holder_pair (hRate π) (hRate ψ)).1.add
      (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
        (spatial_holder_pair (hRate (p k l)) (hRate (h k l))).1)
  have hInt₀ := hint A₀ (fun j => (h₀ j).1)
  have hInt₁ := hint A₁ (fun j => (h₁ j).1)
  let f (j k : RateIndex) := R A₁ j * R A₁ k - R A₀ j * R A₀ k
  have hf (j k) : Integrable (f j k) :=
    ((spatial_holder_pair (h₁ j).1 (h₁ k).1).1).sub ((spatial_holder_pair (h₀ j).1 (h₀ k).1).1)
  have hprice (j k) : |∫ x, f j k x| ≤ Δ * (T₁ + T₀) :=
    integral_product_change (h₀ j).1 (h₁ j).1 (h₀ k).1 (h₁ k).1 (h₀ j).2 (h₁ k).2 (hΔ j) (hΔ k)
  refine ⟨hInt₀,hInt₁,?_⟩
  rw [← integral_sub hInt₁ hInt₀]
  have he : ∀ x, sliceTranslationDensity A₁ i x - sliceTranslationDensity A₀ i x =
      f π ψ x + ∑ k, ∑ l, f (p k l) (h k l) x := by
    intro x
    rw [hRead, hRead, add_sub_add_comm, ← Finset.sum_sub_distrib]
    simp only [f, Pi.sub_apply, Finset.sum_sub_distrib]
  simp_rw [he]
  rw [integral_add (hf π ψ) (integrable_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun l _ => hf (p k l) (h k l))]
  simp_rw [integral_finsetSum _ (fun k (_ : k ∈ (Finset.univ : Finset Axis)) =>
    integrable_finsetSum _ fun l _ => hf (p k l) (h k l))]
  have hsum (k : Axis) : (∫ x, ∑ l, f (p k l) (h k l) x) =
      ∑ l, ∫ x, f (p k l) (h k l) x := integral_finsetSum _ fun l _ => hf (p k l) (h k l)
  simp_rw [hsum]
  let B := Δ * (T₁ + T₀)
  have hs (g : Axis → ℝ) (hg : ∀ k, |g k| ≤ B) : |∑ k, g k| ≤ 3 * B := by
    rw [← Real.norm_eq_abs]
    apply (norm_sum_le _ _).trans
    simpa [Axis, Real.norm_eq_abs] using Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset Axis)) => hg k
  have hs' (g : Axis → ℝ) (hg : ∀ k, |g k| ≤ 3 * B) : |∑ k, g k| ≤ 3 * (3 * B) := by
    rw [← Real.norm_eq_abs]
    apply (norm_sum_le _ _).trans
    simpa [Axis, Real.norm_eq_abs] using Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset Axis)) => hg k
  calc
    _ ≤ |∫ x, f π ψ x| + |∑ k, ∑ l, ∫ x, f (p k l) (h k l) x| := abs_add_le _ _
    _ ≤ B + 3 * (3 * B) := add_le_add (hprice π ψ) (hs' _ fun k => hs _ fun l => hprice _ _)
    _ = _ := by dsimp only [B]; ring

/-- The coordinate sphere mass on a constrained slice is its integrated
unit-lapse density when the excess connection flux vanishes. -/
theorem slice_mass_limit (c : Constants) (A : SliceData)
    (hc : SliceConstrained c A) (hh : MatSmooth 2 A.1)
    (hs : ∀ x, (A.1 x).IsSymm) (hd : ∀ x, 0 < (A.1 x).det)
    (hBulk : Integrable (Energy.bulk c (sliceFields c A) slicePotentials))
    (hEnd : Tendsto (surfaceFlux (excessFlux A.1)) atTop (𝓝 0)) :
    Tendsto (fun r => surfaceFlux (admVector A.1) r / c.gamma) atTop
      (𝓝 (∫ x, Energy.bulk c (sliceFields c A) slicePotentials x)) := by
  let F := Energy.flux A.1
  have hF : Current F := Energy.flux_current hh hd
  have hG : Current (excessFlux A.1) := excessFlux_current hh hd
  have hDiv : divergence F = _ := slice_lapse_flux c A hc hh hs hd
  have hInt : Integrable (divergence F) := by rw [hDiv]; exact hBulk.const_mul _
  have ht := ((surface_limit hF hInt).sub hEnd).div_const c.gamma
  rw [hDiv, integral_const_mul, sub_zero, mul_div_cancel_left₀ _ (gamma_pos c).ne'] at ht
  refine ht.congr fun r => ?_
  have he : F - excessFlux A.1 = admVector A.1 := by
    funext i x
    change F i x - (F i x - admVector A.1 i x) = admVector A.1 i x
    ring
  rw [← he, surfaceFlux_sub hF hG]

/-- The momentum constraint gives all three actual sphere limits using
the integrated quadratic translation densities of the same slice. -/
theorem slice_translation_limit (c : Constants) (A : SliceData)
    (hc : SliceConstrained c A) (hh : MatSmooth 2 A.1)
    (hd : ∀ x, 0 < (A.1 x).det) (hP : MatSmooth 1 A.2.1)
    (hsP : ∀ x, (A.2.1 x).IsSymm) (i : Axis)
    (hInt : Integrable (sliceTranslationDensity A i)) :
    Tendsto (fun r => -2 * surfaceFlux (momentumVector A.1 A.2.1 i) r) atTop
      (𝓝 (-(∫ x, sliceTranslationDensity A i x))) := by
  let z := sliceFields c A
  let p := slicePotentials
  let V := momentumVector A.1 A.2.1 i
  have hH : z.metric c p = A.1 := sliceFields_metric c A
  have hM : z.momentum c p = A.2.1 := sliceFields_momentum c A
  have hV : Current V := Energy.momentumVector_current (hh.of_le (by decide)) hP i
  have hDiv : divergence V = fun x => sliceTranslationDensity A i x / 2 := by
    funext x
    have he := Energy.shift_eq c z p i 1 (hH ▸ hh) (hH ▸ hd)
      (hM ▸ hP) (hM ▸ hsP) contDiff_const x
    rw [(hc x).2 i] at he
    have hOne (k : Axis) : partialD (1 : Function3) k x = 0 := by
      change fderiv ℝ (fun _ : Space3 => (1 : ℝ)) x (axis k) = 0
      simp
    simp only [Energy.shift, Pi.one_apply, one_mul, hOne, zero_mul,
      Finset.sum_const_zero, mul_zero, add_zero, zero_add, hH, hM] at he
    change sliceTranslationDensity A i x = 2 * divergence V x at he
    linarith only [he]
  have hDivInt : Integrable (divergence V) := by rw [hDiv]; exact hInt.div_const _
  have ht := (surface_limit hV hDivInt).const_mul (-2 : ℝ)
  rw [hDiv, integral_div, show (-2 : ℝ) * ((∫ x, sliceTranslationDensity A i x) / 2) =
    -(∫ x, sliceTranslationDensity A i x) by ring] at ht
  exact ht

set_option maxHeartbeats 1700000 in
/-- The charges are built from the actual ADM slice of a development. -/
theorem slice_endCharge (c : Constants) (Z : Development) (t : ℝ)
    (hc : SliceConstrained c (sliceData c Z t))
    (hh : MatSmooth 2 (Lab.sliceMetric Z t))
    (hs : ∀ x, (Lab.sliceMetric Z t x).IsSymm)
    (hd : ∀ x, 0 < (Lab.sliceMetric Z t x).det)
    (hP : MatSmooth 1 (Lab.sliceMomentum c Z t))
    (hsP : ∀ x, (Lab.sliceMomentum c Z t x).IsSymm)
    (hBulk : Integrable (Energy.bulk c (sliceFields c (sliceData c Z t)) slicePotentials))
    (hInt : ∀ i, Integrable (sliceTranslationDensity (sliceData c Z t) i))
    (hEnd : Tendsto (surfaceFlux (excessFlux (Lab.sliceMetric Z t))) atTop (𝓝 0)) :
    Lab.EndCharge c Z t
      ((∫ x, Energy.bulk c (sliceFields c (sliceData c Z t)) slicePotentials x),
        WithLp.toLp 2 (fun i => -(∫ x, sliceTranslationDensity (sliceData c Z t) i x))) := by
  let A := sliceData c Z t
  have hm := slice_mass_limit c A hc hh hs hd hBulk hEnd
  have hp (i : Axis) := slice_translation_limit c A hc hh hd hP hsP i (hInt i)
  unfold Lab.EndCharge
  exact And.intro hm hp

end QG.Scalar.Geometry.AuxiliaryPrice
