import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredNegativeWeight
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockNumberTransport

/-! Compare the negative frozen weight to the original Fock number on
the physical cell, with no upper occupation cutoff. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Spectral
open private upperFrozenObservable frozenSectors from QG.Scalar.Scattering.UpperClock.Operators.UpperFrozenProjection
open private norm_le_of_wave_norm_le from QG.Scalar.Scattering.UpperClock.Operators.UpperFrozenClip
open private radialNumberObservable from QG.Scalar.Scattering.Radial.RadialClip
open private liftSectors from QG.Scalar.Scattering.LowerClock.LiftCoreForm
open private upperFrozenCount_le_sector from QG.Scalar.Scattering.UpperClock.Operators.UpperFrozenCompression
open private inverseClipSymbol_norm_le from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredNegativeWeight

variable {c : Constants} {x : Realized c}

private theorem upperNegativeSymbol_borel (K r : ℕ) :
    IsBoundedBorel (fun k : ℕ => (((1 + max K k : ℕ) : ℂ)^r)⁻¹) :=
  ⟨measurable_of_countable _, 1, fun k => by
    simpa only [radialClipSymbol, min_self] using inverseClipSymbol_norm_le K k r k⟩

private theorem upperNegativeSymbol_norm (K r k : ℕ) :
    ‖((((1 + max K k : ℕ) : ℂ)^r)⁻¹)‖ =
      (((1 + max K k : ℕ) : ℝ)^r)⁻¹ := by
  rw [norm_inv, norm_pow, Complex.norm_natCast]

/-- The ordinary weight in the cell estimates is exactly the inverse
number multiplier used for the outgoing Fock graph. -/
theorem rareReturn_upper_negative_number_eq (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (r : ℕ) :
    radialNegativeWeight (radialNumber x) 0 r = closingInverseNumber S c.hbar r := by
  apply ContinuousLinearMap.ext
  intro v
  apply wave_extensionality x.F
  intro n
  have hN := radialNumberObservable.spectral_bounded (liftSectors x)
    (upperNegativeSymbol_borel 0 r) n v
  have hC := (S.number_graph (hbar := c.hbar) (closingInverseNumberSymbol_borel r).1 v
    (closingInverseNumber S c.hbar r v)).mp
    (graphBounded (S.fock c.hbar).number (closingInverseNumberSymbol_borel r) v) n
  change ∀ᵐ k ∂volume, (S.fock c.hbar).wave n (closingInverseNumber S c.hbar r v) k =
    closingInverseNumberSymbol r (n : ℝ) • (S.fock c.hbar).wave n v k at hC
  rw [← hF] at hC
  filter_upwards [hN, hC] with k hn hc
  change x.F.wave n (radialNegativeWeight (radialNumber x) 0 r v) k = _ at hn
  change x.F.wave n (closingInverseNumber S c.hbar r v) k = _ at hc
  rw [hn, hc]
  congr 1
  simp only [radialNumberObservable, closingInverseNumberSymbol, zero_max,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast, Nat.cast_add, Nat.cast_one]

/-- On the physical energy band the omitted count is at most the
plateau size, so the inverse frozen weight costs at most (2^r)
times the original inverse count in the Fock norm. -/
theorem rareReturn_upper_negative_frozen_le {u : ℝ} (hu : 1 ≤ u) (r : ℕ)
    {v : x.H.E} (hv : boundedEnergy x (c.mass*u) v) :
    ‖radialNegativeWeight (upperFrozenSpectral x u) ⌈(1+u)^66⌉₊ r v‖ ≤
      (2 : ℝ)^r * ‖radialNegativeWeight (radialNumber x) 0 r v‖ := by
  let K := ⌈(1+u)^66⌉₊
  apply norm_le_of_wave_norm_le x (by positivity)
  intro n i
  have hF := (upperFrozenObservable c u).spectral_bounded (frozenSectors x)
    (upperNegativeSymbol_borel K r) n v
  have hN := radialNumberObservable.spectral_bounded (liftSectors x)
    (upperNegativeSymbol_borel 0 r) n v
  filter_upwards [hF, hN, upperFrozenCount_sector_le_add_of_boundedEnergy hu hv n] with k hf hn hcount
  change x.F.wave n (radialNegativeWeight (upperFrozenSpectral x u) K r v) k = _ at hf
  change x.F.wave n (radialNegativeWeight (radialNumber x) 0 r v) k = _ at hn
  rw [hf, hn]
  let f := upperFrozenCount c u (c.hbar • k)
  change ‖((((1 + max K f : ℕ) : ℂ)^r)⁻¹) * x.F.wave n v k i‖ ≤
    (2 : ℝ)^r * ‖((((1 + max 0 n : ℕ) : ℂ)^r)⁻¹) * x.F.wave n v k i‖
  by_cases hz : x.F.wave n v k = 0
  · rw [hz, Pi.zero_apply]
    simp
  have hbase : ((1 + n : ℕ) : ℝ) ≤ 2 * ((1 + max K f : ℕ) : ℝ) := by
    exact_mod_cast (show 1+n ≤ 2*(1+max K f) from by
      have hn := hcount hz
      change n ≤ f + K at hn
      omega)
  rw [norm_mul, norm_mul, ← mul_assoc, upperNegativeSymbol_norm, upperNegativeSymbol_norm,
    zero_max]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (1+n)) hbase r
  rw [mul_pow] at hp
  have h₁ : 0 < (((1+n : ℕ) : ℝ)^r) := by positivity
  have h₂ : 0 < (((1+max K f : ℕ) : ℝ)^r) := by positivity
  rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ h₂ h₁, one_mul]
  exact hp

/-- The plateau in the frozen count costs at most its own inverse-weight
price when switching from ordinary number to the frozen estimate. -/
theorem rareReturn_upper_negative_number_le_frozen (u : ℝ) (K r : ℕ)
    (v : x.H.E) :
    ‖radialNegativeWeight (radialNumber x) 0 r v‖ ≤
      (((1 + K : ℕ) : ℝ)^r) * ‖radialNegativeWeight (upperFrozenSpectral x u) K r v‖ := by
  apply norm_le_of_wave_norm_le x (by positivity)
  intro n i
  have hF := (upperFrozenObservable c u).spectral_bounded (frozenSectors x)
    (upperNegativeSymbol_borel K r) n v
  have hN := radialNumberObservable.spectral_bounded (liftSectors x)
    (upperNegativeSymbol_borel 0 r) n v
  filter_upwards [hF, hN] with k hf hn
  change x.F.wave n (radialNegativeWeight (upperFrozenSpectral x u) K r v) k = _ at hf
  change x.F.wave n (radialNegativeWeight (radialNumber x) 0 r v) k = _ at hn
  rw [hn, hf]
  let f := upperFrozenCount c u (c.hbar • k)
  change ‖((((1 + max 0 n : ℕ) : ℂ)^r)⁻¹) * x.F.wave n v k i‖ ≤
    (((1 + K : ℕ) : ℝ)^r) * ‖((((1 + max K f : ℕ) : ℂ)^r)⁻¹) * x.F.wave n v k i‖
  rw [norm_mul, norm_mul, ← mul_assoc, upperNegativeSymbol_norm, upperNegativeSymbol_norm,
    zero_max]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hcount : f ≤ n := upperFrozenCount_le_sector c u _
  have hbase : 1 + max K f ≤ (1 + K) * (1 + n) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
    omega
  have hbaseR : ((1 + max K f : ℕ) : ℝ) ≤ ((1 + K : ℕ) : ℝ) * ((1 + n : ℕ) : ℝ) := by
    exact_mod_cast hbase
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (1 + max K f)) hbaseR r
  rw [mul_pow] at hp
  have hn₀ : 0 < (((1 + n : ℕ) : ℝ)^r) := by positivity
  have hf₀ : 0 < (((1 + max K f : ℕ) : ℝ)^r) := by positivity
  rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ hn₀ hf₀, one_mul]
  exact hp

end QG.Scalar.Fields
