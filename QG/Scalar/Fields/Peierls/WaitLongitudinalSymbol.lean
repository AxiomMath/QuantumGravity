import QG.Scalar.Fields.Peierls.WaitLongitudinalFourierRegularity

/-! Inversion of the angular longitudinal symbol on a screened decomposition. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Fields

open ScalarModel Boson
open private unitFrequency unitFrequency_sq normalizedMomentumDivergence normalizedLongitudinalVector
  from QG.Scalar.Fields.Peierls.WaitAngularMomentumProjection

/-- Applying the angular inverse to a full momentum with a screened free
part recovers its prescribed longitudinal spectrum at nonzero frequency. -/
theorem angularMomentumPotential_boundary {c : Constants} {p : Amp}
    {Y : Axis → Space3 → ℂ} {k : Space3} (hk : k ≠ 0) (hp : Screen k (p k)) (j : Axis) :
    angularMomentumPotential (boundaryADMMomentumSpectrum c p Y) j k = Y j k := by
  let n := unitFrequency k
  let K : ℂ := ‖k‖
  let S := ∑ i, n i * Y i k
  let P := boundaryADMMomentumSpectrum c p Y
  have hK : K ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
  have hn (i : Axis) : (k i : ℂ) = K * n i := by
    rw [show n i = unitFrequency k i from rfl, unitFrequency, Complex.ofReal_div,
      ← mul_div_assoc, mul_div_cancel_left₀ _ hK]
  have hn₂ : ∑ i, n i ^ 2 = 1 := unitFrequency_sq hk
  have hδ (j : Axis) : ∑ i, n i * (kr i j : ℂ) = n j := by
    simp [kr, apply_ite Complex.ofReal, mul_ite]
  have hFree (j : Axis) : ∑ i, n i * p k (tt i j) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hK
    simp only [Finset.mul_sum, ← mul_assoc, ← hn, hp.2.2 j]
  have hD (j : Axis) : normalizedMomentumDivergence P k j =
      (Complex.I * K) * (Y j k + (1 / 3 : ℂ) * n j * S) := by
    have hEntry (i : Axis) : n i * P k (tt i j) =
        (c.kappa : ℂ)⁻¹ * (n i * p k (tt i j)) +
        ((n i ^ 2 * Y j k + (n i * Y i k) * n j) -
          (n i * (kr i j : ℂ)) * ((2 / 3 : ℂ) * S)) * (Complex.I * K) := by
      change n i * ((c.kappa : ℂ)⁻¹ * p k (tt i j) + boundaryLongitudinalSpectrum Y k i j) = _
      simp only [boundaryLongitudinalSpectrum, hn, mul_assoc, ← Finset.mul_sum, S]
      ring
    change (∑ i, n i * P k (tt i j)) = _
    simp only [hEntry, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hFree, hn₂, hδ, mul_zero, zero_add, one_mul]
    change (Y j k + S * n j - n j * ((2 / 3 : ℂ) * S)) * (Complex.I * K) = _
    ring
  have hDot : (∑ i, n i * normalizedMomentumDivergence P k i) =
      (Complex.I * K) * ((4 / 3 : ℂ) * S) := by
    have he (i : Axis) : n i * normalizedMomentumDivergence P k i =
        (Complex.I * K) * (n i * Y i k + n i ^ 2 * ((1 / 3 : ℂ) * S)) := by
      rw [hD]
      ring
    simp only [he, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hn₂, one_mul]
    change (Complex.I * K) * (S + (1 / 3 : ℂ) * S) = _
    ring
  change -Complex.I * (normalizedMomentumDivergence P k j -
    n j / 4 * ∑ l, n l * normalizedMomentumDivergence P k l) / K = _
  rw [hD, hDot, show (Complex.I * K) * (Y j k + 1 / 3 * n j * S) -
      n j / 4 * (Complex.I * K * (4 / 3 * S)) = Complex.I * K * Y j k by ring,
    ← mul_assoc (-Complex.I), ← mul_assoc (-Complex.I)]
  simp [hK, mul_assoc, div_eq_mul_inv, mul_left_comm]

/-- One angular frequency on the potential cancels its inverse-frequency
factor, leaving the same ordered momentum weight in Lebesgue L². -/
theorem angularMomentumPotential_gradient_weight_memLp {p : Amp} {w : Space3 → ℝ}
    (hp : ∀ i j : Axis, MemLp (fun k => w k • p k (tt i j)) 2 volume)
    (j : Axis) :
    MemLp (fun k => w k • (‖k‖ • angularMomentumPotential p j k)) 2 volume := by
  have h := angularMomentumPotential_weight_memLp
    (w := fun k => w k * ‖k‖) (p := p) (fun i j => (hp i j).ae_eq (by
      filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
      rw [mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hk), mul_one])) j
  simpa only [mul_smul] using h

end QG.Scalar.Fields
