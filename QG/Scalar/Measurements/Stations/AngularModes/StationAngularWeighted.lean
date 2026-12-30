import QG.Scalar.Measurements.Stations.AngularModes.StationAngularExpansionMass
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularLattice
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularUpper

/-! Uniform derivative and odd-moment estimates for the normalized raw waves. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open scoped BigOperators ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The squared Laplacian norm loses four powers of the scale per iterate
and retains the squared normalization of the raw waves. -/
theorem StationAngularCutoff.raw_laplace {O : Disk} {p : ℕ} (T : StationAngularCutoff O p)
    (L A u D : ℝ) (r : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {N : ℕ} {k : Scale N} (G : StationAngularLattice k p L A u D)
      (a : Fin k.cols × Fin k.s → ℝ),
      let f := stationPotentialSum (fun i => T.raw N (G.m i)) a
      (∫ n : Angle, (((QG.Scalar.Laboratory.angularLaplace^[r]) f) n.val)^2 ∂solid) ≤
        C * (N:ℝ)^(4*r)/(N:ℝ)^4 * ∑ i, (a i)^2 := by
  let base := 1 + L + A + u + D
  obtain ⟨C, hC, hMass⟩ := (StationAngularExpansion.iterate T.bump_smooth
    T.bump_nonzero_first r).mass (T := T)
  refine ⟨C * (base^(2*r))^2, mul_nonneg hC (sq_nonneg _), ?_⟩
  intro N k G a
  dsimp only
  rw [T.raw_sum]
  have hPower : (((base * (N:ℝ))^(2*r))^2) =
      (base^(2*r))^2 * (N:ℝ)^(4*r) := by
    simp only [mul_pow, ← pow_mul, show (2*r)*2 = 4*r by omega]
  have hSum : (∑ i, (a i / (N:ℝ)^2)^2) = (∑ i, (a i)^2) / (N:ℝ)^4 := by
    simp only [div_pow, ← pow_mul, Nat.reduceMul, Finset.sum_div]
  calc
    _ ≤ C * (((base * (N:ℝ))^(2*r))^2) * ∑ i, (a i / (N:ℝ)^2)^2 :=
      hMass G.m.injective G.positive G.bounds.1 G.bounds.2 0 (fun i => a i / (N:ℝ)^2)
    _ = C * (base^(2*r))^2 * (N:ℝ)^(4*r)/(N:ℝ)^4 * ∑ i, (a i)^2 := by
      rw [hPower, hSum]
      ring

/-- The monomial moment of a normalized raw synthesis costs at most two
powers of the scale per degree, uniformly over its lattice and coefficients. -/
theorem StationAngularCutoff.raw_moment {O : Disk} {p : ℕ} (T : StationAngularCutoff O p)
    (L A u D : ℝ) (r : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {N : ℕ} {k : Scale N} (G : StationAngularLattice k p L A u D)
      (a : Fin k.cols × Fin k.s → ℝ),
      stationOddMoment (Polynomial.X^r) (stationPotentialSum (fun i => T.raw N (G.m i)) a) ≤
        C * (N:ℝ)^(2*r) * ∑ i, (a i)^2 := by
  obtain ⟨C₀, hC₀, hMass₀⟩ := T.raw_laplace L A u D 0
  obtain ⟨C₁, hC₁, hMass₁⟩ := T.raw_laplace L A u D (r+2)
  refine ⟨C₀ + C₁, add_nonneg hC₀ hC₁, ?_⟩
  intro N k G a
  let f := stationPotentialSum (fun i => T.raw N (G.m i)) a
  have hf : ContDiff ℝ ∞ f := by
    unfold f
    rw [T.raw_sum]
    exact stationAngularWave_smooth T.bump_smooth T.bump_nonzero_first _ _ _ _
  let t := (N:ℝ)^(2*r+4)
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr G.scale
  have ht : 0 < t := pow_pos hN _
  have hLow : (∫ n : Angle, (f n.val)^2 ∂solid) ≤ C₀ / (N:ℝ)^4 * ∑ i, (a i)^2 := by
    simpa only [Function.iterate_zero_apply, Nat.mul_zero, pow_zero, mul_one] using hMass₀ G a
  calc
    _ ≤ t * (∫ n : Angle, (f n.val)^2 ∂solid) +
        t⁻¹ * (∫ n : Angle, (((QG.Scalar.Laboratory.angularLaplace^[r+2]) f) n.val)^2 ∂solid) :=
      stationAngularUpper hf r ht
    _ ≤ t * (C₀ / (N:ℝ)^4 * ∑ i, (a i)^2) +
        t⁻¹ * (C₁ * (N:ℝ)^(4*(r+2)) / (N:ℝ)^4 * ∑ i, (a i)^2) :=
      add_le_add (mul_le_mul_of_nonneg_left hLow ht.le)
        (mul_le_mul_of_nonneg_left (hMass₁ G a) (inv_nonneg.mpr ht.le))
    _ = (C₀ + C₁) * (N:ℝ)^(2*r) * ∑ i, (a i)^2 := by
      rw [show 4*(r+2) = (2*r+4) + 2*r + 4 by omega]
      dsimp only [t]
      simp only [pow_add]
      field_simp [hN.ne']


end QG.Scalar.Measurements.Stations
