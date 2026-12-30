import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicTransport

/-! The signed spatial characteristic estimate from pointwise prices of
the differentiated longitudinal source and attained transport rows. -/

noncomputable section
open MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped Interval

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- The differentiated longitudinal coefficients only multiply a
`Q μ`-priced lifted rate. After separating out the physical configuration
mean gradient, all remaining products cost at most order `μ`. -/
theorem abs_reducedSpatialCharacteristic_terms_le
    {μ Q L C R K E B R₁ a b Dv Dg β g e : ℝ}
    (hμ : 0 ≤ μ) (hQ : 0 < Q) (hL : 0 ≤ L) (hLμ : L * μ ≤ 1)
    (hC : 0 ≤ C) (_hR : 0 ≤ R) (hK : 0 ≤ K) (_hE : 0 ≤ E) (hB : 0 ≤ B)
    (hR₁ : |R₁| ≤ R * μ)
    (ha : |a| ≤ C * (B + L * μ / Q)) (hb : |b| ≤ C * (B + L * μ / Q))
    (hDv : |Dv| ≤ C * Q * μ) (hDg : |Dg| ≤ C * Q * μ)
    (hβ : |β| ≤ K * μ) (hg : |g| ≤ L * μ) (he : |e| ≤ E * μ) :
    |R₁ + a * Dv + b * Dg + e + β * g| ≤
      (R + E + K + 2 * C ^ 2) * μ + 2 * C ^ 2 * Q * μ * B := by
  have hsmall : L * μ ^ 2 ≤ μ := by nlinarith [mul_le_mul_of_nonneg_right hLμ hμ]
  have hprod (k d : ℝ) (hk : |k| ≤ C * (B + L * μ / Q)) (hd : |d| ≤ C * Q * μ) :
      |k * d| ≤ C ^ 2 * μ + C ^ 2 * Q * μ * B := by
    rw [abs_mul]
    calc
      _ ≤ (C * (B + L * μ / Q)) * (C * Q * μ) :=
        mul_le_mul hk hd (abs_nonneg _) (by positivity)
      _ = C ^ 2 * (L * μ ^ 2) + C ^ 2 * Q * μ * B := by field_simp; ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hsmall (sq_nonneg _)) le_rfl
  have hdiag : |β * g| ≤ K * μ := by
    rw [abs_mul]
    exact (mul_le_mul hβ hg (abs_nonneg _) (by positivity)).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hLμ (mul_nonneg hK hμ))
  calc
    _ ≤ |R₁ + a * Dv + b * Dg + e| + |β * g| := abs_add_le _ _
    _ ≤ (|R₁ + a * Dv + b * Dg| + |e|) + |β * g| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (|R₁ + a * Dv| + |b * Dg|) + |e| + |β * g| :=
      add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _ ≤ |R₁| + |a * Dv| + |b * Dg| + |e| + |β * g| :=
      add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl
    _ ≤ R * μ + (C ^ 2 * μ + C ^ 2 * Q * μ * B) +
        (C ^ 2 * μ + C ^ 2 * Q * μ * B) + E * μ + K * μ :=
      add_le_add (add_le_add (add_le_add (add_le_add hR₁ (hprod a Dv ha hDv)) (hprod b Dg hb hDg)) he) hdiag
    _ = _ := by ring

/-- Integrate the two differentiated characteristic rows on the same
unoriented time interval, even when their paths differ. The resulting
columns have a `μ` entrance bound and a signed integral of the actual
phase-mean rate budget. -/
theorem abs_reducedSpatialCharacteristic_columns_le
    (z : Bool → ℝ → ReducedComponent → ℝ)
    (v g dv dg R β' : Bool → ℝ → ℝ)
    (B : ℝ → ℝ) {μ Q C₀ C₁ C₂ K T t : ℝ}
    (hμ : 0 ≤ μ) (_hQ : 0 ≤ Q) (h₁ : 0 ≤ C₁) (hK : 0 ≤ K) (ht : |t| ≤ T)
    (hB : IntervalIntegrable B volume 0 t)
    (hzEnd : z false t = z true t) (hvEnd : v false t = v true t) (hgEnd : g false t = g true t)
    (hgap : (1 / 2 : ℝ) ≤ reducedLongitudinalGradientCoeff (z true t))
    (hcoeff : |reducedLongitudinalEigenvalue true (z true t) - reducedLongitudinalVelocityCoeff (z true t)| ≤ K)
    (hb : ∀ σ s, s ∈ uIcc 0 t → 0 ≤ reducedLongitudinalGradientCoeff (z σ s))
    (hβ : ∀ σ s, s ∈ uIcc 0 t → HasDerivWithinAt (fun τ =>
      reducedLongitudinalEigenvalue σ (z σ τ) - reducedLongitudinalVelocityCoeff (z σ τ))
      (β' σ s) (uIcc 0 t) s)
    (hv : ∀ σ s, s ∈ uIcc 0 t →
      HasDerivWithinAt (v σ) ((reducedLongitudinalVelocityCoeff (z σ s) -
        reducedLongitudinalEigenvalue σ (z σ s)) * dv σ s +
        reducedLongitudinalGradientCoeff (z σ s) * dg σ s + R σ s) (uIcc 0 t) s)
    (hg : ∀ σ s, s ∈ uIcc 0 t → HasDerivWithinAt (g σ)
      (dv σ s - reducedLongitudinalEigenvalue σ (z σ s) * dg σ s) (uIcc 0 t) s)
    (hSrc : ∀ σ, IntervalIntegrable (fun s => R σ s + β' σ s * g σ s) volume 0 t)
    (hbound : ∀ σ s, s ∈ uIcc 0 t →
      |R σ s + β' σ s * g σ s| ≤ C₁ * μ + C₂ * Q * μ * B s)
    (hEntry : ∀ σ, |reducedLongitudinalRow σ (z σ 0) (v σ 0) (g σ 0)| ≤ C₀ * μ) :
    let D := (C₀ + C₁ * T) * μ + C₂ * Q * μ * ∫ s in Ι 0 t, B s
    |v true t| ≤ (1 + 2 * K) * D ∧ |g true t| ≤ 2 * D := by
  intro D
  let A s := C₁ * μ + C₂ * Q * μ * B s
  have hA : IntervalIntegrable A volume 0 t := intervalIntegrable_const.add (hB.const_mul _)
  have hInt : (∫ s in Ι 0 t, A s) ≤ C₁ * T * μ + C₂ * Q * μ * ∫ s in Ι 0 t, B s := by
    have hh := intervalIntegrable_iff.mp hB
    have hc : IntervalIntegrable (fun _ : ℝ => C₁ * μ) volume 0 t := intervalIntegrable_const
    change (∫ s in Ι 0 t, C₁ * μ + C₂ * Q * μ * B s) ≤ _
    rw [integral_add (intervalIntegrable_iff.mp hc) (hh.const_mul _),
      integral_const_mul, setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_uIoc,
      sub_zero, ENNReal.toReal_ofReal (abs_nonneg t)]
    exact add_le_add (by
      calc
        _ = (C₁ * μ) * |t| := by ring
        _ ≤ (C₁ * μ) * T := mul_le_mul_of_nonneg_left ht (mul_nonneg h₁ hμ)
        _ = _ := by ring) (by rw [integral_const_mul])
  have hRow (σ : Bool) : |reducedLongitudinalRow σ (z σ t) (v σ t) (g σ t)| ≤ D := by
    refine (abs_reducedLongitudinalRow_along_le σ (z σ) (v σ) (g σ)
      (dv σ) (dg σ) (R σ) (β' σ) A t (hb σ) (hβ σ) (hv σ) (hg σ) (hSrc σ) hA (hbound σ)).trans ?_
    exact (add_le_add (hEntry σ) hInt).trans_eq (by dsimp [D]; ring)
  apply abs_reducedLongitudinal_columns_le _ _ _ D K hgap hK hcoeff
  intro σ
  cases σ
  · simpa only [hzEnd,hvEnd,hgEnd] using hRow false
  · exact hRow true

end QG.Scalar.Geometry.AuxiliaryPrice
