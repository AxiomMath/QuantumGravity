import QG.Scalar.Integration.Charts.ProperShiftEnd
import QG.Geometry.Constraints.Boundary

/-! A spatial flux criterion for finite conservation on the exhausting
balls in the canonical pairing. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Integration

open QG.ScalarModel QG.Geometry QG.Canonical.ProperChange

/-- The cutoff flux is bounded by the largest scaled current on the
transition annulus, uniformly over the cutoff radius. -/
theorem shiftEndCutoff_flux_bound :
    ∃ K ≥ (0 : ℝ), ∀ {V : Vector3}, (∀ i, ContDiff ℝ 1 (V i)) →
      ∀ {R : ℝ} (hR : 0 < R) {ε : ℝ}, 0 ≤ ε →
      (∀ r : Space3, R ≤ ‖r‖ → ‖r‖ ≤ 2*R → ∀ i, ‖V i r‖ ≤ ε/R^2) →
      ‖∫ r, shiftEndCutoff R hR r * divergence V r‖ ≤ K*ε := by
  obtain ⟨D, hD, hDer⟩ := shiftEndCutoff_partialD_bound
  let K := (Real.pi*4/3)*8*(3*D)
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro V hV R hR ε hε hEnd
  let χ := shiftEndCutoff R hR
  let f : Function3 := fun r => ∑ i, partialD χ i r * V i r
  obtain ⟨hf, hEq⟩ := divergence_ibp hV χ.contDiff χ.hasCompactSupport
  let B := closedBall (0 : Space3) (2*R)
  let g : Function3 := B.indicator fun _ => 3*D*ε/R^3
  have hg : Integrable g := (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const ((isCompact_closedBall _ _).measure_lt_top.ne))
  have hpt (r : Space3) : ‖f r‖ ≤ g r := by
    by_cases hOuter : ‖r‖ ≤ 2*R
    · rw [show g r = 3*D*ε/R^3 from indicator_of_mem (mem_closedBall_zero_iff.mpr hOuter) _]
      by_cases hInner : R ≤ ‖r‖
      · calc
          ‖f r‖ ≤ ∑ i : Axis, ‖partialD χ i r * V i r‖ := norm_sum_le _ _
          _ ≤ ∑ _i : Axis, (D/R)*(ε/R^2) := by
            apply Finset.sum_le_sum
            intro i _
            rw [norm_mul]
            exact mul_le_mul (hDer R hR i r) (hEnd r hInner hOuter i) (norm_nonneg _) (by positivity)
          _ = 3*D*ε/R^3 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_ofNat]
            field_simp
      · have h0 (i : Axis) : partialD χ i r = 0 :=
          shiftEndCutoff_partialD_zero hR i (Or.inl (lt_of_not_ge hInner))
        simp only [f, h0, zero_mul, Finset.sum_const_zero, norm_zero]
        positivity
    · rw [show g r = 0 from indicator_of_notMem (fun h => hOuter (mem_closedBall_zero_iff.mp h)) _]
      have h0 (i : Axis) : partialD χ i r = 0 :=
        shiftEndCutoff_partialD_zero hR i (Or.inr (lt_of_not_ge hOuter))
      simp only [f, h0, zero_mul, Finset.sum_const_zero, norm_zero, le_refl]
  have hg_mass : (∫ r, g r) = K*ε := by
    change (∫ r, B.indicator (fun _ => 3*D*ε/R^3) r) = _
    rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, measureReal_def,
      EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*R),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi*4/3)]
    dsimp [K]
    field_simp
    ring
  rw [hEq, norm_neg]
  exact (norm_integral_le_integral_norm f).trans
    ((integral_mono hf.norm hg hpt).trans_eq hg_mass)

/-- The exhausting spatial cutoffs converge in the integral of any
Lebesgue-integrable density. -/
theorem tendsto_shiftEndCutoff_integral {f : Function3} (hf : Integrable f) :
    Tendsto (fun n => ∫ r, shiftEndCutoff (shiftEndRadius n) (shiftEndRadius_pos n) r * f r)
      atTop (𝓝 (∫ r, f r)) := by
  let χ (n : ℕ) := shiftEndCutoff (shiftEndRadius n) (shiftEndRadius_pos n)
  apply tendsto_integral_of_dominated_convergence (fun r => ‖f r‖)
    (fun n => (χ n).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable) hf.norm
  · exact fun n => .of_forall fun r => by
      rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg ((χ n).nonneg)]
      exact (mul_le_mul_of_nonneg_right (χ n).le_one (norm_nonneg _)).trans_eq (one_mul _)
  · exact .of_forall fun r => tendsto_const_nhds.congr' ((shiftEndCutoff_eventually_one r).mono
      fun n hn => by change f r = χ n r * f r; rw [show χ n r = 1 from hn, one_mul])

/-- If the endpoint density difference is the negative divergence of an
integrated current, a signed vanishing cutoff flux forces equal volume
integrals for the two endpoints. -/
theorem integral_endpoints_eq_of_divergence {f₀ f₁ : Function3} {V : Vector3}
    (h₀ : Integrable f₀) (h₁ : Integrable f₁)
    (hEq : ∀ r, f₁ r - f₀ r = -divergence V r)
    (hFlux : Tendsto (fun n => ∫ r, shiftEndCutoff (shiftEndRadius n)
      (shiftEndRadius_pos n) r * divergence V r) atTop (𝓝 0)) :
    (∫ r, f₁ r) = ∫ r, f₀ r := by
  let χ (n : ℕ) := shiftEndCutoff (shiftEndRadius n) (shiftEndRadius_pos n)
  let d : Function3 := f₁ - f₀
  have hd : Integrable d := h₁.sub h₀
  have hD := tendsto_shiftEndCutoff_integral hd
  have hZero : Tendsto (fun n => ∫ r, χ n r * d r) atTop (𝓝 0) := by
    apply (by simpa only [neg_zero] using hFlux.neg :
      Tendsto (fun n => -(∫ r, χ n r * divergence V r)) atTop (𝓝 0)).congr
    intro n
    rw [← integral_neg]
    apply integral_congr_ae
    exact .of_forall fun r => by
      change -(χ n r * divergence V r) = χ n r * d r
      rw [show d r = -divergence V r from hEq r, mul_neg]
  have hLim := tendsto_nhds_unique hD hZero
  change (∫ r, f₁ r - f₀ r) = 0 at hLim
  rw [integral_sub h₁ h₀] at hLim
  exact sub_eq_zero.mp hLim

/-- Annular current decay of order little-o of inverse radius squared
suffices for equality at the two integrable endpoints. -/
theorem integral_endpoints_eq_of_small_flux {f₀ f₁ : Function3} {V : Vector3}
    (h₀ : Integrable f₀) (h₁ : Integrable f₁)
    (hEq : ∀ r, f₁ r - f₀ r = -divergence V r) (hV : ∀ i, ContDiff ℝ 1 (V i))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (hε₀ : ∀ n, 0 ≤ ε n)
    (hEnd : ∀ n r, shiftEndRadius n ≤ ‖r‖ → ‖r‖ ≤ 2*shiftEndRadius n →
      ∀ i, ‖V i r‖ ≤ ε n/(shiftEndRadius n)^2) : (∫ r, f₁ r) = ∫ r, f₀ r := by
  obtain ⟨K, _, hK⟩ := shiftEndCutoff_flux_bound
  apply integral_endpoints_eq_of_divergence h₀ h₁ hEq
  refine squeeze_zero_norm (fun n => hK hV (shiftEndRadius_pos n) (hε₀ n) (hEnd n)) ?_
  simpa only [mul_zero] using hε.const_mul K

/-- An integrated current comparing the actual transverse endpoint
pairings gives finite descent on the canonical volume domain. -/
theorem finiteDescent_of_spatial_current {c : Constants} {Z : Development}
    {u : OpenPartialHomeomorph ScalarModel.Four ScalarModel.Four} {p : ScalarModel.Four} {M : Motion Z u p}
    {a b : ℝ} {V : Vector3} {ε : ℕ → ℝ}
    (ha : CanonicalPairing .integrable (M.tangent c (0,0,0) 1) (M.tangent c (0,0,0) 2) a)
    (hb : CanonicalPairing .integrable (M.tangent c (1,0,0) 1) (M.tangent c (1,0,0) 2) b)
    (hEq : ∀ r, pairingDensity (M.tangent c (1,0,0) 1) (M.tangent c (1,0,0) 2) r -
      pairingDensity (M.tangent c (0,0,0) 1) (M.tangent c (0,0,0) 2) r = -divergence V r)
    (hV : ∀ i, ContDiff ℝ 1 (V i)) (hε : Tendsto ε atTop (𝓝 0)) (hε₀ : ∀ n, 0 ≤ ε n)
    (hEnd : ∀ n r, shiftEndRadius n ≤ ‖r‖ → ‖r‖ ≤ 2*shiftEndRadius n →
      ∀ i, ‖V i r‖ ≤ ε n/(shiftEndRadius n)^2) : b = a :=
  hb.2.symm.trans ((integral_endpoints_eq_of_small_flux ha.1 hb.1 hEq hV hε hε₀ hEnd).trans ha.2)

end QG.Scalar.Integration
