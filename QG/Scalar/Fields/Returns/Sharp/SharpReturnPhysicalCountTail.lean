import QG.Scalar.Fields.Returns.Sharp.SharpReturnBandCount
import QG.Spectral.Powers

/-! A bound on the local number form gives a uniform tail for the actual
bounded-annular-count test. The incident total number is unrestricted. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert}

private theorem sharpBandWave_sub (S : Sectors H) (n : ℕ) (u v : H.E) :
    S.wave n (u-v) =ᵐ[volume] S.wave n u-S.wave n v := by
  have hneg : S.wave n (-v) =ᵐ[volume] -S.wave n v := by simpa using S.wave_smul n (-1 : ℂ) v
  simpa only [sub_eq_add_neg] using (S.wave_add n u (-v)).trans (EventuallyEq.rfl.add hneg)

theorem sharpBandCount_nonvacuum_split (S : Sectors H) {V : Set Space3}
    (hV : MeasurableSet V) (M : ℕ) (u : H.E) :
    let A := (sharpBandCount V hV).spectral S
    u - (sharpOffBand S V).starProjection u = A.P (Ioc 0 (M:ℝ)) u + A.P (Ioi (M:ℝ)) u := by
  let A := (sharpBandCount V hV).spectral S
  change u - (sharpOffBand S V).starProjection u = _
  rw [← sharpBandCount_zero_projection S hV]
  apply S.ext
  intro n
  filter_upwards [(sharpBandCount V hV).spectral_event S {0} (measurableSet_singleton 0) n u,
    (sharpBandCount V hV).spectral_event S (Ioc 0 (M:ℝ)) measurableSet_Ioc n u,
    (sharpBandCount V hV).spectral_event S (Ioi (M:ℝ)) measurableSet_Ioi n u,
    sharpBandWave_sub S n u (A.P {0} u),
    S.wave_add n (A.P (Ioc 0 (M:ℝ)) u) (A.P (Ioi (M:ℝ)) u)] with k hzero hsmall hlarge hsub hadd
  dsimp only [A] at hsub hadd ⊢
  simp only [hsub,hadd,Pi.sub_apply,Pi.add_apply,hzero,hsmall,hlarge]
  have hk : 0 ≤ (sharpBandCount V hV).value n k := by
    rw [sharpBandCount_eq_sum]
    exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  rcases hk.eq_or_lt with h | h
  · simp [← h,show ¬ (M:ℝ) < 0 from not_lt.mpr (Nat.cast_nonneg _)]
  · by_cases hM : (sharpBandCount V hV).value n k ≤ M
    · simp [h.ne',h,hM,not_lt.mpr hM]
    · simp [h.ne',hM,lt_of_not_ge hM]

private theorem spectral_numberTail_of_halfPower (A : Spectrum H) {M : ℝ} (hM : 0 ≤ M)
    {u : H.E} {K : ℝ} (hgraph : A.graphBound (1/2) u K) :
    ‖A.P (Ioi M) u‖ ≤ (Real.sqrt (1+M))⁻¹ * K := by
  obtain ⟨w, hw, hwNorm⟩ := hgraph
  let s := Ioi M
  have hs : MeasurableSet s := measurableSet_Ioi
  have hconstant : 0 ≤ (Real.sqrt (1+M))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hdom : ∀ᵐ n ∂A.law u, ‖ind s n‖ ≤ (Real.sqrt (1+M))⁻¹ * ‖powerSymbol (1/2) n‖ := by
    apply ae_of_all
    intro n
    by_cases hn : n ∈ s
    · have hM' : 0 < 1+M := by positivity
      have hh : 1+M ≤ 1+n := add_le_add_right (show M < n from hn).le 1
      have hn' := hM'.le.trans hh
      rw [show ind s n = 1 by simp [ind,hn],norm_one,powerSymbol,Complex.norm_real,
        ← Real.sqrt_eq_rpow,Real.norm_of_nonneg (Real.sqrt_nonneg _),← div_eq_inv_mul,
        le_div_iff₀ (Real.sqrt_pos.mpr hM'),one_mul]
      exact Real.sqrt_le_sqrt hh
    · rw [show ind s n = 0 by simp [ind,hn],norm_zero]
      exact mul_nonneg hconstant (norm_nonneg _)
  obtain ⟨y, hy, hyNorm⟩ := graphOfDomination (indBB hs).1 (powerMeas (1/2)) hw hconstant hdom
  rw [A.agrees _ (indBB hs),everywhereGraph,boundedInd A hs] at hy
  exact (hy ▸ hyNorm).trans (mul_le_mul_of_nonneg_left hwNorm hconstant)

/-- A uniform half-power bound in the local count graph truncates the
physical second-kick test at one fixed finite count. -/
theorem sharpReturn_boundedBand_lower_of_halfPower
    (S : Sectors H) {V : Set Space3} (hV : MeasurableSet V)
    {ι : Type*} (u : ι → H.E) {μ K : ℝ} (hμ : 0 < μ)
    (hNonvacuum : ∀ i, μ ≤ ‖u i-(sharpOffBand S V).starProjection (u i)‖)
    (hNumber : ∀ i, Spectrum.graphBound ((sharpBandCount V hV).spectral S) (1/2) (u i) K) :
    ∃ M : ℕ, ∀ i, μ/2 ≤ ‖((sharpBandCount V hV).spectral S).P (Ioc 0 (M:ℝ)) (u i)‖ := by
  let A := (sharpBandCount V hV).spectral S
  obtain ⟨M, hM⟩ := exists_nat_gt ((2*K/μ)^2)
  have hM₀ : 0 ≤ (M:ℝ) := Nat.cast_nonneg _
  have hroot : 2*K/μ ≤ Real.sqrt (1+(M:ℝ)) := by
    exact Real.le_sqrt_of_sq_le (by linarith)
  have htail (i : ι) : ‖A.P (Ioi (M:ℝ)) (u i)‖ ≤ μ/2 := by
    apply (spectral_numberTail_of_halfPower A hM₀ (hNumber i)).trans
    rw [← div_eq_inv_mul,div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hμ).mp hroot) (by norm_num : 0 ≤ (1/2:ℝ))
    nlinarith only [h]
  refine ⟨M, fun i => ?_⟩
  have hi := hNonvacuum i
  rw [sharpBandCount_nonvacuum_split S hV M (u i)] at hi
  exact (show μ/2 ≤ ‖A.P (Ioc 0 (M:ℝ)) (u i)‖ by
    linarith only [hi,norm_add_le (A.P (Ioc 0 (M:ℝ)) (u i)) (A.P (Ioi (M:ℝ)) (u i)),htail i])

end QG.Scalar.Fields
