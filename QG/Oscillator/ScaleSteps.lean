import QG.Oscillator.Flights
import QG.Oscillator.EntryBounds
import QG.Spectral.PowerComparison

noncomputable section

namespace QG.Oscillator

open ScalarModel Spectral Recognition

variable {H : Hilbert} {n w : ℕ} {p C L R a c : ℝ}

/-- Two power comparisons transfer preservation of the energy graph to the weight graph. -/
theorem shifted_flight_graph_bound (A D : Spectrum H) (κ : ℝ)
    (_hp : 0 ≤ p) (hC : 0 ≤ C) (_hL : 0 ≤ L)
    (hAD : PowerEstimate A D p p C) (hDA : PowerEstimate D A p p L)
    (ζ : {z : ℂ // 0 ≤ z.re}) {x y : H.E} (hxy : Graph (D.power p) x y) :
    D.graphBound p (flight (addSpectrum A (-κ)) ζ x) (C * L * ‖y‖) := by
  let f : ℝ → ℂ := fun e => Complex.exp (-ζ.val * (max 0 e : ℝ))
  let q : ℝ → ℝ := fun e => e + -κ
  have hq : Measurable q := measurable_id.add measurable_const
  have hnorm (e : ℝ) : ‖f e‖ ≤ 1 := by
    dsimp only [f]
    rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.neg_re]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ζ.property) (le_max_left _ _)
  have hf : IsBoundedBorel f := ⟨by dsimp [f]; fun_prop, 1, hnorm⟩
  have hcomp : IsBoundedBorel (f ∘ q) := ⟨hf.1.comp hq, 1, fun e => hnorm (q e)⟩
  have hflight : flight (addSpectrum A (-κ)) ζ = A.bounded (f ∘ q) :=
    marginalBounded A hq hf
  obtain ⟨z, hz, hzy⟩ := hDA x y hxy
  have hpres : Graph (A.power p) (flight (addSpectrum A (-κ)) ζ x)
      (flight (addSpectrum A (-κ)) ζ z) := by
    rw [hflight]
    exact boundedPreserves (powerMeas p) hcomp hz
  obtain ⟨u, hu, hub⟩ := hAD _ _ hpres
  refine ⟨u, hu, hub.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((flight_norm_le (addSpectrum A (-κ)) ζ z).trans hzy) hC

/-- A fixed-width matrix of order one loses one power of a weight with bounded log steps. -/
theorem log_steps_operator_bound (b : HilbertBasis (Occupation n) ℂ H.E)
    (hp : 0 ≤ p) (hR : 0 ≤ R) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ (d : Occupation n → ℝ), (∀ j, 1 ≤ d j) → LogSteps d R →
      ∀ (A : Spectrum H) (T : Entries n), MatrixColumns A.operator b T →
        (∀ i j, T i j ≠ 0 → Shift w i j) → (∀ i j, ‖T i j‖ ≤ C * d j) →
        ∀ x y : H.E, Graph ((weightSpectrum b d).power (p + 1)) x y →
          ∃ u, Graph A.operator x u ∧ (weightSpectrum b d).graphBound p u (B * ‖y‖) := by
  let N : ℕ := (2 * w + 1) ^ n
  let K : ℝ := Real.exp (2 * w * R)
  let M : ℝ := (N : ℝ) * (C * K ^ p)
  have hK : 0 ≤ K := (Real.exp_pos _).le
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨M + 1, by positivity, ?_⟩
  intro d hd hlog A T hT hs he x y hy
  have hentry (i j : Occupation n) : ‖T i j‖ ≤ C * d j ^ (1 : ℝ) := by
    simpa only [Real.rpow_one] using he i j
  obtain ⟨u, hu, z, hz, hb⟩ := (sparse_of_shift hs).step (multClosed A freqMeas) hT hd
    hC hK hentry (fun i j hij => (hs i j hij).ratio hd hlog hR) hp hy
  exact ⟨u, hu, z, hz, hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (norm_nonneg _))⟩

/-- Increasing the exponent absorbs the order-one loss in the occupation level. -/
theorem growth_operator_bound (b : HilbertBasis (Occupation n) ℂ H.E)
    (ha : 0 ≤ a) (hac : a < c) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ (A : Spectrum H) (T : Entries n), MatrixColumns A.operator b T →
      (∀ i j, T i j ≠ 0 → Shift w i j) → (∀ i j, ‖T i j‖ ≤ C * shiftLevel j) →
      ∀ x y : H.E, Graph ((weightSpectrum b (growth c)).power 1) x y →
        ∃ u, Graph A.operator x u ∧ (weightSpectrum b (growth a)).graphBound 1 u (B * ‖y‖) := by
  obtain ⟨D, hD, hD'⟩ := growth_absorb (n := n) hac 1
  let N : ℕ := (2 * w + 1) ^ n
  let K : ℝ := Real.exp (a * Real.sqrt w)
  let M : ℝ := C * K * D
  have hK : 0 ≤ K := (Real.exp_pos _).le
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨(N : ℝ) * M + 1, by positivity, ?_⟩
  intro A T hT hs he x y hy
  have hentry (i j : Occupation n) (hij : T i j ≠ 0) :
      growth a i ^ (1 : ℝ) * ‖T i j‖ ≤ M * |growth c j ^ (1 : ℝ)| := by
    rw [Real.rpow_one, Real.rpow_one, abs_of_pos (growth_pos _ _)]
    have hgj := (growth_pos a j).le
    have hi := (hs i j hij).growth_le ha
    have hj : shiftLevel j * growth a j ≤ D * growth c j := by
      simpa only [pow_one] using hD' j
    calc
      _ ≤ (K * growth a j) * (C * shiftLevel j) :=
        mul_le_mul hi (he i j) (norm_nonneg _) (mul_nonneg hK hgj)
      _ = (C * K) * (shiftLevel j * growth a j) := by ring
      _ ≤ (C * K) * (D * growth c j) := mul_le_mul_of_nonneg_left hj (mul_nonneg hC hK)
      _ = _ := by rw [← mul_assoc]
  obtain ⟨u, hu, z, hz, hb⟩ := (sparse_of_shift hs).graph (multClosed A freqMeas) hT
    (growth_one ha) zero_le_one hM hentry hy
  exact ⟨u, hu, z, hz, hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (norm_nonneg _))⟩

end QG.Oscillator
