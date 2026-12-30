import QG.Scalar.Geometry.Normalization.PriorGaussianWickIncrement
import QG.Scalar.Geometry.Normalization.PriorGaussianWickAction
import QG.Boson.StoneProduct
import QG.Recognition.Preparation

/-! Normal-state Stone moments for the ordered product of the ordinary
Weyl line and its commuting Wick phase. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Geometry

open ScalarModel Boson Recognition

private theorem unitary_increment_summable {H : Hilbert} (ρ : State H) (U : Unitary H H) :
    Summable (fun j => ‖U (ρ.vec j) - ρ.vec j‖ ^ 2) := by
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (ρ.trace_one.summable.mul_left 4)
  intro j
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (U (ρ.vec j)) (ρ.vec j)) 2
  rw [U.norm_map] at h
  exact h.trans_eq (by ring)

/-- The diagonal reading of a unitary product has a crossed remainder
bounded by the sum of its two square-summed increments. -/
theorem unitary_product_read_error {H : Hilbert} (ρ : State H) (U V : Unitary H H) :
    ‖ρ.read (unitaryOp (V.trans U)) - ρ.read (unitaryOp U) - ρ.read (unitaryOp V) + 1‖ ≤
      ((∑' j, ‖U (ρ.vec j) - ρ.vec j‖ ^ 2) + (∑' j, ‖V (ρ.vec j) - ρ.vec j‖ ^ 2)) / 2 := by
  let u := fun j => ‖U (ρ.vec j) - ρ.vec j‖ ^ 2
  let v := fun j => ‖V (ρ.vec j) - ρ.vec j‖ ^ 2
  have hsum := ((readSum ρ (unitaryOp (V.trans U))).sub (readSum ρ (unitaryOp U))).sub
    (readSum ρ (unitaryOp V)) |>.add (readSum ρ 1)
  rw [readOne] at hsum
  have hdom := ((unitary_increment_summable ρ U).hasSum.add
    (unitary_increment_summable ρ V).hasSum).mul_right (2 : ℝ)⁻¹
  rw [← div_eq_mul_inv] at hdom
  refine hsum.norm_le_of_bounded hdom fun j => ?_
  let x := ρ.vec j
  change ‖⟪x,U (V x)⟫_ℂ - ⟪x,U x⟫_ℂ - ⟪x,V x⟫_ℂ + ⟪x,x⟫_ℂ‖ ≤ _
  have he : ⟪x,U (V x)⟫_ℂ - ⟪x,U x⟫_ℂ - ⟪x,V x⟫_ℂ + ⟪x,x⟫_ℂ =
      ⟪x - U x, U (V x - x)⟫_ℂ := by
    rw [inner_sub_left, U.inner_map_map, map_sub, inner_sub_right, inner_sub_right]
    ring
  rw [he]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [U.norm_map, norm_sub_rev x]
  change _ ≤ (‖U x - x‖ ^ 2 + ‖V x - x‖ ^ 2) * (2 : ℝ)⁻¹
  nlinarith [sq_nonneg (‖U x - x‖ - ‖V x - x‖)]

/-- The column increment of the product obeys the same quadratic order
as the two individual normal-state increments. -/
theorem unitary_product_increment {H : Hilbert} (ρ : State H) (U V : Unitary H H) :
    (∑' j, ‖U (V (ρ.vec j)) - ρ.vec j‖ ^ 2) ≤
      2 * ((∑' j, ‖U (ρ.vec j) - ρ.vec j‖ ^ 2) + (∑' j, ‖V (ρ.vec j) - ρ.vec j‖ ^ 2)) := by
  have hs := (unitary_increment_summable ρ (V.trans U)).hasSum
  have ht := ((unitary_increment_summable ρ U).hasSum.add
    (unitary_increment_summable ρ V).hasSum).mul_left 2
  rw [← ht.tsum_eq]
  refine Summable.tsum_le_tsum (fun j => ?_) hs.summable ht.summable
  let x := ρ.vec j
  change ‖U (V x) - x‖ ^ 2 ≤ 2 * (‖U x - x‖ ^ 2 + ‖V x - x‖ ^ 2)
  have he : U (V x) - x = U (V x - x) + (U x - x) := by rw [map_sub]; abel
  have hn : ‖U (V x) - x‖ ≤ ‖V x - x‖ + ‖U x - x‖ := by
    rw [he, ← U.norm_map (V x - x)]
    exact norm_add_le _ _
  have h := pow_le_pow_left₀ (norm_nonneg _) hn 2
  nlinarith [sq_nonneg (‖U x - x‖ - ‖V x - x‖)]

/-- A square-summed local Lipschitz bound on the actual Stone columns
puts the normal spectral law in the second-moment domain. -/
theorem state_stone_memLp {H : Hilbert} (B : Spectrum H) (ρ : State H)
    (U : ℝ → Unitary H H) (hU : Stone B U) {C : ℝ}
    (hC : ∀ᶠ t : ℝ in 𝓝 0, (∑' j, ‖U t (ρ.vec j) - ρ.vec j‖ ^ 2) ≤ C * t ^ 2) :
    MemLp freq 2 (QG.Witness.stateLaw ρ B) := by
  let μ := QG.Witness.stateLaw ρ B
  apply freqMem.mp
  apply sqFatou (fun t => bbLp μ (quotientBB t)) (freqMeas.const_smul Complex.I)
    (ae_of_all _ quotientLimit)
  apply Eventually.frequently
  filter_upwards [hC.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht₀
  have hq (j : ℕ) : ‖t⁻¹ • (U t (ρ.vec j) - ρ.vec j)‖ ^ 2 =
      ∫ x, ‖quotientWave t x‖ ^ 2 ∂B.law (ρ.vec j) := by
    let := B.finite (ρ.vec j)
    rw [quotientVector B hU.1, Represents.vec, LinearIsometry.norm_map]
    exact sqNorm (bbLp (B.law (ρ.vec j)) (quotientBB t))
  have hi := sqInt (bbLp μ (quotientBB t))
  have hμ : ‖sqRep μ (quotientWave t)‖ ^ 2 =
      (t ^ 2)⁻¹ * ∑' j, ‖U t (ρ.vec j) - ρ.vec j‖ ^ 2 := by
    rw [sqNorm (bbLp μ (quotientBB t))]
    unfold μ QG.Witness.stateLaw
    rw [integral_sum_measure hi]
    simp_rw [← hq, norm_smul, norm_inv, Real.norm_eq_abs, mul_pow, inv_pow, sq_abs, tsum_mul_left]
  rw [hμ]
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq
    (by rw [mul_left_comm, inv_mul_cancel₀ (pow_ne_zero 2 ht₀), mul_one])

/-- The first moment of a square-integrable Stone law is the derivative
of the normal Weyl characteristic with its fixed spectral sign. -/
theorem state_stone_readDerivative {H : Hilbert} (B : Spectrum H) (ρ : State H)
    (U : ℝ → Unitary H H) (hU : Stone B U)
    (h₂ : MemLp id 2 (QG.Witness.stateLaw ρ B)) :
    HasDerivAt (fun t => ρ.read (unitaryOp (U t)))
      (Complex.I * (∫ x, x ∂QG.Witness.stateLaw ρ B : ℝ)) 0 := by
  let μ := QG.Witness.stateLaw ρ B
  let m := ∫ x, x ∂μ
  have hscalar : HasDerivAt (fun t : ℝ => (1 : ℂ) + Complex.I * (m : ℂ) * (t : ℂ))
      (Complex.I * (m : ℂ)) 0 := by
    have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).ofReal_comp
    simpa only [mul_one] using (ht.const_mul (Complex.I * (m : ℂ))).const_add (1 : ℂ)
  apply weak_taylor (C := 2 * ∫ x, x ^ 2 ∂μ) hscalar
  filter_upwards with t
  have hOp : unitaryOp (U t) = B.bounded (wave t) := by
    ext v
    exact hU.1 t v
  rw [hOp, QG.Witness.readSpectral _ _ (waveBB t)]
  have he := PriorGaussian.phase_integral_error h₂ t
  change ‖(∫ x, wave t x ∂μ) - (1 + Complex.I * (m : ℂ) * (t : ℂ))‖ ≤ _
  rw [sub_add_eq_sub_sub, mul_right_comm Complex.I (m : ℂ)]
  simpa only [id_eq, mul_right_comm (2 : ℝ)] using he

theorem memLp_id_of_freq {μ : Measure ℝ} (h : MemLp freq 2 μ) : MemLp id 2 μ := by
  apply (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
  simpa only [freq, Complex.norm_real, Real.norm_eq_abs, sq_abs, id_eq] using sqInt h

end QG.Scalar.Geometry
