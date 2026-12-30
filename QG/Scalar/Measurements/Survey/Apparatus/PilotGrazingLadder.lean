import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingCompression
import QG.Scalar.BlackHoles.Records.Memory.Algebra

/-! The occupation cutoff bounds the exact two-quadrature operator without
a factor depending on the number of modes or occupation columns. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory.NativePilotAdmission

open QG.ScalarModel hiding raise
open QG.Recognition QG.Witness QG.Canonical QG.Canonical.PilotSettings
open QG.Scalar.Records (ket_inner pairWith_adjoint swapLegs)
open private occupationTotal raise lower raise_total lower_total referenceSplit referenceHilbert
  referenceInsert cutoffRemoveAll cutoffRemoveAll_norm_sq cutoffRemoveAll_adjoint_slot
  cutoffCreate cutoffCreate_apply cutoffCreate_adjoint_apply
  from QG.Scalar.BlackHoles.Records.OpticalTransport.CappedOccupationLift
open private upward downward ladder_eq from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingCompression

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]

private def quadratureCoefficient (u : ι → Bool → ℝ) (i : ι) : ℂ :=
  (u i false : ℂ) * ((Real.sqrt 2)⁻¹ : ℝ) + (u i true : ℂ) * (Complex.I / Real.sqrt 2)

/-- The exact coefficient vector of the positive-frequency quadrature. -/
def grazingQuadratureVector (u : ι → Bool → ℝ) : (Register ι).E :=
  ∑ i, quadratureCoefficient u i • ket i

private theorem grazingQuadratureVector_inner (u : ι → Bool → ℝ) (i : ι) :
    ⟪ket i, grazingQuadratureVector u⟫_ℂ = quadratureCoefficient u i := by
  rw [grazingQuadratureVector, inner_sum]
  simp_rw [inner_smul_right]
  rw [Finset.sum_eq_single i]
  · rw [ket_inner i i, ite_eq_left rfl, mul_one]
  · intro j _ hj
    rw [ket_inner i j, ite_eq_right (Ne.symm hj), mul_zero]
  · exact fun h => (h (Finset.mem_univ i)).elim

/-- The complex quadrature coefficient norm is the Euclidean norm of
the real position and momentum coefficients divided by √2. -/
theorem grazingQuadratureVector_norm_sq (u : ι → Bool → ℝ) :
    ‖grazingQuadratureVector u‖ ^ 2 = (∑ i, ((u i false) ^ 2 + (u i true) ^ 2)) / 2 := by
  rw [← (EuclideanSpace.basisFun ι ℂ).sum_sq_norm_inner_right (grazingQuadratureVector u),
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  change ‖⟪ket i, grazingQuadratureVector u⟫_ℂ‖ ^ 2 = _
  rw [grazingQuadratureVector_inner]
  have hc : quadratureCoefficient u i =
      ((u i false : ℂ) + (u i true : ℂ) * Complex.I) / (Real.sqrt 2 : ℂ) := by
    unfold quadratureCoefficient
    rw [Complex.ofReal_inv]
    simp only [div_eq_mul_inv]
    ring
  rw [hc, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num), Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im, pow_two]

omit [Fintype ι] in
private theorem quadratureCoefficient_conj (u : ι → Bool → ℝ) (i : ι) :
    conj (quadratureCoefficient u i) =
      (u i false : ℂ) * ((Real.sqrt 2)⁻¹ : ℝ) - (u i true : ℂ) * (Complex.I / Real.sqrt 2) := by
  simp [quadratureCoefficient, Complex.conj_I, sub_eq_add_neg, neg_div, mul_neg]

private theorem grazingQuadratureVector_inner_left (u : ι → Bool → ℝ) (i : ι) :
    ⟪grazingQuadratureVector u, ket i⟫_ℂ = conj (quadratureCoefficient u i) := by
  rw [← inner_conj_symm, grazingQuadratureVector_inner]

private def quadratureInsert (u : ι → Bool → ℝ) : Between x.H (referenceHilbert x.H ι) :=
  pairWith (swapLegs (referenceSplit x.H ι)) (grazingQuadratureVector u)

private theorem quadratureInsert_apply (u : ι → Bool → ℝ) (v : x.H.E) :
    quadratureInsert (x := x) u v = ∑ i, quadratureCoefficient u i • referenceInsert i v := by
  let J := pairWith (referenceSplit x.H ι) v
  change J (∑ i, quadratureCoefficient u i • ket i) = _
  rw [map_sum]
  simp only [map_smul]
  rfl

private theorem quadratureInsert_adjoint (u : ι → Bool → ℝ) (i : ι) (v : x.H.E) :
    (quadratureInsert (x := x) u).adjoint (referenceInsert i v) =
      conj (quadratureCoefficient u i) • v := by
  unfold quadratureInsert referenceInsert
  change (pairWith (swapLegs (referenceSplit x.H ι)) (grazingQuadratureVector u)).adjoint
      ((swapLegs (referenceSplit x.H ι)).pair v (ket i)) = _
  rw [pairWith_adjoint, grazingQuadratureVector_inner_left]

private theorem quadratureInsert_norm (u : ι → Bool → ℝ) :
    ‖quadratureInsert (x := x) u‖ ≤ ‖grazingQuadratureVector u‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  change ‖(swapLegs (referenceSplit x.H ι)).pair v (grazingQuadratureVector u)‖ ≤ _
  rw [pairNorm, mul_comm]

private def quadratureLower (T : OscFrame w ι) (cap : ℕ) (u : ι → Bool → ℝ) : Op x.H :=
  (quadratureInsert u).adjoint.comp (cutoffRemoveAll T.toColumns cap)

private theorem quadratureLower_apply (T : OscFrame w ι) (cap : ℕ) (u : ι → Bool → ℝ)
    (n : ι → ℕ) (v : T.rem.E) :
    quadratureLower T cap u (T.V n v) =
      if occupationTotal n ≤ cap then ∑ i, downward u n i • T.V (lower n i) v else 0 := by
  unfold quadratureLower cutoffRemoveAll
  simp only [ContinuousLinearMap.comp_apply, sum_apply, map_sum, quadratureInsert_adjoint,
    cutoffCreate_adjoint_apply]
  by_cases hn : occupationTotal n ≤ cap
  · simp only [hn, ite_eq_left, smul_smul, downward, quadratureCoefficient_conj]
  · simp [hn]

private theorem quadratureLower_adjoint_apply (T : OscFrame w ι) (cap : ℕ) (u : ι → Bool → ℝ)
    (n : ι → ℕ) (v : T.rem.E) :
    (quadratureLower T cap u).adjoint (T.V n v) =
      if occupationTotal n < cap then ∑ i, upward u n i • T.V (raise n i) v else 0 := by
  simp only [quadratureLower, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_apply, quadratureInsert_apply,
    map_sum, map_smul, cutoffRemoveAll_adjoint_slot, cutoffCreate_apply]
  by_cases hn : occupationTotal n < cap
  · simp only [hn, ite_eq_left, smul_smul, upward, quadratureCoefficient]
  · simp [hn]

private theorem quadratureLower_norm (T : OscFrame w ι) (cap : ℕ) (u : ι → Bool → ℝ) :
    ‖quadratureLower T cap u‖ ≤ ‖grazingQuadratureVector u‖ * Real.sqrt cap := by
  have hRow : ‖cutoffRemoveAll T.toColumns cap‖ ≤ Real.sqrt cap := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (Nat.cast_nonneg cap)]
    exact cutoffRemoveAll_norm_sq T.toColumns cap
  unfold quadratureLower
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact mul_le_mul (quadratureInsert_norm u) hRow (norm_nonneg _) (norm_nonneg _)

private theorem grazingCompression_eq_quadrature (T : OscFrame w ι) (cut : Op x.H) (cap : ℝ)
    (hcap : 0 ≤ cap) (hcut : ∀ n z, cut (T.V n z) =
      if (∑ i, (n i : ℝ)) ≤ cap then T.V n z else 0) (u : ι → Bool → ℝ) :
    grazingCompression T cut cap u =
      quadratureLower T ⌊cap⌋₊ u + (quadratureLower T ⌊cap⌋₊ u).adjoint := by
  symm
  apply grazingCompression_eq T cut _ _ u
  intro n v
  rw [add_apply, quadratureLower_apply, quadratureLower_adjoint_apply, ladder_eq, map_sum]
  have hOcc (m : ι → ℕ) : occupationTotal m ≤ ⌊cap⌋₊ ↔ (∑ i, (m i : ℝ)) ≤ cap := by
    rw [Nat.le_floor_iff hcap]
    simp only [occupationTotal, Nat.cast_sum]
  have hUp (i : ι) : cut (T.V (raise n i) v) =
      if occupationTotal n < ⌊cap⌋₊ then T.V (raise n i) v else 0 := by
    have he : (∑ j, ((raise n i) j : ℝ)) ≤ cap ↔ occupationTotal n < ⌊cap⌋₊ := by
      rw [← hOcc, raise_total]
      rfl
    rw [hcut]
    by_cases h : occupationTotal n < ⌊cap⌋₊
    · rw [ite_eq_left h, ite_eq_left (he.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (he.mp h'))]
  by_cases hn : occupationTotal n ≤ ⌊cap⌋₊
  · have hDown (i : ι) : downward u n i • cut (T.V (lower n i) v) =
        downward u n i • T.V (lower n i) v := by
      by_cases hi : 0 < n i
      · have hLower : occupationTotal (lower n i) ≤ ⌊cap⌋₊ := by
          have h := lower_total n i hi
          omega
        rw [hcut, ite_eq_left ((hOcc _).mp hLower)]
      · simp [downward, Nat.eq_zero_of_not_pos hi]
    rw [ite_eq_left hn, ite_eq_left ((hOcc n).mp hn)]
    simp only [map_add, map_smul, hUp, hDown]
    by_cases h : occupationTotal n < ⌊cap⌋₊
    · simp only [h, ite_eq_left, Finset.sum_add_distrib, add_comm]
    · simp [h]
  · have hn' : ¬ (∑ i, (n i : ℝ)) ≤ cap := fun h => hn ((hOcc n).mpr h)
    simp only [ite_eq_right hn, ite_eq_right hn', ite_eq_right (fun h => hn (Nat.le_of_lt h)), add_zero]

/-- The two quadratures are a lowering row plus its Hilbert adjoint on the
same literal occupation cut. Their norm uses the cap and the Euclidean
coefficient norm, with no factor from the number of retained columns. -/
theorem grazingCompression_sharp_norm (T : OscFrame w ι) (cut : Op x.H) (cap : ℝ)
    (hcap : 0 ≤ cap) (hcut : ∀ n z, cut (T.V n z) =
      if (∑ i, (n i : ℝ)) ≤ cap then T.V n z else 0) (u : ι → Bool → ℝ) :
    ‖grazingCompression T cut cap u‖ ≤ 2 * ‖grazingQuadratureVector u‖ * Real.sqrt cap := by
  rw [grazingCompression_eq_quadrature T cut cap hcap hcut u]
  refine (norm_add_le _ _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map, ← two_mul]
  have h := (quadratureLower_norm T ⌊cap⌋₊ u).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le hcap)) (norm_nonneg _))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- The exact cut quadrature is self-adjoint. -/
theorem grazingCompression_selfAdjoint (T : OscFrame w ι) (cut : Op x.H) (cap : ℝ)
    (hcap : 0 ≤ cap) (hcut : ∀ n z, cut (T.V n z) =
      if (∑ i, (n i : ℝ)) ≤ cap then T.V n z else 0) (u : ι → Bool → ℝ) :
    IsSelfAdjoint (grazingCompression T cut cap u) := by
  rw [grazingCompression_eq_quadrature T cut cap hcap hcut u,
    ContinuousLinearMap.isSelfAdjoint_iff', map_add, ContinuousLinearMap.adjoint_adjoint, add_comm]

end QG.Scalar.Laboratory.NativePilotAdmission
