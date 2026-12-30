import QG.Scalar.BlackHoles.Barriers.RadialWaves.Harmonics

/-! Homogeneous Fischer splitting in three dimensions. -/

noncomputable section

open MvPolynomial QG.ScalarModel
open scoped BigOperators

namespace QG.Scalar.Laboratory

open QG.Scalar.Barriers

/-- Squared Cartesian radius as a real polynomial. -/
def radiusSquared : CartesianPolynomial := ∑ i : Axis, MvPolynomial.X i ^ 2

theorem radiusSquared_homogeneous : radiusSquared.IsHomogeneous 2 := by
  apply IsHomogeneous.sum
  intro i _
  simpa using (isHomogeneous_X (R := ℝ) i).pow 2

private theorem pderiv_radiusSquared (i : Axis) :
    pderiv i radiusSquared = C 2 * MvPolynomial.X i := by
  unfold radiusSquared
  rw [map_sum, Finset.sum_eq_single i]
  · norm_num [pderiv_pow, pderiv_X_self, nsmul_eq_mul, mul_comm, map_ofNat]
  · intro j _ hj
    simp [pderiv_X_of_ne hj]
  · exact fun h => (h (Finset.mem_univ i)).elim

private theorem radius_Laplacian_mul {P : CartesianPolynomial} {l : ℕ}
    (hP : P.IsHomogeneous l) :
    polynomialLaplacian (radiusSquared * P) =
      radiusSquared * polynomialLaplacian P + C (4*(l:ℝ)+6) * P := by
  rw [polynomialLaplacian_apply, polynomialLaplacian_apply, Finset.mul_sum]
  have hterm (i : Axis) :
      pderiv i (pderiv i (radiusSquared * P)) =
        radiusSquared * pderiv i (pderiv i P) +
        C 4 * (MvPolynomial.X i * pderiv i P) + C 2 * P := by
    have htwo : pderiv i (2 : CartesianPolynomial) = 0 := by
      rw [← map_ofNat C 2, pderiv_C]
    simp only [pderiv_mul, pderiv_radiusSquared, map_add, pderiv_X_self,
      mul_one, map_ofNat, htwo, zero_mul, zero_add]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hP.sum_X_mul_pderiv]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [map_add, add_mul, add_assoc]
  congr 1
  simp only [map_mul, map_ofNat, map_natCast]
  ring

private def radialCoefficient (l : ℕ) : ℕ → ℝ
  | 0 => 4*(l:ℝ)+6
  | k+1 => radialCoefficient l k + (4*((2*(k+1)+l : ℕ):ℝ)+6)

private theorem radialCoefficient_pos (l k : ℕ) : 0 < radialCoefficient l k := by
  induction k with
  | zero => unfold radialCoefficient; positivity
  | succ k ih =>
      rw [radialCoefficient]
      positivity

private theorem radius_pow_mul_homogeneous {P : CartesianPolynomial} {l : ℕ}
    (hP : P.IsHomogeneous l) (k : ℕ) :
    (radiusSquared^k * P).IsHomogeneous (2*k+l) :=
  (radiusSquared_homogeneous.pow k).mul hP

private theorem laplacian_radius_pow_mul {P : CartesianPolynomial} {l : ℕ}
    (hP : P.IsHomogeneous l) (k : ℕ) :
    polynomialLaplacian (radiusSquared^(k+1) * P) =
      radiusSquared^(k+1) * polynomialLaplacian P +
        C (radialCoefficient l k) * (radiusSquared^k * P) := by
  induction k with
  | zero => simpa [radialCoefficient] using radius_Laplacian_mul hP
  | succ k ih =>
      rw [show radiusSquared^(k+1+1) * P =
        radiusSquared * (radiusSquared^(k+1) * P) by rw [pow_succ', mul_assoc]]
      rw [radius_Laplacian_mul (radius_pow_mul_homogeneous hP (k+1)), ih, mul_add,
        pow_succ' radiusSquared (k+1), radialCoefficient]
      simp only [map_add, add_mul, map_ofNat]
      ring

private theorem polynomialLaplacian_homogeneous {P : CartesianPolynomial} {l : ℕ}
    (hP : P.IsHomogeneous l) : (polynomialLaplacian P).IsHomogeneous (l-2) :=
  (homogeneousLaplacian l ⟨P,hP⟩).property

private theorem pderiv_degree_zero {P : CartesianPolynomial} (h : P.IsHomogeneous 0)
    (i : Axis) : pderiv i P = 0 := by
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
  rw [h, pderiv_C]

private theorem laplacian_eq_zero_of_degree_lt_two {P : CartesianPolynomial} {l : ℕ}
    (hP : P.IsHomogeneous l) (hl : l < 2) : polynomialLaplacian P = 0 := by
  rw [polynomialLaplacian_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply pderiv_degree_zero
  have hz : l - 1 = 0 := by omega
  simpa only [hz] using hP.pderiv (i := i)

private theorem hom_C_mul {P : CartesianPolynomial} {l : ℕ} (hP : P.IsHomogeneous l)
    (a : ℝ) : (C a * P).IsHomogeneous l := by
  simpa only [zero_add] using (isHomogeneous_C (σ := Axis) a).mul hP

private theorem laplacian_C_mul (a : ℝ) (P : CartesianPolynomial) :
    polynomialLaplacian (C a * P) = C a * polynomialLaplacian P := by
  simp only [polynomialLaplacian_apply, pderiv_C_mul, Finset.mul_sum]

/-- The Laplacian maps radius-power multiples of homogeneous polynomials
onto the corresponding radius-power multiples one rung below. -/
private theorem exists_radius_laplacian_lift (l : ℕ) :
    ∀ (P : CartesianPolynomial), P.IsHomogeneous l → ∀ k : ℕ,
      ∃ Q : CartesianPolynomial, Q.IsHomogeneous l ∧
        polynomialLaplacian (radiusSquared^(k+1) * Q) = radiusSquared^k * P := by
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro P hP k
    let a := (radialCoefficient l k)⁻¹
    have ha : C (radialCoefficient l k) * C a = (1 : CartesianPolynomial) := by
      rw [← map_mul, mul_inv_cancel₀ (radialCoefficient_pos l k).ne', map_one]
    by_cases hl : l < 2
    · refine ⟨C a * P, hom_C_mul hP a, ?_⟩
      have hzero := laplacian_eq_zero_of_degree_lt_two hP hl
      rw [← mul_left_comm (C a), laplacian_C_mul, laplacian_radius_pow_mul hP k, hzero,
        mul_zero, zero_add, ← mul_assoc, mul_comm (C a), ha, one_mul]
    · have hdeg : l-2 < l := by omega
      obtain ⟨U, hU, hUL⟩ := ih (l-2) hdeg _ (polynomialLaplacian_homogeneous hP) (k+1)
      have hRU : (radiusSquared * U).IsHomogeneous l := by
        have he : 2+(l-2) = l := by omega
        simpa only [he] using radiusSquared_homogeneous.mul hU
      refine ⟨C a * (P - radiusSquared * U), hom_C_mul (hP.sub hRU) a, ?_⟩
      rw [← mul_left_comm (C a), laplacian_C_mul, mul_sub, map_sub,
        laplacian_radius_pow_mul hP k,
        show radiusSquared^(k+1) * (radiusSquared * U) =
          radiusSquared^(k+1+1) * U by simp only [pow_succ, mul_assoc],
        hUL, add_sub_cancel_left,
        ← mul_assoc, mul_comm (C a), ha, one_mul]

/-- Remove a squared-radius multiple from a homogeneous polynomial to
obtain a homogeneous harmonic polynomial of the original degree. -/
theorem homogeneous_fischer_split (l : ℕ) (P : CartesianPolynomial)
    (hP : P.IsHomogeneous (l+2)) :
    ∃ H : HarmonicPolynomial (l+2), ∃ Q : CartesianPolynomial,
      Q.IsHomogeneous l ∧ P = H.val.val + radiusSquared * Q := by
  have hLap : (polynomialLaplacian P).IsHomogeneous l := by
    simpa only [Nat.add_sub_cancel] using polynomialLaplacian_homogeneous hP
  obtain ⟨Q,hQ,hQlap⟩ := exists_radius_laplacian_lift l _ hLap 0
  simp only [zero_add, pow_one, pow_zero, one_mul] at hQlap
  have hRQ : (radiusSquared * Q).IsHomogeneous (l+2) := by
    simpa only [Nat.add_comm 2 l] using radiusSquared_homogeneous.mul hQ
  let H : HomogeneousPolynomial (l+2) := ⟨P-radiusSquared*Q,hP.sub hRQ⟩
  have hH : homogeneousLaplacian (l+2) H = 0 := by
    apply Subtype.ext
    change polynomialLaplacian (P-radiusSquared*Q) = 0
    rw [map_sub, hQlap, sub_self]
  exact ⟨⟨H,hH⟩,Q,hQ,(sub_add_cancel P _).symm⟩

theorem harmonicPolynomial_of_degree_lt_two {l : ℕ} (hl : l < 2)
    (P : CartesianPolynomial) (hP : P.IsHomogeneous l) :
    ∃ H : HarmonicPolynomial l, H.val.val = P := by
  refine ⟨⟨⟨P,hP⟩,?_⟩,rfl⟩
  apply Subtype.ext
  exact laplacian_eq_zero_of_degree_lt_two hP hl

end QG.Scalar.Laboratory
