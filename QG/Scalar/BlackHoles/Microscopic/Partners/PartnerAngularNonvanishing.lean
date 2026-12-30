import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAngularHigherSpin

/-! Nonvanishing of the explicit angular partner moments from planar
harmonic powers and the homogeneous Fischer splitting. -/

noncomputable section

open Filter MeasureTheory Matrix MvPolynomial QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Scalar.Barriers QG.Scalar.Laboratory
open scoped Classical BigOperators Gradient InnerProductSpace

namespace QG.Scalar.Microscopic

open private angularOptical_span angularPairing_eq from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAngularRotation
open private partnerSolid_integrable from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAngularAssembly
open private restrictSpherePolynomial_radius from QG.Scalar.Measurements.Area.Multipoles.SolidHarmonicBasis
open private radius_Laplacian_mul hom_C_mul laplacian_eq_zero_of_degree_lt_two polynomialLaplacian_homogeneous
  from QG.Scalar.Measurements.Area.Focusing.FischerDecomposition

private def partnerPolynomialRead (H : Harmonics) (J : ℕ) (m : Fin (2*J+1)) :
    CartesianPolynomial →ₗ[ℝ] ℝ where
  toFun P := ∫ n : Angle, polynomialFunction P n.val * H.Y J m n.val ∂solid
  map_add' P Q := by
    simp only [polynomialFunction_add, Pi.add_apply, add_mul]
    apply integral_add
    all_goals
      apply partnerSolid_integrable
      exact ((polynomialFunction_contDiff _ 0).continuous.comp continuous_subtype_val).mul
        ((H.smooth J m 0).continuous.comp continuous_subtype_val)
  map_smul' a P := by
    simp only [RingHom.id_apply, polynomialFunction_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact integral_const_mul _ _

private theorem partnerPolynomialRead_radius (H : Harmonics) (J : ℕ) (m : Fin (2*J+1))
    (P : CartesianPolynomial) :
    partnerPolynomialRead H J m (radiusSquared * P) = partnerPolynomialRead H J m P := by
  change (∫ n : Angle, polynomialFunction (radiusSquared * P) n.val * H.Y J m n.val ∂solid) = _
  apply integral_congr_ae
  filter_upwards with n
  have hr : polynomialFunction radiusSquared n.val = 1 :=
    congrArg (fun f : C(Angle,ℝ) => f n) restrictSpherePolynomial_radius
  change ((MvPolynomial.eval (fun i => n.val i)) (radiusSquared * P)) * H.Y J m n.val = _
  rw [map_mul, show MvPolynomial.eval (fun i => n.val i) radiusSquared = 1 from hr, one_mul]
  rfl

private theorem partnerPolynomialRead_harmonic_other (H : Harmonics) {J k : ℕ}
    (m : Fin (2*J+1)) (P : HarmonicPolynomial k) (hk : k ≠ J) :
    partnerPolynomialRead H J m P.val.val = 0 :=
  solid_orthogonal (harmonicFunction_contDiff P 2) (H.smooth J m 2) (harmonicFunction_harmonic P)
    (H.harmonic J m) (harmonicFunction_homogeneous P) (H.homogeneous J m) hk

private theorem partnerPolynomialRead_below (H : Harmonics) {J k : ℕ}
    (m : Fin (2*J+1)) {P : CartesianPolynomial} (hP : P.IsHomogeneous k) (hk : k < J) :
    partnerPolynomialRead H J m P = 0 := by
  induction k using Nat.strong_induction_on generalizing P with
  | h k ih =>
    by_cases hsmall : k < 2
    · obtain ⟨Q,rfl⟩ := harmonicPolynomial_of_degree_lt_two hsmall P hP
      exact partnerPolynomialRead_harmonic_other H m Q hk.ne
    · have he : k - 2 + 2 = k := by omega
      obtain ⟨Q,S,hS,hQS⟩ := homogeneous_fischer_split (k-2) P (he ▸ hP)
      rw [hQS, map_add, partnerPolynomialRead_radius,
        partnerPolynomialRead_harmonic_other H m Q (by omega), ih (k-2) (by omega) hS (by omega),
        zero_add]

private theorem partnerPolynomialRead_laplacian (H : Harmonics) {J : ℕ}
    (m : Fin (2*J+1)) (r : ℕ) {P : CartesianPolynomial} (hP : P.IsHomogeneous (J + 2*r)) :
    partnerPolynomialRead H J m (polynomialLaplacian P) =
      (2*(r : ℝ) * (2*(J : ℝ) + 2*r + 1)) * partnerPolynomialRead H J m P := by
  induction r generalizing P with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    by_cases hJ : J < 2
    · rw [laplacian_eq_zero_of_degree_lt_two (by simpa using hP) hJ, map_zero]
    · exact partnerPolynomialRead_below H m
        (polynomialLaplacian_homogeneous (by simpa using hP : P.IsHomogeneous J)) (by omega)
  | succ r ih =>
    have hdeg : J + 2*(r+1) = J + 2*r + 2 := by omega
    obtain ⟨Q,S,hS,hQS⟩ := homogeneous_fischer_split (J+2*r) P (hdeg ▸ hP)
    have hQ : polynomialLaplacian Q.val.val = 0 := by
      have h : homogeneousLaplacian (J+2*r+2) Q.val = 0 := Q.property
      exact congrArg Subtype.val h
    rw [hQS, map_add polynomialLaplacian, hQ, zero_add,
      radius_Laplacian_mul hS, map_add, partnerPolynomialRead_radius, ih hS]
    have hsmul (a : ℝ) : partnerPolynomialRead H J m (C a * S) =
        a * partnerPolynomialRead H J m S := by
      rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
    rw [hsmul, map_add, partnerPolynomialRead_harmonic_other H m Q (by omega),
      partnerPolynomialRead_radius, zero_add]
    push_cast
    ring

private abbrev partnerX (i : Axis) : CartesianPolynomial := MvPolynomial.X i

private def partnerPlanarRadius : CartesianPolynomial := partnerX 0 ^ 2 + partnerX 1 ^ 2

private def partnerPlanarTest (k : ℕ) (odd : Bool) : CartesianPolynomial :=
  partnerPlanarRadius ^ k * partnerX 2 ^ (if odd then 1 else 0)

private theorem partnerPlanarTest_homogeneous (k : ℕ) (odd : Bool) :
    (partnerPlanarTest k odd).IsHomogeneous (2*k + if odd then 1 else 0) := by
  have hr : partnerPlanarRadius.IsHomogeneous 2 :=
    ((isHomogeneous_X (R := ℝ) (0 : Axis)).pow 2).add ((isHomogeneous_X (R := ℝ) (1 : Axis)).pow 2)
  simpa only [partnerPlanarTest, one_mul] using
    (hr.pow k).mul ((isHomogeneous_X (R := ℝ) (2 : Axis)).pow (if odd then 1 else 0))

private def partnerComplexProbe : CartesianPolynomial →+* ℂ :=
  MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) ![(1 : ℂ),0,Complex.I]

private theorem partnerComplexProbe_radius : partnerComplexProbe radiusSquared = 0 := by
  simp [radiusSquared, partnerComplexProbe, Fin.sum_univ_three, Complex.I_sq]

private theorem partnerComplexProbe_planar (k : ℕ) (odd : Bool) :
    partnerComplexProbe (partnerPlanarTest k odd) ≠ 0 := by
  cases odd <;> simp [partnerPlanarTest, partnerPlanarRadius, partnerComplexProbe, Complex.I_ne_zero]

private theorem partnerPolynomialRead_sameDegree (H : Harmonics) {J : ℕ} {P : CartesianPolynomial}
    (hP : P.IsHomogeneous J) (hprobe : partnerComplexProbe P ≠ 0) :
    ∃ m, partnerPolynomialRead H J m P ≠ 0 := by
  have htop : ∃ Q : HarmonicPolynomial J, Q.val.val ≠ 0 ∧
      ∀ m, partnerPolynomialRead H J m P = partnerPolynomialRead H J m Q.val.val := by
    by_cases hsmall : J < 2
    · obtain ⟨Q,hQ⟩ := harmonicPolynomial_of_degree_lt_two hsmall P hP
      refine ⟨Q, ?_, fun m => by rw [← hQ]⟩
      intro h
      apply hprobe
      rw [← hQ, h, map_zero]
    · have he : J-2+2 = J := by omega
      obtain ⟨Q,S,hS,hQS⟩ := homogeneous_fischer_split (J-2) P (he ▸ hP)
      let Q' : HarmonicPolynomial J := he ▸ Q
      have htransport {i j : ℕ} (hij : i = j) (W : HarmonicPolynomial i) :
          (hij ▸ W : HarmonicPolynomial j).val.val = W.val.val := by
        subst j
        rfl
      have hQ' : Q'.val.val = Q.val.val := htransport he Q
      refine ⟨Q', ?_, fun m => ?_⟩
      · intro h
        apply hprobe
        rw [hQS, map_add, map_mul, partnerComplexProbe_radius, zero_mul, add_zero, ← hQ', h, map_zero]
      · rw [hQS, map_add, partnerPolynomialRead_radius,
          partnerPolynomialRead_below H m hS (by omega), add_zero, hQ']
  obtain ⟨Q,hQ,hPQ⟩ := htop
  obtain ⟨a,ha⟩ := angularOptical_span H (harmonicFunction_contDiff Q 2)
    (harmonicFunction_harmonic Q) (harmonicFunction_homogeneous Q)
  by_contra! hz
  have hcoeff (m : Fin (2*J+1)) : a m = 0 := by
    have h := angularPairing_eq H ha m
    change partnerPolynomialRead H J m Q.val.val = a m at h
    rw [← h, ← hPQ, hz]
  apply hQ
  apply polynomialFunction_injective
  funext p
  simpa only [harmonicFunction, hcoeff, zero_mul, Finset.sum_const_zero, polynomialFunction_zero, Pi.zero_apply] using ha p

private theorem partnerPlanarRadius_pderiv_zero :
    pderiv 0 partnerPlanarRadius = (2 : CartesianPolynomial) * partnerX 0 := by
  simp [partnerPlanarRadius, pderiv_X_of_ne (by decide : (1 : Axis) ≠ 0)]

private theorem partnerPlanarRadius_pderiv_one :
    pderiv 1 partnerPlanarRadius = (2 : CartesianPolynomial) * partnerX 1 := by
  simp [partnerPlanarRadius, pderiv_X_of_ne (by decide : (0 : Axis) ≠ 1)]

private theorem partnerPlanarRadius_pderiv_two :
    pderiv 2 partnerPlanarRadius = 0 := by
  simp [partnerPlanarRadius, pderiv_X_of_ne (by decide : (0 : Axis) ≠ 2),
    pderiv_X_of_ne (by decide : (1 : Axis) ≠ 2)]

private theorem partnerPlanarTest_pderiv (k : ℕ) (odd : Bool) (i : Axis) (hi : i ≠ 2) :
    pderiv i (partnerPlanarTest (k+1) odd) =
      C (2*((k:ℝ)+1)) * (partnerX i * partnerPlanarTest k odd) := by
  have hr : pderiv i partnerPlanarRadius = (2 : CartesianPolynomial) * partnerX i := by
    fin_cases i
    · exact partnerPlanarRadius_pderiv_zero
    · exact partnerPlanarRadius_pderiv_one
    · exact (hi rfl).elim
  have hz : pderiv i (partnerX 2 ^ (if odd then 1 else 0)) = 0 := by
    rw [pderiv_pow, pderiv_X_of_ne (Ne.symm hi), mul_zero]
  simp only [partnerPlanarTest, pderiv_mul, hz, mul_zero, add_zero, pderiv_pow,
    Nat.add_sub_cancel, hr, map_mul, map_add, map_one, map_ofNat, map_natCast]
  push_cast
  ring

private theorem partnerPlanarTest_pderiv_zeroDegree (odd : Bool) (i : Axis) (hi : i ≠ 2) :
    pderiv i (partnerPlanarTest 0 odd) = 0 := by
  cases odd <;> simp [partnerPlanarTest, pderiv_X_of_ne (Ne.symm hi)]

private theorem partnerPlanarTest_pderiv_two_twice (k : ℕ) (odd : Bool) :
    pderiv 2 (pderiv 2 (partnerPlanarTest k odd)) = 0 := by
  cases odd <;> simp [partnerPlanarTest, partnerPlanarRadius_pderiv_two]

private theorem partnerPlanarTest_euler (k : ℕ) (odd : Bool) :
    partnerX 0 * pderiv 0 (partnerPlanarTest k odd) + partnerX 1 * pderiv 1 (partnerPlanarTest k odd) =
      C (2*(k:ℝ)) * partnerPlanarTest k odd := by
  cases k with
  | zero =>
    simp [partnerPlanarTest_pderiv_zeroDegree _ _ (by decide : (0 : Axis) ≠ 2),
      partnerPlanarTest_pderiv_zeroDegree _ _ (by decide : (1 : Axis) ≠ 2)]
  | succ k =>
    rw [partnerPlanarTest_pderiv k odd 0 (by decide), partnerPlanarTest_pderiv k odd 1 (by decide)]
    simp only [partnerPlanarTest, pow_succ', Nat.cast_succ]
    unfold partnerPlanarRadius
    ring

private theorem partnerPlanarTest_laplacian (k : ℕ) (odd : Bool) :
    polynomialLaplacian (partnerPlanarTest (k+1) odd) =
      C (4*((k:ℝ)+1)^2) * partnerPlanarTest k odd := by
  rw [polynomialLaplacian_apply, Fin.sum_univ_three, partnerPlanarTest_pderiv_two_twice, add_zero]
  rw [partnerPlanarTest_pderiv k odd 0 (by decide), partnerPlanarTest_pderiv k odd 1 (by decide)]
  simp only [pderiv_mul, pderiv_C, pderiv_X_self, zero_mul, one_mul, zero_add]
  calc
    _ = C (2*((k:ℝ)+1)) * ((2 : CartesianPolynomial) * partnerPlanarTest k odd +
          (partnerX 0 * pderiv 0 (partnerPlanarTest k odd) +
            partnerX 1 * pderiv 1 (partnerPlanarTest k odd))) := by ring
    _ = _ := by
      rw [partnerPlanarTest_euler]
      simp only [map_add, map_mul, map_pow, map_one, map_ofNat, map_natCast]
      ring

private theorem partnerPlanarTest_nonzeroRead (H : Harmonics) (k r : ℕ) (odd : Bool) :
    ∃ m, partnerPolynomialRead H (2*k + if odd then 1 else 0) m (partnerPlanarTest (k+r) odd) ≠ 0 := by
  induction r with
  | zero =>
    simpa only [Nat.add_zero] using partnerPolynomialRead_sameDegree H
      (partnerPlanarTest_homogeneous k odd) (partnerComplexProbe_planar k odd)
  | succ r ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨m, ?_⟩
    intro hz
    let J := 2*k + if odd then 1 else 0
    have hP : (partnerPlanarTest (k+r+1) odd).IsHomogeneous (J + 2*(r+1)) := by
      have h := partnerPlanarTest_homogeneous (k+r+1) odd
      convert h using 1
      unfold J
      omega
    have h := partnerPolynomialRead_laplacian H m (r+1) hP
    rw [show partnerPolynomialRead H J m (partnerPlanarTest (k+r+1) odd) = 0 from hz,
      mul_zero, partnerPlanarTest_laplacian] at h
    rw [← smul_eq_C_mul, map_smul, smul_eq_mul] at h
    exact (mul_ne_zero (by positivity) hm) h


/-- Real and imaginary Cartesian polynomials of the planar harmonic power. -/
private def partnerPlanarPower : ℕ → CartesianPolynomial × CartesianPolynomial
  | 0 => (1, 0)
  | l+1 =>
    let (A,B) := partnerPlanarPower l
    (partnerX 0 * A - partnerX 1 * B, partnerX 1 * A + partnerX 0 * B)

private theorem partnerPlanarPower_homogeneous (l : ℕ) :
    (partnerPlanarPower l).1.IsHomogeneous l ∧ (partnerPlanarPower l).2.IsHomogeneous l := by
  induction l with
  | zero => exact ⟨isHomogeneous_one Axis ℝ, isHomogeneous_zero Axis ℝ 0⟩
  | succ l ih =>
    have h (i : Axis) : (partnerX i).IsHomogeneous 1 := isHomogeneous_X (R := ℝ) i
    simpa only [partnerPlanarPower, Nat.add_comm 1 l] using
      And.intro (((h 0).mul ih.1).sub ((h 1).mul ih.2))
        (((h 1).mul ih.1).add ((h 0).mul ih.2))

private theorem partnerPlanarPower_norm (l : ℕ) :
    (partnerPlanarPower l).1 ^ 2 + (partnerPlanarPower l).2 ^ 2 = partnerPlanarRadius ^ l := by
  induction l with
  | zero => simp [partnerPlanarPower]
  | succ l ih =>
    simp only [partnerPlanarPower, pow_succ' _ l]
    rw [← ih]
    unfold partnerPlanarRadius
    ring

private theorem partnerPlanarPower_pderiv (l : ℕ) :
    let A := (partnerPlanarPower l).1
    let B := (partnerPlanarPower l).2
    let A' := (partnerPlanarPower (l+1)).1
    let B' := (partnerPlanarPower (l+1)).2
    pderiv 0 A' = (l+1 : CartesianPolynomial) * A ∧
    pderiv 1 A' = -(l+1 : CartesianPolynomial) * B ∧
    pderiv 0 B' = (l+1 : CartesianPolynomial) * B ∧
    pderiv 1 B' = (l+1 : CartesianPolynomial) * A := by
  induction l with
  | zero => simp [partnerPlanarPower]
  | succ l ih =>
    obtain ⟨hA0,hA1,hB0,hB1⟩ := ih
    dsimp only
    have h01 : (0 : Axis) ≠ 1 := by decide
    have h10 : (1 : Axis) ≠ 0 := by decide
    rw [show (partnerPlanarPower (l+1+1)).1 =
        partnerX 0 * (partnerPlanarPower (l+1)).1 - partnerX 1 * (partnerPlanarPower (l+1)).2 from rfl,
      show (partnerPlanarPower (l+1+1)).2 =
        partnerX 1 * (partnerPlanarPower (l+1)).1 + partnerX 0 * (partnerPlanarPower (l+1)).2 from rfl]
    simp only [map_sub, map_add, pderiv_mul, pderiv_X_self, pderiv_X_of_ne h01,
      pderiv_X_of_ne h10, one_mul, zero_mul, zero_add, hA0, hA1, hB0, hB1]
    simp only [partnerPlanarPower, Nat.cast_succ]
    constructor
    · ring
    constructor
    · ring
    constructor <;> ring

private theorem partnerPlanarPower_pderiv_two (l : ℕ) :
    pderiv 2 (partnerPlanarPower l).1 = 0 ∧ pderiv 2 (partnerPlanarPower l).2 = 0 := by
  induction l with
  | zero => simp [partnerPlanarPower]
  | succ l ih =>
    simp [partnerPlanarPower, pderiv_X_of_ne (by decide : (0 : Axis) ≠ 2),
      pderiv_X_of_ne (by decide : (1 : Axis) ≠ 2), ih.1, ih.2]

private theorem partnerPlanarPower_harmonic (l : ℕ) :
    polynomialLaplacian (partnerPlanarPower l).1 = 0 ∧
    polynomialLaplacian (partnerPlanarPower l).2 = 0 := by
  cases l with
  | zero => simp [partnerPlanarPower, polynomialLaplacian_apply]
  | succ l =>
    obtain ⟨hA0,hA1,hB0,hB1⟩ := partnerPlanarPower_pderiv l
    obtain ⟨hA2,hB2⟩ := partnerPlanarPower_pderiv_two (l+1)
    have hz (i : Axis) : pderiv i ((l : CartesianPolynomial) + 1) = 0 := by
      rw [map_add, ← C_eq_coe_nat (R := ℝ) l, pderiv_C, pderiv_one, add_zero]
    simp only [polynomialLaplacian_apply, Fin.sum_univ_three, hA0, hA1, hA2,
      hB0, hB1, hB2, map_zero, add_zero, pderiv_mul, hz, map_neg, zero_mul, zero_add]
    cases l with
    | zero => simp [partnerPlanarPower]
    | succ l =>
      obtain ⟨hA0,hA1,hB0,hB1⟩ := partnerPlanarPower_pderiv l
      rw [hA0, hA1, hB0, hB1]
      constructor <;> ring


open private partnerTriple partnerTriple_apply partnerTriple_sum_middle partnerTriple_sum_last
  partnerTriple_continuous partnerGradient_continuous from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAngularHigherSpin

private theorem partnerPolynomial_expansion (H : Harmonics) {l : ℕ} {P : CartesianPolynomial}
    (hP : P.IsHomogeneous l) (hL : polynomialLaplacian P = 0) :
    ∃ a : Fin (2*l+1) → ℝ, ∀ p, polynomialFunction P p = ∑ i, a i * H.Y l i p :=
  angularOptical_span H (polynomialFunction_contDiff P 2)
    (by rw [grad2_polynomialFunction, hL, polynomialFunction_zero])
    (polynomialFunction_homogeneous hP)

private theorem partnerSolid_pairing_zero {I : Type*} [Fintype I]
    {f : Angle → ℝ} {u : I → Angle → ℝ} (v : Angle → ℝ) (c : I → ℝ)
    (hv : Continuous v) (hu : ∀ i, Continuous (u i))
    (hf : ∀ n, f n = ∑ i, c i * u i n)
    (hz : ∀ i, (∫ n : Angle, u i n * v n ∂solid) = 0) :
    (∫ n : Angle, f n * v n ∂solid) = 0 := by
  calc
    _ = ∫ n : Angle, ∑ i, c i * (u i n * v n) ∂solid := by
      apply integral_congr_ae
      filter_upwards with n
      simp only [hf, Finset.sum_mul, mul_assoc]
    _ = _ := by
      rw [integral_finsetSum]
      · simp only [integral_const_mul, hz, mul_zero, Finset.sum_const_zero]
      · intro i _
        exact partnerSolid_integrable (continuous_const.mul ((hu i).mul hv))

private theorem partnerPolynomialRead_square_zero (H : Harmonics) (l J : ℕ)
    (m : Fin (2*J+1)) {P : CartesianPolynomial}
    (hP : P.IsHomogeneous l) (hL : polynomialLaplacian P = 0)
    (hz : ∀ ij, partnerHarmonicMoment H l J m ij = 0) :
    partnerPolynomialRead H J m (P ^ 2) = 0 := by
  obtain ⟨a,ha⟩ := partnerPolynomial_expansion H hP hL
  change (∫ n : Angle, polynomialFunction (P ^ 2) n.val * H.Y J m n.val ∂solid) = 0
  refine partnerSolid_pairing_zero _ (fun ij : Fin (2*l+1) × Fin (2*l+1) => a ij.1 * a ij.2)
    ((H.smooth J m 0).continuous.comp continuous_subtype_val) (u := fun ij n =>
      H.Y l ij.1 n.val * H.Y l ij.2 n.val) (fun ij =>
        ((H.smooth l ij.1 0).continuous.mul (H.smooth l ij.2 0).continuous).comp
          continuous_subtype_val) ?_ hz
  intro n
  change (MvPolynomial.eval (fun i => n.val i)) (P ^ 2) = _
  rw [map_pow, show MvPolynomial.eval (fun i => n.val i) P = _ from ha n.val, pow_two,
    Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The symmetric product moments are nonzero in every even output degree
at most twice the input degree, in the real optical basis and solid measure. -/
theorem partnerHarmonicMoment_nonzero (H : Harmonics) (l k : ℕ) (hk : k ≤ l) :
    ∃ m ij, partnerHarmonicMoment H l (2*k) m ij ≠ 0 := by
  obtain ⟨m,hm⟩ := partnerPlanarTest_nonzeroRead H k (l-k) false
  rw [Nat.add_sub_of_le hk] at hm
  change Fin (2*(2*k)+1) at m
  change partnerPolynomialRead H (2*k) m (partnerPlanarTest l false) ≠ 0 at hm
  refine ⟨m, ?_⟩
  by_contra! hz
  obtain ⟨hA,hB⟩ := partnerPlanarPower_homogeneous l
  obtain ⟨hLA,hLB⟩ := partnerPlanarPower_harmonic l
  apply hm
  rw [show partnerPlanarTest l false = (partnerPlanarPower l).1 ^ 2 + (partnerPlanarPower l).2 ^ 2 by
      rw [partnerPlanarPower_norm]
      simp [partnerPlanarTest],
    map_add, partnerPolynomialRead_square_zero H l _ m hA hLA hz,
    partnerPolynomialRead_square_zero H l _ m hB hLB hz, add_zero]

private theorem partnerPolynomial_gradient_read (P : CartesianPolynomial) (i : Axis) (p : Space3) :
    (∇ (polynomialFunction P) p) i = polynomialFunction (pderiv i P) p := by
  rw [← partialD_polynomialFunction, partialD, ← inner_gradient_left, axis,
    EuclideanSpace.inner_single_right]
  simp

private theorem partnerPlanarPower_oriented (l : ℕ) (p : Space3) :
    partnerTriple p (∇ (polynomialFunction (partnerPlanarPower (l+1)).1) p)
      (∇ (polynomialFunction (partnerPlanarPower (l+1)).2) p) =
      ((l : ℝ)+1)^2 * polynomialFunction (partnerPlanarTest l true) p := by
  obtain ⟨hA0,hA1,hB0,hB1⟩ := partnerPlanarPower_pderiv l
  obtain ⟨hA2,hB2⟩ := partnerPlanarPower_pderiv_two (l+1)
  let U := ∇ (polynomialFunction (partnerPlanarPower (l+1)).1) p
  let V := ∇ (polynomialFunction (partnerPlanarPower (l+1)).2) p
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![(fun i => p i), (fun i => U i), (fun i => V i)]
  rw [partnerTriple_apply]
  change M.det = _
  rw [Matrix.det_fin_three M]
  change p 0 * U 1 * V 2 - p 0 * U 2 * V 1 - p 1 * U 0 * V 2 +
    p 1 * U 2 * V 0 + p 2 * U 0 * V 1 - p 2 * U 1 * V 0 = _
  have hn := congrArg (fun P => MvPolynomial.eval (fun i => p i) P) (partnerPlanarPower_norm l)
  simp only [map_add, map_pow] at hn
  have htest : partnerPlanarTest l true = partnerPlanarRadius ^ l * partnerX 2 := by
    simp [partnerPlanarTest]
  rw [htest]
  simp only [U, V, partnerPolynomial_gradient_read, hA0, hA1, hA2, hB0, hB1, hB2,
    polynomialFunction, map_add, map_mul, map_neg, map_natCast, map_one, map_zero,
    mul_zero, zero_mul, sub_zero, add_zero, map_pow, eval_X]
  rw [← hn]
  ring

private theorem partnerGradient_expansion (H : Harmonics) (l : ℕ) {f : Function3}
    {a : Fin (2*l+1) → ℝ} (ha : ∀ p, f p = ∑ i, a i * H.Y l i p) (p : Space3) :
    ∇ f p = ∑ i, a i • ∇ (H.Y l i) p := by
  rw [funext ha]
  unfold gradient
  rw [fderiv_fun_sum (fun i _ => ((H.smooth l i 1).differentiable one_ne_zero p).const_mul (a i)),
    map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_const_mul ((H.smooth l i 1).differentiable one_ne_zero p), map_smul]

/-- The oriented differential moments are nonzero in every positive odd
output degree below twice the input degree, in the real optical basis and solid measure. -/
theorem partnerOrientedHarmonicMoment_nonzero (H : Harmonics) (l k : ℕ) (hk : k ≤ l) :
    ∃ m ij, partnerOrientedHarmonicMoment H (l+1) (2*k+1) m ij ≠ 0 := by
  obtain ⟨m,hm⟩ := partnerPlanarTest_nonzeroRead H k (l-k) true
  rw [Nat.add_sub_of_le hk] at hm
  change partnerPolynomialRead H (2*k+1) m (partnerPlanarTest l true) ≠ 0 at hm
  refine ⟨m, ?_⟩
  by_contra! hz
  let A := (partnerPlanarPower (l+1)).1
  let B := (partnerPlanarPower (l+1)).2
  obtain ⟨hA,hB⟩ := partnerPlanarPower_homogeneous (l+1)
  obtain ⟨hLA,hLB⟩ := partnerPlanarPower_harmonic (l+1)
  obtain ⟨a,ha⟩ := partnerPolynomial_expansion H (P := A) hA hLA
  obtain ⟨b,hb⟩ := partnerPolynomial_expansion H (P := B) hB hLB
  let u (i : Fin (2*(l+1)+1)) := ∇ (H.Y (l+1) i)
  have hu (i) : Continuous (u i) := partnerGradient_continuous (H.smooth (l+1) i 1)
  have hzero : (∫ n : Angle, partnerTriple n.val (∇ (polynomialFunction A) n.val)
      (∇ (polynomialFunction B) n.val) * H.Y (2*k+1) m n.val ∂solid) = 0 := by
    refine partnerSolid_pairing_zero _ (fun ij : Fin (2*(l+1)+1) × Fin (2*(l+1)+1) =>
      a ij.1 * b ij.2) ((H.smooth (2*k+1) m 0).continuous.comp continuous_subtype_val)
      (u := fun ij n => partnerTriple n.val (u ij.1 n.val) (u ij.2 n.val))
      (fun ij => (partnerTriple_continuous continuous_id (hu ij.1) (hu ij.2)).comp
        continuous_subtype_val) ?_ hz
    intro n
    rw [partnerGradient_expansion H (l+1) ha, partnerGradient_expansion H (l+1) hb,
      partnerTriple_sum_middle, Fintype.sum_prod_type]
    simp_rw [partnerTriple_sum_last, Finset.mul_sum, ← mul_assoc]
    rfl
  change (∫ n : Angle, partnerTriple n.val (∇ (polynomialFunction (partnerPlanarPower (l+1)).1) n.val)
    (∇ (polynomialFunction (partnerPlanarPower (l+1)).2) n.val) * H.Y (2*k+1) m n.val ∂solid) = 0 at hzero
  simp_rw [partnerPlanarPower_oriented, mul_assoc, integral_const_mul] at hzero
  exact (mul_ne_zero (by positivity) hm) hzero


/-- The parity-selected angular moments are nonzero for every output
degree in the equal-degree two-port range. -/
theorem partnerParityMoment_nonzero (H : Harmonics) (l J : ℕ) (hJ : J ≤ 2*l) :
    ∃ m ij, partnerParityMoment H l J m ij ≠ 0 := by
  obtain ⟨k,rfl | rfl⟩ := Nat.even_or_odd' J
  · simpa only [partnerParityMoment, ite_eq_left (even_two_mul k)] using
      partnerHarmonicMoment_nonzero H l k (by omega)
  · cases l with
    | zero => omega
    | succ l =>
      simpa only [partnerParityMoment, ite_eq_right (Nat.not_even_iff_odd.mpr ⟨k,rfl⟩)] using
        partnerOrientedHarmonicMoment_nonzero H l k (by omega)

/-- The available concrete occupation blocks have enough optical degree
for the explicit nonzero moment in each positive partner spin. -/
theorem partnerMomentsNonzero (H : Harmonics) (s : IdleLaw.Setting) :
    PartnerMomentsNonzero H s := by
  intro b J _
  have hJ := J.isLt
  exact partnerParityMoment_nonzero H (partnerBlockDegree b) J.val (by
    simp only [partnerBlockDegree]
    omega)

/-- Real normalized higher-spin columns on the actual partner blocks,
conditional on the explicit rotor Haar Gram and uniform-frame law. -/
def partnerHigherSpinFromHaar {s : IdleLaw.Setting} {μ : Measure Mat3}
    {H : Harmonics} {D : QG.Canonical.PartnerFrame.Data s μ} (B : PartnerRotorBasis H D)
    (hμ : uniformFrames μ) : PartnerHigherSpin s H :=
  partnerHigherSpinOfMoments B hμ (partnerMomentsNonzero H s)

end QG.Scalar.Microscopic
