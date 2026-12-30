import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerEncodedWords
import QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorNormalization
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! The normalized alternating coefficient on the three distinguished
degree-one scalar singlet ports. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.Canonical.PartnerPorts MeasureTheory Matrix
open scoped Classical BigOperators Matrix ComplexConjugate

namespace QG.Scalar.Microscopic

/-- In the canonical convention, port `q` carries degree-one mode
`σ q` and contributes the signed normalization below. -/
def partnerSignWeight (σ : Equiv.Perm (Fin 3)) : ℂ :=
  (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) / (Real.sqrt 6 : ℂ)

/-- The coordinates are all assignments of component indices to
the three distinct physical frequency ports. -/
def partnerSignCoefficient (m : Fin 3 → Fin 3) : ℂ :=
  ∑ σ : Equiv.Perm (Fin 3), if (⇑σ : Fin 3 → Fin 3) = m then partnerSignWeight σ else 0

private theorem partnerPerm_coe_injective :
    Function.Injective (fun σ : Equiv.Perm (Fin 3) => (⇑σ : Fin 3 → Fin 3)) :=
  fun _ _ h => Equiv.ext (congrFun h)

theorem partnerSignCoefficient_perm (τ : Equiv.Perm (Fin 3)) :
    partnerSignCoefficient τ = partnerSignWeight τ := by
  simp [partnerSignCoefficient, partnerPerm_coe_injective.eq_iff]

theorem partnerSignCoefficient_absent {m : Fin 3 → Fin 3}
    (hm : ∀ σ : Equiv.Perm (Fin 3), (⇑σ : Fin 3 → Fin 3) ≠ m) :
    partnerSignCoefficient m = 0 := by
  simp [partnerSignCoefficient, hm]

private theorem partnerSignWeight_norm_sq (σ : Equiv.Perm (Fin 3)) :
    ‖partnerSignWeight σ‖ ^ 2 = (1 : ℝ) / 6 := by
  have hn : ‖((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ))‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [partnerSignWeight, norm_div, hn, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]

/-- Unit norm in the finite Euclidean coordinates of the three ports. -/
theorem partnerSignCoefficient_normalized :
    (∑ m : Fin 3 → Fin 3, ‖partnerSignCoefficient m‖ ^ 2) = 1 := by
  have hm (m : Fin 3 → Fin 3) : ‖partnerSignCoefficient m‖ ^ 2 =
      ∑ σ : Equiv.Perm (Fin 3), if (⇑σ : Fin 3 → Fin 3) = m then (1 : ℝ) / 6 else 0 := by
    by_cases h : ∃ σ : Equiv.Perm (Fin 3), (⇑σ : Fin 3 → Fin 3) = m
    · obtain ⟨σ, rfl⟩ := h
      simp [partnerSignCoefficient_perm, partnerSignWeight_norm_sq, partnerPerm_coe_injective.eq_iff]
    · have hz : ∀ σ : Equiv.Perm (Fin 3), (⇑σ : Fin 3 → Fin 3) ≠ m := by simpa using h
      simp [partnerSignCoefficient_absent hz, hz]
  simp_rw [hm]
  rw [Finset.sum_comm]
  norm_num [Fintype.card_perm]

/-- Contract the singlet against a matrix whose rows are physical ports
and whose columns are the degree-one component labels. -/
def partnerSignEvaluate (W : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin 3), partnerSignWeight σ * ∏ q, W q (σ q)

theorem partnerSignEvaluate_det (W : Matrix (Fin 3) (Fin 3) ℂ) :
    partnerSignEvaluate W = W.det / (Real.sqrt 6 : ℂ) := by
  rw [← Matrix.det_transpose W, Matrix.det_apply', Finset.sum_div]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [partnerSignWeight, Matrix.transpose_apply]
  ring

private theorem partnerSign_apply_eq_evaluate (W : Matrix (Fin 3) (Fin 3) ℂ) :
    (∑ m : Fin 3 → Fin 3, (∏ q, W q (m q)) * partnerSignCoefficient m) =
      partnerSignEvaluate W := by
  unfold partnerSignCoefficient partnerSignEvaluate
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp [mul_comm]

private def partnerSignSelector (m : Fin 3 → Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun q j => if j = m q then 1 else 0

private theorem partnerSignSelector_evaluate (m : Fin 3 → Fin 3) :
    partnerSignEvaluate (partnerSignSelector m) = partnerSignCoefficient m := by
  unfold partnerSignEvaluate partnerSignCoefficient
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : (⇑σ : Fin 3 → Fin 3) = m
  · subst m
    simp [partnerSignSelector]
  · have hne : ∃ q, σ q ≠ m q := Function.ne_iff.mp h
    obtain ⟨q, hq⟩ := hne
    rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ q)]
    · exact mul_zero _
    · simp [partnerSignSelector, hq]

/-- Apply the same one-particle component matrix at each of the three
ports, using output indices as matrix rows. -/
def partnerSignPortAction (R : Matrix (Fin 3) (Fin 3) ℂ) (c : (Fin 3 → Fin 3) → ℂ)
    (m : Fin 3 → Fin 3) : ℂ :=
  ∑ n : Fin 3 → Fin 3, (∏ q, R (m q) (n q)) * c n

/-- The alternating coefficient transforms by the determinant in the
product of the three scalar port coordinate spaces. -/
theorem partnerSignPortAction_det (R : Matrix (Fin 3) (Fin 3) ℂ) (m : Fin 3 → Fin 3) :
    partnerSignPortAction R partnerSignCoefficient m = R.det * partnerSignCoefficient m := by
  have hmatrix : Matrix.of (fun q j => R (m q) j) = partnerSignSelector m * R := by
    ext q j
    simp [Matrix.mul_apply, partnerSignSelector]
  change (∑ n : Fin 3 → Fin 3, (∏ q, Matrix.of (fun q j => R (m q) j) q (n q)) *
    partnerSignCoefficient n) = _
  rw [partnerSign_apply_eq_evaluate, hmatrix, partnerSignEvaluate_det, Matrix.det_mul,
    ← partnerSignSelector_evaluate, partnerSignEvaluate_det]
  ring

theorem partnerSignPortAction_singlet (R : Matrix (Fin 3) (Fin 3) ℂ) (hR : R.det = 1) :
    partnerSignPortAction R partnerSignCoefficient = partnerSignCoefficient := by
  funext m
  rw [partnerSignPortAction_det, hR, one_mul]

section Canonical

variable {s : IdleLaw.Setting} {pairs : ℕ} (L : Layout s pairs)

/-- The finite coordinate assignment placed at the canonical three
singlet lines, with one scalar particle at each line. -/
def partnerSignWord (m : Fin 3 → Fin 3) : IdleLaw.Word :=
  ∑ q, Finsupp.single (PartnerPorts.scalarMode 1 (m q), L.singletLines q) 1

theorem partnerSignWord_perm (σ : Equiv.Perm (Fin 3)) :
    partnerSignWord L σ = L.singletWord true σ := by
  simp [partnerSignWord, Layout.singletWord]

theorem partnerSign_signedOverlap (c : Constants) (H : Harmonics) (d : Mesh s) (slot : ℤ)
    (a : PartnerFrame.Signs) (ha : a.1 = true) (ν : IdleLaw.Word) (f : Amp) :
    signedOverlap L c H d slot a ν f =
      ∑ σ : Equiv.Perm (Fin 3), partnerSignWeight σ *
        conj (wordOverlap c H d slot (L.encode a ν σ) f) := by
  rw [signedOverlap, ite_eq_left ha, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro σ _
  rw [partnerSignWeight]
  ring


/-- The same alternating weights on the actual canonical encoded occupations. -/
def partnerSignEncodedCoefficients (a : PartnerFrame.Signs) (ν : IdleLaw.Word) :
    IdleLaw.Word →₀ ℂ :=
  ∑ σ : Equiv.Perm (Fin 3), Finsupp.single (L.encode a ν σ) (partnerSignWeight σ)

theorem partnerSignEncodedCoefficients_apply (a : PartnerFrame.Signs) (ν : IdleLaw.Word)
    (hinj : Function.Injective (L.encode a ν)) (σ : Equiv.Perm (Fin 3)) :
    partnerSignEncodedCoefficients L a ν (L.encode a ν σ) = partnerSignWeight σ := by
  simp [partnerSignEncodedCoefficients, Finsupp.finsetSum_apply, Finsupp.single_apply,
    hinj.eq_iff]

/-- For the concrete partner layout the six odd-sector permutations
occupy distinct actual words, so the normalization survives placement. -/
theorem partnerSignEncodedCoefficients_normalized (g : PartnerPortIntegers s)
    {code : ℕ} (hp : 0 < pairs) (hc : code < (codeBase s) ^ pairs)
    (a : PartnerFrame.Signs) (ha : a.1 = true) {ν : IdleLaw.Word}
    (hν : (partnerPortLayout g hp hc).angularWord ν) :
    let u := partnerSignEncodedCoefficients (partnerPortLayout g hp hc) a ν
    (∑ w ∈ u.support, ‖u w‖ ^ 2) = 1 := by
  let P := partnerPortLayout g hp hc
  let u := partnerSignEncodedCoefficients P a ν
  have hinj : Function.Injective (P.encode a ν) := by
    intro σ τ h
    exact ((partnerEncodedWord_eq_iff g hp hc a a hν hν σ τ).mp h).2.2 ha
  let e : Equiv.Perm (Fin 3) ↪ IdleLaw.Word := ⟨P.encode a ν, hinj⟩
  have hread (σ : Equiv.Perm (Fin 3)) : u (e σ) = partnerSignWeight σ :=
    partnerSignEncodedCoefficients_apply P a ν hinj σ
  have hsupp : u.support = Finset.univ.map e := by
    ext w
    rw [Finsupp.mem_support_iff, Finset.mem_map]
    constructor
    · intro hw
      by_contra! h
      apply hw
      simp [u, partnerSignEncodedCoefficients, Finsupp.finsetSum_apply,
        show ∀ σ : Equiv.Perm (Fin 3), P.encode a ν σ ≠ w from fun σ => h σ (Finset.mem_univ σ)]
    · rintro ⟨σ, _, rfl⟩
      rw [hread]
      intro h
      have hn := partnerSignWeight_norm_sq σ
      norm_num [h] at hn
  change (∑ w ∈ u.support, ‖u w‖ ^ 2) = 1
  rw [hsupp, Finset.sum_map]
  simp only [hread, partnerSignWeight_norm_sq]
  norm_num [Fintype.card_perm]

end Canonical


section DegreeOneAxes

open private integrable_solid_continuous from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorNormalization

/-- The rows are the actual degree-one optical harmonics evaluated on
the three Cartesian axes, in the given order of the optical modes. -/
def partnerDegreeOneAxes (H : Harmonics) : Mat3 :=
  fun i j => H.Y 1 i (EuclideanSpace.single j 1)

private theorem degreeOne_eq_fderiv (H : Harmonics) (i : Fin 3) (p : Space3) :
    fderiv ℝ (H.Y 1 i) 0 p = H.Y 1 i p := by
  have hd := ((H.smooth 1 i 1).differentiable (by norm_num) 0).hasFDerivAt
  have hl : HasDerivAt (fun a : ℝ => a • p) p 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const p
  have hc := hd.comp_hasDerivAt_of_eq 0 hl (by simp)
  have he : H.Y 1 i ∘ (fun a : ℝ => a • p) = fun a : ℝ => a * H.Y 1 i p := by
    funext a
    simpa using H.homogeneous 1 i a p
  rw [he] at hc
  exact hc.unique (by simpa using (hasDerivAt_id (0 : ℝ)).mul_const (H.Y 1 i p))

/-- Degree-one homogeneity and differentiability at zero give the
Cartesian linear read for the actual optical basis. -/
theorem partnerDegreeOneAxes_read (H : Harmonics) (p : Space3) (i : Fin 3) :
    (partnerDegreeOneAxes H *ᵥ (fun j => p j)) i = H.Y 1 i p := by
  have hs : ∑ j, p j • EuclideanSpace.single j (1 : ℝ) = p := by
    simpa using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr p
  have hf := congrArg (fun q => fderiv ℝ (H.Y 1 i) 0 q) hs
  simp only [map_sum, map_smul, degreeOne_eq_fderiv, smul_eq_mul] at hf
  simpa [partnerDegreeOneAxes, Matrix.mulVec, dotProduct, mul_comm] using hf

/-- Solid-angle orthonormality makes the degree-one change of axes
invertible in the actual optical basis. -/
theorem partnerDegreeOneAxes_det_isUnit (H : Harmonics) :
    IsUnit (partnerDegreeOneAxes H).det := by
  let S := partnerDegreeOneAxes H
  apply (Matrix.isUnit_iff_isUnit_det S).mp
  apply Matrix.vecMul_injective_iff_isUnit.mp
  intro u v h
  change u ᵥ* S = v ᵥ* S at h
  have hz : (u - v) ᵥ* S = 0 := by
    rw [Matrix.sub_vecMul, h, sub_self]
  have hread (p : Space3) : ∑ i, (u - v) i * H.Y 1 i p = 0 := by
    simp_rw [← partnerDegreeOneAxes_read H p]
    change (u - v) ⬝ᵥ (S *ᵥ fun j => p j) = 0
    rw [Matrix.dotProduct_mulVec, hz, zero_dotProduct]
  apply sub_eq_zero.mp
  funext i
  calc
    (u - v) i = ∑ j : Fin 3, (u - v) j * (∫ n : Angle, H.Y 1 j n.val * H.Y 1 i n.val ∂solid) := by
      simp [H.orthogonal, mul_ite, Fin.val_inj]
    _ = ∫ n : Angle, ∑ j : Fin 3, (u - v) j * (H.Y 1 j n.val * H.Y 1 i n.val) ∂solid := by
      rw [integral_finsetSum]
      · simp only [integral_const_mul]
      · intro j _
        exact (integrable_solid_continuous (((H.smooth 1 j 0).continuous.mul
          (H.smooth 1 i 0).continuous).comp continuous_subtype_val)).const_mul _
    _ = 0 := by
      simp_rw [← mul_assoc, ← Finset.sum_mul, hread, zero_mul, integral_zero]
    _ = (0 : Fin 3 → ℝ) i := rfl

/-- The real component matrix acting on the optical degree-one read
when Cartesian momentum is sent to `R p`. -/
def partnerDegreeOneRotation (H : Harmonics) (R : Mat3) : Mat3 :=
  partnerDegreeOneAxes H * R * (partnerDegreeOneAxes H)⁻¹

theorem partnerDegreeOneRotation_read (H : Harmonics) (R : Mat3) (p : Space3) (i : Fin 3) :
    (partnerDegreeOneRotation H R *ᵥ (fun j => H.Y 1 j p)) i =
      H.Y 1 i (WithLp.toLp 2 (R *ᵥ fun j => p j)) := by
  simp_rw [← partnerDegreeOneAxes_read H]
  rw [Matrix.mulVec_mulVec, partnerDegreeOneRotation, Matrix.mul_assoc (partnerDegreeOneAxes H * R),
    Matrix.nonsing_inv_mul _ (partnerDegreeOneAxes_det_isUnit H), mul_one, ← Matrix.mulVec_mulVec]

theorem partnerDegreeOneRotation_det (H : Harmonics) (R : Mat3) :
    (partnerDegreeOneRotation H R).det = R.det := by
  let S := partnerDegreeOneAxes H
  change (S * R * S⁻¹).det = R.det
  calc
    _ = R.det * (S⁻¹ * S).det := by simp only [Matrix.det_mul]; ring
    _ = R.det := by rw [Matrix.nonsing_inv_mul _ (partnerDegreeOneAxes_det_isUnit H), Matrix.det_one, mul_one]

/-- Proper spatial rotations fix the singlet in the actual optical
mode coordinates, independently of the degree-one basis orientation. -/
theorem partnerSignPortAction_spatial_singlet (H : Harmonics) (R : Mat3) (hR : spinFrame R) :
    partnerSignPortAction ((partnerDegreeOneRotation H R).map (algebraMap ℝ ℂ))
      partnerSignCoefficient = partnerSignCoefficient := by
  apply partnerSignPortAction_singlet
  change ((algebraMap ℝ ℂ).mapMatrix (partnerDegreeOneRotation H R)).det = 1
  rw [← RingHom.map_det, partnerDegreeOneRotation_det, hR.2, map_one]

end DegreeOneAxes


section ScalarWaves

variable {s : IdleLaw.Setting} {pairs : ℕ} (L : Layout s pairs)

private theorem partnerSignSpatial_norm (R : Mat3) (hR : Rᵀ * R = 1) (p : Space3) :
    ‖WithLp.toLp 2 (R *ᵥ fun j => p j)‖ = ‖p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [pow_two]
  let v : Fin 3 → ℝ := fun j => p j
  change (R *ᵥ v) ⬝ᵥ (R *ᵥ v) = v ⬝ᵥ v
  calc
    _ = (v ᵥ* Rᵀ) ⬝ᵥ (R *ᵥ v) := by rw [Matrix.vecMul_transpose]
    _ = _ := by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hR, Matrix.vecMul_one]

private def partnerSignRadial (c : Constants) (d : Mesh s) (slot : ℤ)
    (q : Fin 3) (ρ : ℝ) : ℂ :=
  (c.length ^ (3/2 : ℝ) : ℝ) * port d (L.singletLines q) slot ρ *
    (ρ⁻¹ * c.length : ℝ) / (ρ : ℂ)

private theorem partnerSignScalarWave_factor (c : Constants) (H : Harmonics) (d : Mesh s)
    (slot : ℤ) (q i : Fin 3) (p : Space3) :
    IdleLaw.wave c H d (PartnerPorts.scalarMode 1 i, L.singletLines q) slot p sc =
      partnerSignRadial L c d slot q ‖c.length • p‖ * (H.Y 1 i p : ℂ) := by
  have hscalar (k : Space3) : angularFiber H (PartnerPorts.scalarMode 1 i) k sc = H.Y 1 i k := by
    unfold angularFiber
    rw [ite_eq_left (show (PartnerPorts.scalarMode 1 i).type = .scalar from rfl)]
    rfl
  simp only [IdleLaw.wave, dilate, mode, hscalar, smul_smul, H.homogeneous, pow_one,
    Complex.ofReal_mul, partnerSignRadial]
  ring

/-- An ordered scalar wave on the three canonical singlet ports, with
the original radial profile and the exact normalized permutation sign. -/
def partnerSignPortWave (c : Constants) (H : Harmonics) (d : Mesh s) (slot : ℤ)
    (p : Fin 3 → Space3) : ℂ :=
  partnerSignEvaluate (Matrix.of fun q i =>
    IdleLaw.wave c H d (PartnerPorts.scalarMode 1 i, L.singletLines q) slot (p q) sc)

/-- The ordered three-port scalar wave transforms by the Cartesian
determinant. Each radial port factor is unchanged by the orthogonal
momentum transformation. -/
theorem partnerSignPortWave_det (c : Constants) (H : Harmonics) (d : Mesh s) (slot : ℤ)
    (R : Mat3) (hR : Rᵀ * R = 1) (p : Fin 3 → Space3) :
    partnerSignPortWave L c H d slot (fun q => WithLp.toLp 2 (R *ᵥ fun j => p q j)) =
      (R.det : ℂ) * partnerSignPortWave L c H d slot p := by
  let W (p : Fin 3 → Space3) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun q i =>
    IdleLaw.wave c H d (PartnerPorts.scalarMode 1 i, L.singletLines q) slot (p q) sc
  let B := (algebraMap ℝ ℂ).mapMatrix (partnerDegreeOneRotation H R)
  have hW : W (fun q => WithLp.toLp 2 (R *ᵥ fun j => p q j)) = W p * Bᵀ := by
    ext q i
    change IdleLaw.wave c H d (PartnerPorts.scalarMode 1 i, L.singletLines q) slot
      (WithLp.toLp 2 (R *ᵥ fun j => p q j)) sc = ∑ j,
        IdleLaw.wave c H d (PartnerPorts.scalarMode 1 j, L.singletLines q) slot (p q) sc *
          (partnerDegreeOneRotation H R i j : ℂ)
    simp_rw [partnerSignScalarWave_factor L]
    rw [norm_smul, partnerSignSpatial_norm R hR, ← norm_smul, ← partnerDegreeOneRotation_read H R]
    simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  change partnerSignEvaluate (W _) = (R.det : ℂ) * partnerSignEvaluate (W p)
  rw [hW, partnerSignEvaluate_det, partnerSignEvaluate_det, Matrix.det_mul, Matrix.det_transpose,
    show B.det = (R.det : ℂ) by
      dsimp only [B]
      rw [← RingHom.map_det, partnerDegreeOneRotation_det]
      rfl]
  ring

theorem partnerSignPortWave_singlet (c : Constants) (H : Harmonics) (d : Mesh s) (slot : ℤ)
    (R : Mat3) (hR : spinFrame R) (p : Fin 3 → Space3) :
    partnerSignPortWave L c H d slot (fun q => WithLp.toLp 2 (R *ᵥ fun j => p q j)) =
      partnerSignPortWave L c H d slot p := by
  rw [partnerSignPortWave_det L c H d slot R hR.1, hR.2, Complex.ofReal_one, one_mul]

theorem partnerSignPortWave_odd (c : Constants) (H : Harmonics) (d : Mesh s) (slot : ℤ)
    (p : Fin 3 → Space3) :
    partnerSignPortWave L c H d slot (-p) = -partnerSignPortWave L c H d slot p := by
  have h := partnerSignPortWave_det L c H d slot (-(1 : Mat3)) (by simp) p
  have hneg : (fun q => WithLp.toLp 2 ((-(1 : Mat3)) *ᵥ fun j => p q j)) = -p := by
    funext q
    apply WithLp.ofLp_injective
    change ((-(1 : Mat3)) *ᵥ fun j => p q j) = fun j => -p q j
    rw [Matrix.neg_mulVec, Matrix.one_mulVec]
    rfl
  have hdet : (-(1 : Mat3)).det = -1 := by norm_num [Matrix.det_neg]
  rw [hneg, hdet, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] at h
  exact h

end ScalarWaves

end QG.Scalar.Microscopic
