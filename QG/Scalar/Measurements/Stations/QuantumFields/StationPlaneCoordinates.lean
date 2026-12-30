import QG.Approximation.FiniteNets.PlaneCoordinates

/-! Real phase coordinates for two copies of a finite complex subspace. -/

noncomputable section

open QG.Approximation
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private def planeComplex (n : ℕ) : PhaseSpace n →ₗ[ℝ] EuclideanSpace ℂ (Fin n) where
  toFun a := WithLp.toLp 2 (fun i => ⟨a.fst i, a.snd i⟩)
  map_add' a b := by
    apply PiLp.ext
    intro i
    apply Complex.ext <;> rfl
  map_smul' r a := by
    apply PiLp.ext
    intro i
    change (⟨r * a.fst i, r * a.snd i⟩ : ℂ) = r • ⟨a.fst i, a.snd i⟩
    rw [Complex.real_smul]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

private theorem planeComplex_surjective (n : ℕ) : Function.Surjective (planeComplex n) := by
  intro z
  refine ⟨WithLp.toLp 2 (WithLp.toLp 2 fun i => (z i).re, WithLp.toLp 2 fun i => (z i).im), ?_⟩
  apply PiLp.ext
  intro i
  apply Complex.ext <;> rfl

private theorem planeComplex_quarter {n : ℕ} (a : PhaseSpace n) :
    planeComplex n (quarter a) = Complex.I • planeComplex n a := by
  apply PiLp.ext
  intro i
  change (⟨-a.snd i, a.fst i⟩ : ℂ) = Complex.I * ⟨a.fst i, a.snd i⟩
  exact Complex.ext (by simp [Complex.mul_re]) (by simp [Complex.mul_im])

private theorem planeComplex_inner_re {n : ℕ} (a b : PhaseSpace n) :
    (⟪planeComplex n a, planeComplex n b⟫_ℂ).re = ⟪a, b⟫_ℝ := by
  simp only [WithLp.prod_inner_apply, PiLp.inner_apply, ← Finset.sum_add_distrib]
  rw [← Complex.reCLM_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.reCLM_apply, RCLike.inner_apply, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, mul_neg, sub_neg_eq_add]
  rfl

/-- Choose coordinates that cover both copies of `P`, with the scale fixed
by the norm and symplectic form on `PhaseSpace`. -/
theorem stationPlaneCoordinates {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P : Submodule ℂ E) [Module.Finite ℂ P] :
    let n := 2 * Module.finrank ℂ P
    ∃ f g : PhaseSpace n →ₗ[ℝ] E,
      (∀ a, f a ∈ P ∧ g a ∈ P) ∧
      (∀ u ∈ P, ∀ v ∈ P, ∃ a, f a = u ∧ g a = v) ∧
      (∀ a, f (quarter a) = Complex.I • f a ∧ g (quarter a) = Complex.I • g a) ∧
      (∀ a, 2 * (‖f a‖ ^ 2 + ‖g a‖ ^ 2) = ‖a‖ ^ 2) ∧
      ∀ a b, 2 * ((⟪f a, f b⟫_ℂ).im + (⟪g a, g b⟫_ℂ).im) = ⟪quarter a, b⟫_ℝ := by
  let n := 2 * Module.finrank ℂ P
  let K := WithLp 2 (P × P)
  let unpack : K ≃ₗ[ℂ] P × P := WithLp.linearEquiv 2 ℂ (P × P)
  let _ : Module.Finite ℂ K := Module.Finite.of_surjective unpack.symm.toLinearMap unpack.symm.surjective
  have hdim : Module.finrank ℂ K = n := by
    rw [unpack.finrank_eq, Module.finrank_prod]
    exact (two_mul _).symm
  let e : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] K :=
    ((stdOrthonormalBasis ℂ K).reindex (finCongr hdim)).repr.symm
  let c : ℝ := (Real.sqrt 2)⁻¹
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hcSq : 2 * (c * c) = 1 := by
    dsimp [c]
    rw [← mul_inv, ← pow_two, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    norm_num
  let coords : PhaseSpace n →ₗ[ℝ] K :=
    c • (e.toLinearEquiv.toLinearMap.restrictScalars ℝ).comp (planeComplex n)
  have hSurj : Function.Surjective coords := by
    intro u
    obtain ⟨a, ha⟩ := planeComplex_surjective n (e.symm (c⁻¹ • u))
    refine ⟨a, ?_⟩
    change c • e (planeComplex n a) = u
    rw [ha, e.apply_symm_apply, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hQuarter (a : PhaseSpace n) : coords (quarter a) = Complex.I • coords a := by
    change (c : ℂ) • e (planeComplex n (quarter a)) = Complex.I • ((c : ℂ) • e (planeComplex n a))
    rw [planeComplex_quarter, map_smul, smul_comm]
  have hRe (a b : PhaseSpace n) : 2 * (⟪coords a, coords b⟫_ℂ).re = ⟪a, b⟫_ℝ := by
    change 2 * (⟪(c : ℂ) • e (planeComplex n a), (c : ℂ) • e (planeComplex n b)⟫_ℂ).re = _
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, e.inner_map_map,
      ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, planeComplex_inner_re,
      ← mul_assoc, hcSq, one_mul]
  let first : K →ₗ[ℂ] E := P.subtype.comp ((LinearMap.fst ℂ P P).comp unpack.toLinearMap)
  let second : K →ₗ[ℂ] E := P.subtype.comp ((LinearMap.snd ℂ P P).comp unpack.toLinearMap)
  let f := (first.restrictScalars ℝ).comp coords
  let g := (second.restrictScalars ℝ).comp coords
  refine ⟨f, g, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    exact ⟨(coords a).fst.property, (coords a).snd.property⟩
  · intro u hu v hv
    obtain ⟨a, ha⟩ := hSurj (WithLp.toLp 2 (⟨u, hu⟩, ⟨v, hv⟩))
    refine ⟨a, ?_, ?_⟩
    · change first (coords a) = u
      rw [ha]
      rfl
    · change second (coords a) = v
      rw [ha]
      rfl
  · intro a
    change first (coords (quarter a)) = Complex.I • first (coords a) ∧
      second (coords (quarter a)) = Complex.I • second (coords a)
    rw [hQuarter, map_smul, map_smul]
    exact ⟨rfl, rfl⟩
  · intro a
    have h := hRe a a
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re,
      real_inner_self_eq_norm_sq, WithLp.prod_norm_sq_eq_of_L2] at h
    exact h
  · intro a b
    have h := hRe (quarter a) b
    rw [hQuarter, inner_smul_left, Complex.conj_I, neg_mul, Complex.neg_re,
      Complex.I_mul_re, neg_neg, WithLp.prod_inner_apply, Complex.add_im] at h
    exact h

end QG.Scalar.Measurements.Stations
