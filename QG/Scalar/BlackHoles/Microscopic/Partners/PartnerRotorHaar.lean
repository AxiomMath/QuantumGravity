import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAngularNonvanishing
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingSpinCover

/-! Haar orthogonality for the literal spherical coefficients of the angular partner. -/

noncomputable section

open Filter MeasureTheory Matrix MvPolynomial QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw QG.Canonical QG.Scalar.Barriers QG.Scalar.Laboratory
open QG.Scalar.Binding QG.Scalar.Binding.MovingSpin QG.Scalar.Binding.MovingSpinOrthogonality
open scoped Classical BigOperators ComplexConjugate ComplexOrder ENNReal

namespace QG.Scalar.Microscopic

open private angularCanonical_span from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAngularRotation
open private partnerPlanarPower partnerPlanarPower_homogeneous partnerPlanarPower_harmonic
  partnerPolynomial_expansion from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAngularNonvanishing
open private partnerSpinFrame_mul partnerSpatial_mul from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAngularAssembly

private theorem partnerSpinFrame_closed : IsClosed {g : Mat3 | spinFrame g} :=
  (isClosed_eq (continuous_id.matrix_transpose.mul continuous_id) continuous_const).inter
    (isClosed_eq continuous_id.matrix_det continuous_const)

private def partnerRotationAmbient (H : Harmonics) (l : ℕ) (g : Mat3)
    (i j : Fin (2*l+1)) : ℝ :=
  ∫ n : Angle, H.Y l i (WithLp.toLp 2 (g *ᵥ n.val.ofLp)) * H.Y l j n.val ∂solid

private theorem partnerRotationAmbient_read (H : Harmonics) (l : ℕ) {g : Mat3}
    (hg : spinFrame g) (i j : Fin (2*l+1)) :
    partnerRotationAmbient H l g i j =
      partnerAngularRotation H l (partnerAngularSpatial g hg.1) i j := rfl

private theorem partnerRotationAmbient_continuous (H : Harmonics) (l : ℕ) (i j : Fin (2*l+1)) :
    Continuous (fun g => partnerRotationAmbient H l g i j) := by
  have hm : Continuous (fun x : Mat3 × Angle => WithLp.toLp 2 (x.1 *ᵥ x.2.val.ofLp)) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Axis => ℝ)).comp
    apply continuous_pi
    intro r
    change Continuous (fun x : Mat3 × Angle => ∑ k, x.1 r k * x.2.val k)
    exact continuous_finsetSum _ fun k _ => (continuous_fst.matrix_elem r k).mul
      ((EuclideanSpace.proj k).continuous.comp (continuous_subtype_val.comp continuous_snd))
  have h : Continuous (fun x : Mat3 × Angle =>
      H.Y l i (WithLp.toLp 2 (x.1 *ᵥ x.2.val.ofLp)) * H.Y l j x.2.val) :=
    ((H.smooth l i 0).continuous.comp hm).mul
      ((H.smooth l j 0).continuous.comp (continuous_subtype_val.comp continuous_snd))
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
  let : FirstCountableTopology Mat3 := inferInstanceAs (FirstCountableTopology (Axis → Axis → ℝ))
  let : LocallyCompactSpace Mat3 := inferInstanceAs (LocallyCompactSpace (Axis → Axis → ℝ))
  simpa only [Measure.restrict_univ, partnerRotationAmbient] using
    (continuous_parametric_integral_of_continuous (μ := solid) (s := Set.univ) h isCompact_univ)

private theorem partnerAngularRotation_norm_le_one (H : Harmonics) (l : ℕ)
    (e : Space3 ≃ₗᵢ[ℝ] Space3) (i j : Fin (2*l+1)) :
    ‖partnerAngularRotation H l e i j‖ ≤ 1 := by
  let A := partnerAngularRotation H l e
  have hsum : ∑ k, (A k j)^2 = 1 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, pow_two] using
      congrArg (fun M : Matrix (Fin (2*l+1)) (Fin (2*l+1)) ℝ => M j j)
        (partnerAngularRotation_transpose_mul H l e)
  have hi := Finset.single_le_sum (f := fun k => (A k j)^2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  rw [hsum] at hi
  change ‖A i j‖ ≤ 1
  rw [Real.norm_eq_abs]
  exact abs_le.mpr (by constructor <;> nlinarith)

theorem partnerRotorRead_measurable {s : IdleLaw.Setting} (H : Harmonics) (a : PartnerSpinIndex s) :
    Measurable (partnerRotorRead H a) := by
  have he : partnerRotorRead H a =
      Set.indicator {g : Mat3 | spinFrame g} (fun g =>
        Real.sqrt (2*a.1.val+1 : ℝ) * partnerRotationAmbient H a.1.val g a.2.2 a.2.1) := by
    funext g
    by_cases hg : spinFrame g <;> simp [partnerRotorRead, hg, partnerRotationAmbient_read]
  rw [he]
  exact (measurable_const.mul (partnerRotationAmbient_continuous H _ _ _).measurable).indicator
    partnerSpinFrame_closed.measurableSet

theorem partnerRotorRead_memLp {s : IdleLaw.Setting} {μ : Measure Mat3} [IsFiniteMeasure μ]
    (H : Harmonics) (a : PartnerSpinIndex s) :
    MemLp (fun g => (partnerRotorRead H a g : ℂ)) 2 μ := by
  apply MemLp.mono_exponent (q := ∞) _ le_top
  apply memLp_top_of_bound
    (Complex.continuous_ofReal.measurable.comp (partnerRotorRead_measurable H a)).aestronglyMeasurable
    (Real.sqrt (2*a.1.val+1 : ℝ))
  filter_upwards with g
  change ‖(partnerRotorRead H a g : ℂ)‖ ≤ _
  by_cases hg : spinFrame g
  · rw [Complex.norm_real, partnerRotorRead, dite_eq_left hg, norm_mul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _)
      (partnerAngularRotation_norm_le_one H _ _ _ _)
  · simp [partnerRotorRead, hg, Real.sqrt_nonneg]

private theorem partnerOpticalPolynomial_exists (H : Harmonics) (l : ℕ) (i : Fin (2*l+1)) :
    ∃ P : CartesianPolynomial, P.IsHomogeneous l ∧ polynomialFunction P = H.Y l i := by
  obtain ⟨a,ha⟩ := angularCanonical_span (H.smooth l i 2) (H.harmonic l i) (H.homogeneous l i)
  refine ⟨∑ j, a j • (normalizedHarmonicPolynomial l j).val.val, ?_, ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun j _ => ?_
    rw [smul_eq_C_mul]
    exact ((normalizedHarmonicPolynomial l j).val.property :
      (normalizedHarmonicPolynomial l j).val.val.IsHomogeneous l).C_mul _
  · funext p
    rw [ha]
    change (MvPolynomial.eval (fun i => p i)) _ = _
    simp only [map_sum, smul_eval]
    rfl

private def partnerOpticalPolynomial (H : Harmonics) (l : ℕ) (i : Fin (2*l+1)) :
    CartesianPolynomial :=
  Classical.choose (partnerOpticalPolynomial_exists H l i)

private theorem partnerOpticalPolynomial_read (H : Harmonics) (l : ℕ) (i : Fin (2*l+1)) :
    polynomialFunction (partnerOpticalPolynomial H l i) = H.Y l i :=
  (Classical.choose_spec (partnerOpticalPolynomial_exists H l i)).2


private def partnerFrameVariable (g : Mat3) (i : Axis) : CartesianPolynomial :=
  ∑ j : Axis, C (g i j) * MvPolynomial.X j

private def partnerFrameVector (g : Mat3) (z : Axis → ℂ) : Axis → ℂ :=
  fun i => ∑ j : Axis, (g i j : ℂ) * z j

private def partnerComplexEvaluation (z : Axis → ℂ) : CartesianPolynomial →+* ℂ :=
  MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) z

private theorem partnerComplex_algebraMap (x : ℝ) : algebraMap ℝ ℂ x = (x : ℂ) := rfl

private theorem partnerComplexEvaluation_rotate (z : Axis → ℂ) (g : Mat3)
    (P : CartesianPolynomial) :
    partnerComplexEvaluation z (bind₁ (partnerFrameVariable g) P) =
      partnerComplexEvaluation (partnerFrameVector g z) P := by
  rw [partnerComplexEvaluation, eval₂Hom_bind₁]
  have he (i : Axis) : eval₂Hom (algebraMap ℝ ℂ) z (partnerFrameVariable g i) =
      partnerFrameVector g z i := by
    simp [partnerFrameVariable, partnerFrameVector, partnerComplex_algebraMap]
  simp only [he, partnerComplexEvaluation]

private theorem partnerOpticalPolynomial_rotate (H : Harmonics) (l : ℕ) {g : Mat3}
    (hg : spinFrame g) (i : Fin (2*l+1)) :
    bind₁ (partnerFrameVariable g) (partnerOpticalPolynomial H l i) =
      ∑ j, C (partnerAngularRotation H l (partnerAngularSpatial g hg.1) i j) *
        partnerOpticalPolynomial H l j := by
  apply polynomialFunction_injective
  funext p
  change (MvPolynomial.eval₂Hom (RingHom.id ℝ) (fun j => p j)) (_) =
    (MvPolynomial.eval₂Hom (RingHom.id ℝ) (fun j => p j)) (_)
  rw [eval₂Hom_bind₁]
  have hp (r : Axis) :
      eval₂Hom (RingHom.id ℝ) (fun j => p j) (partnerFrameVariable g r) =
        partnerAngularSpatial g hg.1 p r := by
    simp [partnerFrameVariable, partnerAngularSpatial_apply, Matrix.mulVec, dotProduct]
  simp only [hp, map_sum, map_mul, eval₂Hom_C, RingHom.id_apply]
  change polynomialFunction (partnerOpticalPolynomial H l i) (partnerAngularSpatial g hg.1 p) =
    ∑ j, partnerAngularRotation H l (partnerAngularSpatial g hg.1) i j *
      polynomialFunction (partnerOpticalPolynomial H l j) p
  simp only [partnerOpticalPolynomial_read]
  exact partnerAngularRotation_read H l _ i p

private theorem partnerOpticalPolynomial_complex_rotate (H : Harmonics) (l : ℕ) {g : Mat3}
    (hg : spinFrame g) (i : Fin (2*l+1)) (z : Axis → ℂ) :
    partnerComplexEvaluation (partnerFrameVector g z) (partnerOpticalPolynomial H l i) =
      ∑ j, (partnerAngularRotation H l (partnerAngularSpatial g hg.1) i j : ℂ) *
        partnerComplexEvaluation z (partnerOpticalPolynomial H l j) := by
  rw [← partnerComplexEvaluation_rotate, partnerOpticalPolynomial_rotate H l hg]
  simp only [map_mul, map_sum, partnerComplexEvaluation, eval₂Hom_C, partnerComplex_algebraMap]

private theorem partnerPlanarPower_complex_read (l : ℕ) (z : Axis → ℂ) :
    partnerComplexEvaluation z (partnerPlanarPower l).1 -
      Complex.I * partnerComplexEvaluation z (partnerPlanarPower l).2 =
        (z 0 - Complex.I * z 1)^l := by
  induction l with
  | zero => simp [partnerPlanarPower]
  | succ l ih =>
    rw [pow_succ', ← ih]
    simp only [partnerPlanarPower, map_sub, map_mul, map_add]
    have hX (i : Axis) : partnerComplexEvaluation z (MvPolynomial.X i) = z i := eval₂Hom_X' _ _ _
    simp only [hX]
    linear_combination
      -(z 1 * partnerComplexEvaluation z (partnerPlanarPower l).2) * Complex.I_sq

private theorem partnerPlanarPower_complex_span (H : Harmonics) (l : ℕ) :
    ∃ w : Fin (2*l+1) → ℂ, ∀ z : Axis → ℂ, (z 0 - Complex.I * z 1)^l =
      ∑ i, w i * partnerComplexEvaluation z (partnerOpticalPolynomial H l i) := by
  obtain ⟨hA,hB⟩ := partnerPlanarPower_homogeneous l
  obtain ⟨hLA,hLB⟩ := partnerPlanarPower_harmonic l
  obtain ⟨a,ha⟩ := partnerPolynomial_expansion H hA hLA
  obtain ⟨b,hb⟩ := partnerPolynomial_expansion H hB hLB
  have hpoly (P : CartesianPolynomial) (c : Fin (2*l+1) → ℝ)
      (hc : ∀ p, polynomialFunction P p = ∑ i, c i * H.Y l i p) :
      P = ∑ i, C (c i) * partnerOpticalPolynomial H l i := by
    apply polynomialFunction_injective
    funext p
    change polynomialFunction P p = MvPolynomial.eval (fun i => p i) _
    simp only [map_sum, map_mul, eval_C]
    change polynomialFunction P p = ∑ i, c i * polynomialFunction (partnerOpticalPolynomial H l i) p
    simpa only [partnerOpticalPolynomial_read] using hc p
  refine ⟨fun i => (a i : ℂ) - Complex.I * (b i : ℂ), fun z => ?_⟩
  rw [← partnerPlanarPower_complex_read, hpoly _ a ha, hpoly _ b hb]
  simp only [map_sum, map_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [partnerComplexEvaluation, eval₂Hom_C, partnerComplex_algebraMap]
    ring


open private rotationMatrix from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingSpinCover
open private magnetic scale zeros sum_left_basis sum_right_basis from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingSpin
open private extreme_word action_mul action_unitary continuous_action
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingSpinOrthogonality

private theorem partnerSpinFrame_cover (g : VacancySO3) : spinFrame g.val :=
  ⟨(Matrix.mem_orthogonalGroup_iff' Axis ℝ).mp g.property.1, g.property.2⟩

private def partnerCoverRotation (H : Harmonics) (l : ℕ) (g : SU2) :
    Matrix (Weight (2*l)) (Weight (2*l)) ℂ :=
  (partnerAngularRotation H l
    (partnerAngularSpatial (MovingSpinCover.cover g).val
      (partnerSpinFrame_cover (MovingSpinCover.cover g)).1)).map Complex.ofReal

private theorem partnerCoverRotation_continuous (H : Harmonics) (l : ℕ) :
    Continuous (partnerCoverRotation H l) := by
  apply continuous_matrix
  intro i j
  change Continuous (fun g : SU2 =>
    (partnerRotationAmbient H l (MovingSpinCover.cover g).val i j : ℂ))
  exact Complex.continuous_ofReal.comp
    ((partnerRotationAmbient_continuous H l i j).comp
      (continuous_subtype_val.comp MovingSpinCover.continuous_cover))

private theorem partnerCoverRotation_mul (H : Harmonics) (l : ℕ) (g h : SU2) :
    partnerCoverRotation H l (g*h) = partnerCoverRotation H l g * partnerCoverRotation H l h := by
  unfold partnerCoverRotation
  simp only [map_mul]
  change (partnerAngularRotation H l (partnerAngularSpatial
    ((MovingSpinCover.cover g).val * (MovingSpinCover.cover h).val)
    (partnerSpinFrame_mul (partnerSpinFrame_cover (MovingSpinCover.cover g))
      (partnerSpinFrame_cover (MovingSpinCover.cover h))).1)).map Complex.ofReal = _
  rw [partnerSpatial_mul (partnerSpinFrame_cover _) (partnerSpinFrame_cover _),
    partnerAngularRotation_trans]
  exact Matrix.map_mul (f := Complex.ofRealHom)

private theorem partnerCoverRotation_unitary (H : Harmonics) (l : ℕ) (g : SU2) :
    (partnerCoverRotation H l g)ᴴ * partnerCoverRotation H l g = 1 := by
  let R := partnerAngularRotation H l
    (partnerAngularSpatial (MovingSpinCover.cover g).val
      (partnerSpinFrame_cover (MovingSpinCover.cover g)).1)
  have h : (R.map Complex.ofReal)ᴴ = Rᵀ.map Complex.ofReal := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  change (R.map Complex.ofReal)ᴴ * R.map Complex.ofReal = 1
  rw [h]
  change (Rᵀ.map Complex.ofRealHom) * (R.map Complex.ofRealHom) = _
  rw [← Matrix.map_mul, partnerAngularRotation_transpose_mul]
  exact Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)

private def partnerNullPoint : Axis → ℂ := ![1/2, Complex.I/2, 0]

private theorem partnerCover_null_read (g : SU2) :
    partnerFrameVector (MovingSpinCover.cover g).val partnerNullPoint 0 -
        Complex.I * partnerFrameVector (MovingSpinCover.cover g).val partnerNullPoint 1 =
      g.val 0 0 ^ 2 := by
  change partnerFrameVector
      (rotationMatrix (g.val 0 0).re (g.val 0 0).im (g.val 0 1).re (g.val 0 1).im)
      partnerNullPoint 0 - Complex.I * partnerFrameVector
      (rotationMatrix (g.val 0 0).re (g.val 0 0).im (g.val 0 1).re (g.val 0 1).im)
      partnerNullPoint 1 = _
  apply Complex.ext <;>
    simp [partnerFrameVector, partnerNullPoint, Fin.sum_univ_three, rotationMatrix,
      Complex.mul_re, Complex.mul_im, pow_two] <;> ring

private theorem partnerSpin_extreme_entry (d : ℕ) (g : SU2) :
    MovingSpinOrthogonality.action d g (Fin.last d) (Fin.last d) = g.val 0 0 ^ d := by
  have hm : magnetic (Fin.last d) = {fun _ => (0 : Fin 2)} := by
    ext v
    constructor
    · intro hv
      exact Finset.mem_singleton.mpr (funext (extreme_word hv))
    · intro hv
      rw [Finset.mem_singleton] at hv
      subst v
      rw [magnetic, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp [zeros]⟩
  rw [MovingSpinOrthogonality.action, symmetricPower, sum_left_basis, hm, Finset.sum_singleton,
    sum_right_basis, hm, Finset.sum_singleton]
  simp [scale, hm, wordMatrix]

private theorem partnerCover_highest_coefficient (H : Harmonics) (l : ℕ) :
    ∃ w v : Weight (2*l) → ℂ, ∀ g : SU2,
      (w ᵥ* partnerCoverRotation H l g) ⬝ᵥ v = MovingSpinOrthogonality.action (2*l) g (Fin.last (2*l)) (Fin.last (2*l)) := by
  obtain ⟨w,hw⟩ := partnerPlanarPower_complex_span H l
  let v (i : Weight (2*l)) :=
    partnerComplexEvaluation partnerNullPoint (partnerOpticalPolynomial H l i)
  refine ⟨w, v, fun g => ?_⟩
  let G := MovingSpinCover.cover g
  let z := partnerFrameVector G.val partnerNullPoint
  have he := hw z
  simp_rw [show ∀ i, partnerComplexEvaluation z (partnerOpticalPolynomial H l i) =
      ∑ j, partnerCoverRotation H l g i j * v j from
    fun i => partnerOpticalPolynomial_complex_rotate H l (partnerSpinFrame_cover G) i partnerNullPoint] at he
  have hz : z 0 - Complex.I * z 1 = g.val 0 0 ^ 2 := partnerCover_null_read g
  rw [hz, ← pow_mul] at he
  change g.val 0 0 ^ (2*l) = w ⬝ᵥ (partnerCoverRotation H l g *ᵥ v) at he
  rw [Matrix.dotProduct_mulVec] at he
  rw [← he, partnerSpin_extreme_entry]

open private vacancySO3_univ from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameHaar

private theorem partnerVacancySO3_embedding :
    MeasurableEmbedding (Subtype.val : VacancySO3 → Mat3) := by
  have he : (VacancySO3 : Set Mat3) = {g : Mat3 | spinFrame g} := by
    ext g
    change g ∈ Matrix.specialOrthogonalGroup Axis ℝ ↔ spinFrame g
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
    rfl
  exact MeasurableEmbedding.subtype_coe (he.symm ▸ partnerSpinFrame_closed.measurableSet)

/-- The original uniform frame measure is exactly the ambient pushforward
of normalized Haar measure on the proper frame group. -/
theorem partnerUniformFrames_eq_map {μ : Measure Mat3} (hμ : uniformFrames μ) :
    μ = Measure.map (Subtype.val : VacancySO3 → Mat3) vacancySO3Haar := by
  let f : VacancySO3 → Mat3 := Subtype.val
  let ν := μ.comap f
  have hf : MeasurableEmbedding f := partnerVacancySO3_embedding
  let := hμ.1
  have hmap : Measure.map f ν = μ := by
    rw [hf.map_comap, Measure.restrict_eq_self_of_ae_mem]
    filter_upwards [hμ.2.1] with g hg
    exact ⟨⟨g, Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨(Matrix.mem_orthogonalGroup_iff' Axis ℝ).mpr hg.1, hg.2⟩⟩, rfl⟩
  have hn : ν Set.univ = 1 := by
    rw [← show Measure.map f ν Set.univ = ν Set.univ by simp [Measure.map_apply hf.measurable],
      hmap, measure_univ]
  let : IsProbabilityMeasure ν := ⟨hn⟩
  let : Measure.IsMulLeftInvariant ν := by
    constructor
    intro g
    apply hf.map_injective
    rw [Measure.map_map hf.measurable (measurable_const_mul g)]
    change Measure.map ((g.val * ·) ∘ f) ν = _
    rw [← Measure.map_map (measurable_const_mul g.val) hf.measurable, hmap]
    exact hμ.2.2 g.val (partnerSpinFrame_cover g)
  have he := Measure.haarMeasure_unique ν vacancySO3_univ
  change ν = ν Set.univ • vacancySO3Haar at he
  rw [hn, one_smul] at he
  rw [← he, hmap]


open private integrateEntries integrateEntries_mul_left integrateEntries_mul_right
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingSpinOrthogonality

private theorem partnerCover_average_intertwines {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq b] (R : SU2 → Matrix a a ℂ) (S : SU2 → Matrix b b ℂ)
    (hR : Continuous R) (hS : Continuous S)
    (hmR : ∀ g h, R (g*h) = R g * R h) (hmS : ∀ g h, S (g*h) = S g * S h)
    (huS : ∀ g, (S g)ᴴ * S g = 1) (X : Matrix a b ℂ) (h : SU2) :
    let Z := integrateEntries (fun g => (R g * X) * (S g)ᴴ)
    R h * Z = Z * S h := by
  let F (g : SU2) := (R g * X) * (S g)ᴴ
  let Z := integrateEntries F
  have hF : Continuous F :=
    (hR.matrix_mul continuous_const).matrix_mul hS.matrix_conjTranspose
  have he : R h * Z * (S h)ᴴ = Z := by
    dsimp only [Z]
    rw [← integrateEntries_mul_left _ _ hF,
      ← integrateEntries_mul_right _ _ (continuous_const.matrix_mul hF)]
    ext i j
    have heq (g : SU2) : R h * F g * (S h)ᴴ = F (h*g) := by
      simp only [F, hmR, hmS, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp only [integrateEntries, heq]
    exact integral_mul_left_eq_self (fun g => F g i j) h
  change R h * Z = _
  calc
    _ = (R h * Z * (S h)ᴴ) * S h := by rw [Matrix.mul_assoc, huS, Matrix.mul_one]
    _ = _ := by rw [he]

private theorem partnerCover_intertwiner (H : Harmonics) (l : ℕ) :
    ∃ T U : Matrix (Weight (2*l)) (Weight (2*l)) ℂ,
      T * U = 1 ∧ U * T = 1 ∧ ∀ g, partnerCoverRotation H l g * T = T * MovingSpinOrthogonality.action (2*l) g := by
  obtain ⟨w,v,hv⟩ := partnerCover_highest_coefficient H l
  let R := partnerCoverRotation H l
  let S := MovingSpinOrthogonality.action (2*l)
  let e := Fin.last (2*l)
  let X : Matrix (Weight (2*l)) (Weight (2*l)) ℂ :=
    fun i j => if j = e then v i else 0
  let T := integrateEntries (fun g => (R g * X) * (S g)ᴴ)
  have hT (g) : R g * T = T * S g :=
    partnerCover_average_intertwines R S (partnerCoverRotation_continuous H l)
      (continuous_action _) (partnerCoverRotation_mul H l) (action_mul _)
      (action_unitary _) X g
  have hentry (i) :
      T i e = ∫ g : SU2, (R g *ᵥ v) i * star (S g e e) ∂haar := by
    have hX (g : SU2) (j) : (R g * X) i j = if j = e then (R g *ᵥ v) i else 0 := by
      rw [Matrix.mul_apply]
      by_cases hj : j = e <;> simp [Matrix.mulVec, dotProduct, X, hj]
    simp only [T, integrateEntries, Matrix.mul_apply (M := R _ * X),
      hX, Matrix.conjTranspose_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have hnorm : (∑ i, w i * T i e) = (1 : ℂ) / (2*l+1 : ℂ) := by
    have hint (i : Weight (2*l)) :
        Integrable (fun g : SU2 => w i * ((R g *ᵥ v) i * star (S g e e))) haar := by
      have h : Continuous (fun g : SU2 => w i * ((R g *ᵥ v) i * star (S g e e))) := by
        apply continuous_const.mul
        exact (continuous_finsetSum _ fun j _ =>
          ((partnerCoverRotation_continuous H l).matrix_elem i j).mul continuous_const).mul
          (((continuous_action (2*l)).matrix_elem e e).star)
      exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      _ = ∑ i, ∫ g : SU2, w i * ((R g *ᵥ v) i * star (S g e e)) ∂haar := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hentry, integral_const_mul]
      _ = ∫ g : SU2, ∑ i, w i * ((R g *ᵥ v) i * star (S g e e)) ∂haar :=
        (integral_finsetSum Finset.univ (fun i _ => hint i)).symm
      _ = _ := by
        have heq (g : SU2) :
            (∑ i, w i * ((R g *ᵥ v) i * star (S g e e))) =
              S g e e * star (S g e e) := by
          simp_rw [← mul_assoc, ← Finset.sum_mul]
          have h := hv g
          rw [← Matrix.dotProduct_mulVec] at h
          exact congrArg (· * star (S g e e)) h
        simp only [heq]
        simpa [S] using haar_equal l e e e e

  have hn : T ≠ 0 := by
    intro he
    rw [he] at hnorm
    have hh : (2*(l : ℂ)+1) ≠ 0 := by exact_mod_cast (show 2*l+1 ≠ 0 by omega)
    exact (one_div_ne_zero hh) (by simpa using hnorm.symm)
  have hdual (g : SU2) : S g * Tᴴ = Tᴴ * R g := by
    have h := congrArg (fun M : Matrix (Weight (2*l)) (Weight (2*l)) ℂ => Mᴴ) (hT g)
    simp only [Matrix.conjTranspose_mul] at h
    calc
      _ = S g * (Tᴴ * (R g)ᴴ) * R g := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, partnerCoverRotation_unitary, Matrix.mul_one]
      _ = _ := by
        rw [h, ← Matrix.mul_assoc (S g), mul_eq_one_comm.mp (action_unitary _ g), Matrix.one_mul]
  obtain ⟨c,hc⟩ := scalar_commutant (2*l) (Tᴴ*T) (fun g => by
    change S g * (Tᴴ*T) = (Tᴴ*T) * S g
    rw [← Matrix.mul_assoc, hdual, Matrix.mul_assoc, hT, ← Matrix.mul_assoc])
  have hcn : c ≠ 0 := by
    intro h
    apply hn
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    simpa [h] using hc
  let U := c⁻¹ • Tᴴ
  have hUT : U * T = 1 := by
    rw [show U = c⁻¹ • Tᴴ from rfl, smul_mul_assoc, hc, smul_smul, inv_mul_cancel₀ hcn, one_smul]
  exact ⟨T,U,mul_eq_one_comm.mp hUT,hUT,hT⟩


private theorem partnerCover_transport {H : Harmonics} {l k : ℕ}
    {Tl Ul : Matrix (Weight (2*l)) (Weight (2*l)) ℂ}
    {Tk : Matrix (Weight (2*k)) (Weight (2*k)) ℂ}
    (hl : Tl * Ul = 1) (hl' : Ul * Tl = 1)
    (hTl : ∀ g, partnerCoverRotation H l g * Tl = Tl * MovingSpinOrthogonality.action (2*l) g)
    (hTk : ∀ g, partnerCoverRotation H k g * Tk = Tk * MovingSpinOrthogonality.action (2*k) g)
    {X : Matrix (Weight (2*l)) (Weight (2*k)) ℂ}
    (hX : ∀ g, partnerCoverRotation H l g * X = X * partnerCoverRotation H k g) (g : SU2) :
    MovingSpinOrthogonality.action (2*l) g * (Ul * X * Tk) = (Ul * X * Tk) * MovingSpinOrthogonality.action (2*k) g := by
  let R := partnerCoverRotation H l g
  let S := MovingSpinOrthogonality.action (2*l) g
  have hU : S * Ul = Ul * R := by
    calc
      _ = Ul * (Tl * S) * Ul := by rw [← Matrix.mul_assoc Ul, hl', Matrix.one_mul]
      _ = Ul * (R * Tl) * Ul := by rw [hTl g]
      _ = _ := by simp only [Matrix.mul_assoc, hl, Matrix.mul_one]
  change S * (Ul * X * Tk) = _
  calc
    _ = (S * Ul) * X * Tk := by simp only [Matrix.mul_assoc]
    _ = Ul * (R * X) * Tk := by rw [hU, Matrix.mul_assoc Ul]
    _ = Ul * X * (partnerCoverRotation H k g * Tk) := by rw [hX g]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [hTk g, Matrix.mul_assoc]

private theorem partnerCover_scalar_commutant (H : Harmonics) (l : ℕ)
    (X : Matrix (Weight (2*l)) (Weight (2*l)) ℂ)
    (hX : ∀ g, partnerCoverRotation H l g * X = X * partnerCoverRotation H l g) :
    ∃ c : ℂ, X = c • 1 := by
  obtain ⟨T,U,hTU,hUT,hT⟩ := partnerCover_intertwiner H l
  obtain ⟨c,hc⟩ := scalar_commutant (2*l) (U * X * T)
    (partnerCover_transport hTU hUT hT hT hX)
  refine ⟨c, ?_⟩
  calc
    _ = T * (U * X * T) * U := by
      rw [← Matrix.mul_assoc T, ← Matrix.mul_assoc T U, hTU, Matrix.one_mul, Matrix.mul_assoc,
        hTU, Matrix.mul_one]
    _ = _ := by rw [hc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hTU]

private theorem partnerCover_no_intertwiner (H : Harmonics) {l k : ℕ} (hlk : l ≠ k)
    (X : Matrix (Weight (2*l)) (Weight (2*k)) ℂ)
    (hX : ∀ g, partnerCoverRotation H l g * X = X * partnerCoverRotation H k g) :
    X = 0 := by
  obtain ⟨Tl,Ul,hl,hl',hTl⟩ := partnerCover_intertwiner H l
  obtain ⟨Tk,Uk,hk,_,hTk⟩ := partnerCover_intertwiner H k
  have he := intertwiner_eq_zero (show 2*l ≠ 2*k by omega) (Ul * X * Tk)
    (partnerCover_transport hl hl' hTl hTk hX)
  calc
    _ = Tl * (Ul * X * Tk) * Uk := by
      rw [← Matrix.mul_assoc Tl, ← Matrix.mul_assoc Tl Ul, hl, Matrix.one_mul, Matrix.mul_assoc,
        hk, Matrix.mul_one]
    _ = _ := by rw [he, Matrix.mul_zero, Matrix.zero_mul]

private def partnerCoverAverage (H : Harmonics) {l k : ℕ}
    (X : Matrix (Weight (2*l)) (Weight (2*k)) ℂ) :
    Matrix (Weight (2*l)) (Weight (2*k)) ℂ :=
  integrateEntries (fun g => (partnerCoverRotation H l g * X) * (partnerCoverRotation H k g)ᴴ)

private theorem partnerCoverAverage_intertwines (H : Harmonics) {l k : ℕ}
    (X : Matrix (Weight (2*l)) (Weight (2*k)) ℂ) (g : SU2) :
    partnerCoverRotation H l g * partnerCoverAverage H X =
      partnerCoverAverage H X * partnerCoverRotation H k g :=
  partnerCover_average_intertwines _ _ (partnerCoverRotation_continuous H l)
    (partnerCoverRotation_continuous H k) (partnerCoverRotation_mul H l)
    (partnerCoverRotation_mul H k) (partnerCoverRotation_unitary H k) X g

private theorem partnerCoverAverage_same (H : Harmonics) (l : ℕ)
    (X : Matrix (Weight (2*l)) (Weight (2*l)) ℂ) :
    partnerCoverAverage H X = (X.trace / (2*l+1 : ℂ)) • 1 := by
  let F (g : SU2) := (partnerCoverRotation H l g * X) * (partnerCoverRotation H l g)ᴴ
  have hF : Continuous F := ((partnerCoverRotation_continuous H l).matrix_mul
    continuous_const).matrix_mul (partnerCoverRotation_continuous H l).matrix_conjTranspose
  have htrace : (partnerCoverAverage H X).trace = X.trace := by
    change (∑ i, ∫ g, F g i i ∂haar) = _
    rw [← integral_finsetSum Finset.univ (fun i _ =>
      ((hF.matrix_elem i i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))]
    have h (g) : (F g).trace = X.trace := by
      rw [show F g = _ from rfl, Matrix.trace_mul_cycle, partnerCoverRotation_unitary, Matrix.one_mul]
    change (∫ g, (F g).trace ∂haar) = _
    simp only [h, integral_const, probReal_univ, one_smul]
  obtain ⟨c,hc⟩ := partnerCover_scalar_commutant H l _ (partnerCoverAverage_intertwines H X)
  have he := congrArg Matrix.trace hc
  rw [htrace, Matrix.trace_smul, Matrix.trace_one] at he
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, smul_eq_mul] at he
  have hn : (2*(l : ℂ)+1) ≠ 0 := by exact_mod_cast (show 2*l+1 ≠ 0 by omega)
  rw [hc, (div_eq_iff hn).2 he]

private theorem partnerCoverAverage_distinct (H : Harmonics) {l k : ℕ} (hlk : l ≠ k)
    (X : Matrix (Weight (2*l)) (Weight (2*k)) ℂ) :
    partnerCoverAverage H X = 0 :=
  partnerCover_no_intertwiner H hlk _ (partnerCoverAverage_intertwines H X)

private theorem partnerCoverAverage_entry (H : Harmonics) {l k : ℕ}
    (i j : Weight (2*l)) (a b : Weight (2*k)) :
    partnerCoverAverage H (Matrix.single j b (1 : ℂ)) i a =
      ∫ g : SU2, partnerCoverRotation H l g i j * star (partnerCoverRotation H k g a b) ∂haar := by
  let R := partnerCoverRotation H l
  let S := partnerCoverRotation H k
  have hp (g : SU2) (r : Weight (2*k)) : (R g * Matrix.single j b (1 : ℂ)) i r =
      if r = b then R g i j else 0 := by
    by_cases h : r = b
    · subst r
      simp
    · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h, ite_eq_right h]
  change (∫ g : SU2, ((R g * Matrix.single j b (1 : ℂ)) * (S g)ᴴ) i a ∂haar) = _
  simp only [Matrix.mul_apply (M := _ * _), hp, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Matrix.conjTranspose_apply, R, S]

private theorem partnerCover_gram_same (H : Harmonics) (l : ℕ) (i j a b : Weight (2*l)) :
    (∫ g : SU2, partnerCoverRotation H l g i j * star (partnerCoverRotation H l g a b) ∂haar) =
      if i = a ∧ j = b then (1 : ℂ) / (2*l+1 : ℂ) else 0 := by
  rw [← partnerCoverAverage_entry, partnerCoverAverage_same]
  by_cases hj : j = b
  · subst b
    simp [Matrix.trace_single_eq_same, Matrix.one_apply]
  · simp [Matrix.trace_single_eq_of_ne j b (1 : ℂ) hj, hj]

private theorem partnerCover_gram_distinct (H : Harmonics) {l k : ℕ} (hlk : l ≠ k)
    (i j : Weight (2*l)) (a b : Weight (2*k)) :
    (∫ g : SU2, partnerCoverRotation H l g i j * star (partnerCoverRotation H k g a b) ∂haar) = 0 := by
  rw [← partnerCoverAverage_entry, partnerCoverAverage_distinct H hlk]
  rfl

private theorem partnerRotorRead_cover {s : IdleLaw.Setting} (H : Harmonics) (a : PartnerSpinIndex s)
    (g : SU2) :
    (partnerRotorRead H a (MovingSpinCover.cover g).val : ℂ) =
      (Real.sqrt (2*a.1.val+1 : ℝ) : ℂ) * partnerCoverRotation H a.1.val g a.2.2 a.2.1 := by
  rw [partnerRotorRead, dite_eq_left (partnerSpinFrame_cover (MovingSpinCover.cover g)),
    Complex.ofReal_mul]
  rfl

private theorem partnerCoverRotation_star (H : Harmonics) (l : ℕ) (g : SU2) (i j : Weight (2*l)) :
    star (partnerCoverRotation H l g i j) = partnerCoverRotation H l g i j := by
  simp [partnerCoverRotation]

private theorem partnerRotorRead_cover_gram {s : IdleLaw.Setting}
    (H : Harmonics) (a b : PartnerSpinIndex s) :
    (∫ g : SU2, (partnerRotorRead H a (MovingSpinCover.cover g).val : ℂ) *
      (partnerRotorRead H b (MovingSpinCover.cover g).val : ℂ) ∂haar) =
      if a = b then 1 else 0 := by
  let c (J : PartnerSpin s) : ℂ := (Real.sqrt (2*J.val+1 : ℝ) : ℂ)
  have he (g : SU2) :
      (c a.1 * partnerCoverRotation H a.1.val g a.2.2 a.2.1) *
        (c b.1 * partnerCoverRotation H b.1.val g b.2.2 b.2.1) =
          c a.1 * c b.1 * (partnerCoverRotation H a.1.val g a.2.2 a.2.1 *
            star (partnerCoverRotation H b.1.val g b.2.2 b.2.1)) := by
    rw [partnerCoverRotation_star]
    ring
  have hr (g : SU2) :
      (partnerRotorRead H a (MovingSpinCover.cover g).val : ℂ) *
      (partnerRotorRead H b (MovingSpinCover.cover g).val : ℂ) =
      c a.1 * c b.1 * (partnerCoverRotation H a.1.val g a.2.2 a.2.1 *
          star (partnerCoverRotation H b.1.val g b.2.2 b.2.1)) := by
    rw [partnerRotorRead_cover H a g, partnerRotorRead_cover H b g, he g]
  change (∫ g : SU2, (partnerRotorRead H a (MovingSpinCover.cover g).val : ℂ) *
    (partnerRotorRead H b (MovingSpinCover.cover g).val : ℂ) ∂haar) = _
  rw [show (fun g : SU2 => (partnerRotorRead H a (MovingSpinCover.cover g).val : ℂ) *
      (partnerRotorRead H b (MovingSpinCover.cover g).val : ℂ)) = _ from funext hr,
    integral_const_mul]
  rcases a with ⟨J,j,i⟩
  rcases b with ⟨K,b,a⟩
  by_cases hJK : J = K
  · subst K
    dsimp only
    rw [partnerCover_gram_same]
    have hc : c J * c J = (2*J.val+1 : ℂ) := by
      change (Real.sqrt (2*J.val+1 : ℝ) : ℂ) * (Real.sqrt (2*J.val+1 : ℝ) : ℂ) = _
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      push_cast
      rfl
    rw [hc]
    have hden : (2*(J.val : ℂ)+1) ≠ 0 := by
      exact_mod_cast (show 2*J.val+1 ≠ 0 by omega)
    by_cases hi : i = a <;> by_cases hj : j = b <;>
      simp [hi, hj, hden, Prod.ext_iff]
  · have hlk : J.val ≠ K.val := fun h => hJK (Fin.ext h)
    have hn : (⟨J,j,i⟩ : PartnerSpinIndex s) ≠ ⟨K,b,a⟩ :=
      fun h => hJK (congrArg Sigma.fst h)
    rw [partnerCover_gram_distinct H hlk, mul_zero, ite_eq_right hn]

/-- Exact real Gram on the original uniform frame measure, for every
degree and both magnetic labels of the literal spherical coefficients. -/
theorem partnerRotorRead_gram {s : IdleLaw.Setting} {μ : Measure Mat3} (hμ : uniformFrames μ)
    (H : Harmonics) (a b : PartnerSpinIndex s) :
    (∫ g, partnerRotorRead H a g * partnerRotorRead H b g ∂μ) = if a = b then 1 else 0 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, partnerUniformFrames_eq_map hμ, partnerVacancySO3_embedding.integral_map,
    ← MovingSpinCover.map_haar]
  have hm : Measurable (fun g : VacancySO3 =>
      ((partnerRotorRead H a g.val * partnerRotorRead H b g.val : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (((partnerRotorRead_measurable H a).mul (partnerRotorRead_measurable H b)).comp
        measurable_subtype_coe)
  rw [integral_map_of_stronglyMeasurable MovingSpinCover.continuous_cover.measurable hm.stronglyMeasurable]
  simpa only [Complex.ofReal_mul, apply_ite Complex.ofReal, Complex.ofReal_zero, Complex.ofReal_one]
    using partnerRotorRead_cover_gram H a b

end QG.Scalar.Microscopic
