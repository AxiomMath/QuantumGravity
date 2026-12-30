import QG.Scalar.Measurements.Area.Synthesis.GaussianMultiplier

/-! A unitary preserving the real configuration characters preserves
every bounded function of the corresponding Gaussian variables. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Recognition
open scoped InnerProductSpace ENNReal ComplexConjugate

namespace QG.Scalar.Measurements.Area.Synthesis

/-- The jointly measurable Gaussian coordinates from a countable family of
real white vectors, including the empty family. -/
def whiteVariables {ι : Type} (b : WhiteBasis)
    (u : ι → realFrameSpace) (y : ℕ → ℝ) (i : ι) : ℝ :=
  whiteLinear b (u i) y

theorem whiteVariables_measurable {ι : Type} (b : WhiteBasis)
    (u : ι → realFrameSpace) : Measurable (whiteVariables b u) :=
  Measurable.of_eval fun i => (Lp.stronglyMeasurable (whiteLinear b (u i))).measurable

private def whiteDensity (v : Lp ℂ 2 Gaussian.law) : Measure (ℕ → ℝ) :=
  Gaussian.law.withDensity (fun y => ENNReal.ofReal (‖v y‖ ^ 2))

private instance (v : Lp ℂ 2 Gaussian.law) : IsFiniteMeasure (whiteDensity v) := by
  constructor
  rw [whiteDensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).mp
    (sqInt (Lp.memLp v)).hasFiniteIntegral

private theorem integral_whiteDensity (v : Lp ℂ 2 Gaussian.law) (φ : (ℕ → ℝ) → ℂ) :
    (∫ y, φ y ∂whiteDensity v) = ∫ y, (‖v y‖ ^ 2 : ℝ) • φ y ∂Gaussian.law := by
  rw [whiteDensity, integral_withDensity_eq_integral_toReal_smul₀]
  · simp only [ENNReal.toReal_ofReal (sq_nonneg _)]
  · exact (((Lp.stronglyMeasurable v).measurable.norm.pow_const 2).ennreal_ofReal).aemeasurable
  · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top

variable {K : Hilbert}

private theorem inner_gaussianMultiplier (S : Sectors K) (b : WhiteBasis)
    (φ : (ℕ → ℝ) → ℂ) (hm : AEStronglyMeasurable φ Gaussian.law)
    {C : ℝ} (hC : ∀ᵐ y ∂Gaussian.law, ‖φ y‖ ≤ C) (v : K.E) :
    ⟪v, gaussianMultiplier S b φ hm hC v⟫_ℂ =
      ∫ y, φ y ∂whiteDensity (S.gaussian b v) := by
  rw [← (S.gaussian b).inner_map_map, L2.inner_def, integral_whiteDensity]
  apply integral_congr_ae
  filter_upwards [gaussianMultiplier_apply_ae S b φ hm hC v] with y hy
  rw [RCLike.inner_apply, hy, mul_assoc, Complex.mul_conj', Complex.real_smul,
    Complex.ofReal_pow, mul_comm]

private theorem gaussian_finiteCharacter {ι : Type} (S : Sectors K) (b : WhiteBasis)
    (u : ι → realFrameSpace) {n : ℕ} (j : Fin n → ι) (a : Fin n → ℝ)
    (v : K.E) :
    ∀ᵐ y ∂Gaussian.law, S.gaussian b (S.M (∑ i, a i • u (j i)) v) y =
      gaussChar a (fun i => whiteVariables b u y (j i)) * S.gaussian b v y := by
  have h (s : Finset (Fin n)) :
      ∀ᵐ y ∂Gaussian.law, S.gaussian b (S.M (∑ i ∈ s, a i • u (j i)) v) y =
        Complex.exp (-Complex.I * (∑ i ∈ s, a i * whiteVariables b u y (j i) : ℝ)) *
          S.gaussian b v y := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [S.M_zero]
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, ← S.M_add]
      filter_upwards [gaussian_configuration_mul S b (u (j i)) (a i)
        (S.M (∑ k ∈ s, a k • u (j k)) v), ih] with y hy hz
      rw [hy, hz, Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc]
      simp only [whiteVariables, Complex.ofReal_mul, mul_assoc]
  exact h Finset.univ

private theorem inner_finiteCharacter {ι : Type} (S : Sectors K) (b : WhiteBasis)
    (u : ι → realFrameSpace) {n : ℕ} (j : Fin n → ι) (a : Fin n → ℝ)
    (v : K.E) :
    ⟪v, S.M (∑ i, a i • u (j i)) v⟫_ℂ =
      ∫ y, gaussChar a (fun i => whiteVariables b u y (j i)) ∂whiteDensity (S.gaussian b v) := by
  rw [← (S.gaussian b).inner_map_map, L2.inner_def, integral_whiteDensity]
  apply integral_congr_ae
  filter_upwards [gaussian_finiteCharacter S b u j a v] with y hy
  rw [RCLike.inner_apply, hy, mul_assoc, Complex.mul_conj', Complex.real_smul,
    Complex.ofReal_pow, mul_comm]

private theorem finite_marginal_eq {ι : Type} (S : Sectors K) (b : WhiteBasis)
    (u : ι → realFrameSpace) (U : Unitary K K)
    (hU : ∀ i (t : ℝ) v, U (S.M (t • u i) v) = S.M (t • u i) (U v)) (v : K.E)
    {n : ℕ} (j : Fin n → ι) :
    let F (y : ℕ → ℝ) (i : Fin n) := whiteVariables b u y (j i)
    (whiteDensity (S.gaussian b (U v))).map F = (whiteDensity (S.gaussian b v)).map F := by
  intro F
  have hF : Measurable F :=
    Measurable.of_eval fun i => (Lp.stronglyMeasurable (whiteLinear b (u (j i)))).measurable
  have : IsFiniteMeasure ((whiteDensity (S.gaussian b (U v))).map F) :=
    Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure ((whiteDensity (S.gaussian b v)).map F) :=
    Measure.isFiniteMeasure_map _ _
  apply gaussDetermines n
  intro a
  rw [integral_map hF.aemeasurable (gaussBB a).1.aestronglyMeasurable,
    integral_map hF.aemeasurable (gaussBB a).1.aestronglyMeasurable]
  change (∫ y, gaussChar a (fun i => whiteVariables b u y (j i))
    ∂whiteDensity (S.gaussian b (U v))) = _
  rw [← inner_finiteCharacter S b u j a (U v), ← inner_finiteCharacter S b u j a v]
  have hSum (s : Finset (Fin n)) (w : K.E) :
      U (S.M (∑ i ∈ s, a i • u (j i)) w) = S.M (∑ i ∈ s, a i • u (j i)) (U w) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [S.M_zero]
    | @insert i s hi ih => rw [Finset.sum_insert hi, ← S.M_add, ← S.M_add, hU, ih]
  rw [← hSum Finset.univ v, U.inner_map_map]

private theorem all_marginals_eq {ι : Type} (S : Sectors K) (b : WhiteBasis)
    (u : ι → realFrameSpace) (U : Unitary K K)
    (hU : ∀ i (t : ℝ) v, U (S.M (t • u i) v) = S.M (t • u i) (U v)) (v : K.E) :
    (whiteDensity (S.gaussian b (U v))).map (whiteVariables b u) =
      (whiteDensity (S.gaussian b v)).map (whiteVariables b u) := by
  let F := whiteVariables b u
  have hF := whiteVariables_measurable b u
  have : IsFiniteMeasure ((whiteDensity (S.gaussian b (U v))).map F) :=
    Measure.isFiniteMeasure_map _ _
  change (whiteDensity (S.gaussian b (U v))).map F = _
  apply ext_of_generate_finite (measurableCylinders fun _ : ι => ℝ)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  · intro A hA
    obtain ⟨J, B, hB, rfl⟩ := (mem_measurableCylinders _).mp hA
    let E : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
    let R (y : Fin (Fintype.card J) → ℝ) (i : J) := y (E i)
    let j (i : Fin (Fintype.card J)) : ι := E.symm i
    have hR : Measurable R := Measurable.of_eval fun _ => measurable_pi_apply _
    have hJ : Measurable (fun y i => F y (j i)) :=
      Measurable.of_eval fun i => (measurable_pi_apply (j i)).comp hF
    have hPre : F ⁻¹' (cylinder J B) = (fun y i => F y (j i)) ⁻¹' (R ⁻¹' B) := by
      ext y
      change ((fun i : J => F y i) ∈ B) ↔ ((fun i : J => F y (j (E i))) ∈ B)
      simp [j]
    rw [Measure.map_apply hF hB.cylinder,
      Measure.map_apply hF hB.cylinder, hPre, ← Measure.map_apply hJ (hR hB),
      ← Measure.map_apply hJ (hR hB)]
    exact congrArg (fun m : Measure (Fin (Fintype.card J) → ℝ) => m (R ⁻¹' B))
      (finite_marginal_eq S b u U hU v j)
  · rw [Measure.map_apply hF MeasurableSet.univ, Measure.map_apply hF MeasurableSet.univ,
      Set.preimage_univ]
    have hzero := congrArg (fun m : Measure (Fin 0 → ℝ) => m Set.univ)
      (finite_marginal_eq S b u U hU v Fin.elim0)
    simpa only [Set.preimage_univ,
      Measure.map_apply (Measurable.of_eval fun i : Fin 0 => Fin.elim0 i) MeasurableSet.univ]
      using hzero

/-- Commutation with the configuration characters implies commutation
with every bounded multiplier in their joint Gaussian variables. -/
theorem gaussianMultiplier_commutes {ι : Type} (S : Sectors K) (b : WhiteBasis)
    (u : ι → realFrameSpace) (U : Unitary K K)
    (hU : ∀ i (t : ℝ) v, U (S.M (t • u i) v) = S.M (t • u i) (U v))
    (ψ : (ι → ℝ) → ℂ) (hψ : Measurable ψ)
    {C : ℝ} (hC : ∀ᵐ y ∂Gaussian.law, ‖ψ (whiteVariables b u y)‖ ≤ C)
    (v : K.E) :
    let T := gaussianMultiplier S b (ψ ∘ whiteVariables b u)
      (hψ.comp (whiteVariables_measurable b u)).aestronglyMeasurable hC
    T (U v) = U (T v) := by
  intro T
  have hDiag (w : K.E) : ⟪U w, T (U w)⟫_ℂ = ⟪w, T w⟫_ℂ := by
    simp only [T, inner_gaussianMultiplier, Function.comp_apply]
    rw [← integral_map (whiteVariables_measurable b u).aemeasurable hψ.aestronglyMeasurable,
      ← integral_map (whiteVariables_measurable b u).aemeasurable hψ.aestronglyMeasurable,
      all_marginals_eq S b u U hU w]
  have hOp : (unitaryOp U.symm).comp (T.comp (unitaryOp U)) = T := by
    apply QG.Recognition.operatorDiag (H := K)
    intro w
    change ⟪w, U.symm (T (U w))⟫_ℂ = _
    rw [← U.inner_map_map, U.apply_symm_apply, hDiag]
  have h := DFunLike.congr_fun hOp v
  change U.symm (T (U v)) = T v at h
  exact (U.symm_apply_eq).mp h

end QG.Scalar.Measurements.Area.Synthesis
