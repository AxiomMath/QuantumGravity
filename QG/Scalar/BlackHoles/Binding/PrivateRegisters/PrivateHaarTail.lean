import QG.Scalar.BlackHoles.Microscopic.Residence.HaarLogicalResidence

/-! Concentration of a fixed positive contraction on one prescribed Haar direction. -/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators Classical ENNReal ComplexConjugate ComplexOrder InnerProductSpace

namespace QG.Scalar.Binding.PrivateHaarTail

open QG.Scalar.Microscopic

open private ResidenceSpace ResidenceCoordinates residenceGaussianDraw gaussianDraw_law
  gaussianDraw_norm_sq gaussian_exp_square_integrable gaussian_exp_square_integral_sq
  residenceQuadratic residenceQuadratic_continuous residenceColumn residenceColumn_norm
  residenceColumn_measurable unit_vector_residenceColumn residenceAction residenceAction_column
  residenceMatrixAction residenceRealAction levelMixerHaar_right residenceGaussian_measure_column
  residenceEnergy residenceEnergy_continuous residenceEnergy_smul residenceEnergy_eigen
  residenceEigenvalues_mem from QG.Scalar.BlackHoles.Microscopic.Residence.HaarBasisResidence
open private haarLogicalEffect_eq_energy from QG.Scalar.BlackHoles.Microscopic.Residence.HaarLogicalResidence

private theorem inverse_le_exp {a : ℝ} (ha : |a| ≤ 1 / 2) :
    (1 - a)⁻¹ ≤ Real.exp (a + 2 * a ^ 2) := by
  have hden : 0 < 1 - a := by linarith [(abs_le.mp ha).2]
  calc
    (1 - a)⁻¹ ≤ 1 + (a + 2 * a ^ 2) := by
      rw [inv_eq_one_div, div_le_iff₀ hden]
      have h : 0 ≤ a ^ 2 * (1 - 2 * a) :=
        mul_nonneg (sq_nonneg a) (by linarith [(abs_le.mp ha).2])
      nlinarith only [h]
    _ ≤ Real.exp (a + 2 * a ^ 2) := by simpa [add_comm] using Real.add_one_le_exp (a + 2 * a ^ 2)

private theorem gaussian_quadratic_tail {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, a i < 1) :
    (stdGaussian (ResidenceSpace n)) {z | 0 < residenceQuadratic a z} ≤
      ENNReal.ofReal (∏ i, (1 - a i)⁻¹) := by
  let ν := Measure.pi (fun _ : ResidenceCoordinates n => gaussianReal 0 1)
  let f (j : ResidenceCoordinates n) (x : ℝ) := Real.exp ((2 * a j.1) * x ^ 2 / 4)
  have hf (j : ResidenceCoordinates n) : Integrable (f j) (gaussianReal 0 1) :=
    gaussian_exp_square_integrable (by linarith [ha j.1])
  have hsum (x : ResidenceCoordinates n → ℝ) :
      residenceQuadratic a (residenceGaussianDraw n x) / 2 =
        ∑ j : ResidenceCoordinates n, (2 * a j.1) * x j ^ 2 / 4 := by
    rw [Fintype.sum_sigma, residenceQuadratic, Finset.sum_div]
    simp only [gaussianDraw_norm_sq, Fin.sum_univ_two]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hm : Measurable (residenceGaussianDraw n) := by
    unfold residenceGaussianDraw
    fun_prop
  rw [gaussianDraw_law, Measure.map_apply hm
    (measurableSet_lt measurable_const (residenceQuadratic_continuous a).measurable)]
  change ν _ ≤ _
  have hi : Integrable (fun x : ResidenceCoordinates n → ℝ => ∏ j, f j (x j)) ν :=
    Integrable.fintype_prod hf
  calc
    _ ≤ ∫⁻ x : ResidenceCoordinates n → ℝ, ENNReal.ofReal (∏ j, f j (x j)) ∂ν := by
      apply meas_le_lintegral₀ (hi.aemeasurable.ennreal_ofReal)
      intro x hx
      change 0 < residenceQuadratic a (residenceGaussianDraw n x) at hx
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      simp only [f, ← Real.exp_sum, ← hsum]
      exact Real.one_le_exp (by linarith)
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x =>
        Finset.prod_nonneg fun j _ => (Real.exp_pos _).le), integral_fintype_prod_eq_prod, Fintype.prod_sigma]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      simp only [Fin.prod_univ_two, f, ← pow_two]
      have h := gaussian_exp_square_integral_sq (a := 2 * a i) (by linarith [ha i])
      rw [show 2 * a i / 2 = a i by ring] at h
      exact h

private theorem gaussian_centered_tail {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ)
    (hw : ∀ i, w i ∈ Icc 0 1) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    (stdGaussian (ResidenceSpace n))
        {z | ((∑ i, w i) / (n : ℝ) + ε) * ‖z‖ ^ 2 < residenceQuadratic w z} ≤
      ENNReal.ofReal (Real.exp (-(n : ℝ) * ε ^ 2 / 64)) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let μ := (∑ i, w i) / (n : ℝ)
  let a (i : Fin n) := ε / 16 * (w i - (μ + ε))
  have hμn : μ * (n : ℝ) = ∑ i, w i := div_mul_cancel₀ _ hnR.ne'
  have hμ₀ : 0 ≤ μ := div_nonneg (Finset.sum_nonneg fun i _ => (hw i).1) hnR.le
  have hμ₁ : μ ≤ 1 := by
    apply (div_le_iff₀ hnR).2
    calc
      ∑ i, w i ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hw i).2
      _ = _ := by simp
  have ha (i) : |a i| ≤ ε / 8 := by
    have hd : |w i - (μ + ε)| ≤ 2 := abs_le.mpr
      ⟨by linarith [(hw i).1], by linarith [(hw i).2]⟩
    dsimp [a]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ε / 16)]
    calc
      _ ≤ ε / 16 * 2 := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = _ := by ring
  have haHalf (i) : |a i| ≤ 1 / 2 := (ha i).trans (by linarith)
  have haOne (i) : a i < 1 := by linarith [(abs_le.mp (haHalf i)).2]
  have hset : {z : ResidenceSpace n | (μ + ε) * ‖z‖ ^ 2 < residenceQuadratic w z} =
      {z | 0 < residenceQuadratic a z} := by
    ext z
    change (μ + ε) * ‖z‖ ^ 2 < residenceQuadratic w z ↔ 0 < residenceQuadratic a z
    have he : residenceQuadratic a z = ε / 16 * (residenceQuadratic w z - (μ + ε) * ‖z‖ ^ 2) := by
      unfold residenceQuadratic
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [a]
      ring
    rw [he, mul_pos_iff_of_pos_left (by positivity : 0 < ε / 16), sub_pos]
  change (stdGaussian (ResidenceSpace n)) {z | (μ + ε) * ‖z‖ ^ 2 < residenceQuadratic w z} ≤ _
  rw [hset]
  refine (gaussian_quadratic_tail a haOne).trans (ENNReal.ofReal_le_ofReal ?_)
  have hsum : (∑ i, a i) = -(n : ℝ) * ε ^ 2 / 16 := by
    unfold a
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← hμn]
    ring
  have hs (i : Fin n) : 2 * a i ^ 2 ≤ ε ^ 2 / 32 := by
    have hsq : a i ^ 2 ≤ (ε / 8) ^ 2 := by
      rw [← sq_abs (a i)]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 (ha i)
    nlinarith only [hsq]
  calc
    (∏ i, (1 - a i)⁻¹) ≤ ∏ i, Real.exp (a i + 2 * a i ^ 2) :=
      Finset.prod_le_prod₀ (fun i _ => inv_nonneg.mpr (by linarith [haOne i]))
        (fun i _ => inverse_le_exp (haHalf i))
    _ = Real.exp (∑ i, (a i + 2 * a i ^ 2)) := (Real.exp_sum _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [Finset.sum_add_distrib, hsum]
      have hsumSq : (∑ i, 2 * a i ^ 2) ≤ (n : ℝ) * (ε ^ 2 / 32) := by
        calc
          _ ≤ ∑ _ : Fin n, ε ^ 2 / 32 := Finset.sum_le_sum fun i _ => hs i
          _ = _ := by simp
      nlinarith only [hsumSq, mul_nonneg hnR.le (sq_nonneg ε)]

private theorem logical_upper {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.PosSemidef) (hI : (1 - A).PosSemidef)
    (z : ResidenceSpace n) (hz : ‖z‖ = 1) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    (levelMixerHaar n) {u | A.trace.re / (n : ℝ) + ε < haarLogicalEffect A u z} ≤
      ENNReal.ofReal (Real.exp (-(n : ℝ) * ε ^ 2 / 64)) := by
  let i : Fin n := ⟨0, hn⟩
  let t := A.trace.re / (n : ℝ) + ε
  let S : Set (ResidenceSpace n) := {y | t * ‖y‖ ^ 2 < residenceEnergy A y}
  obtain ⟨v, hv⟩ := unit_vector_residenceColumn i z hz
  have hS : MeasurableSet S :=
    measurableSet_lt (by fun_prop) (residenceEnergy_continuous A).measurable
  have hscale (y : ResidenceSpace n) (r : ℝ) (hr : 0 < r) : r • y ∈ S ↔ y ∈ S := by
    change t * ‖r • y‖ ^ 2 < residenceEnergy A (r • y) ↔ t * ‖y‖ ^ 2 < residenceEnergy A y
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow, residenceEnergy_smul,
      show t * (r ^ 2 * ‖y‖ ^ 2) = r ^ 2 * (t * ‖y‖ ^ 2) by ring,
      mul_lt_mul_iff_right₀ (sq_pos_of_pos hr)]
  have hpre : {u : LevelMixer n | t < haarLogicalEffect A u z} =
      (fun u => u * v) ⁻¹' ((fun u => residenceColumn u i) ⁻¹' S) := by
    ext u
    change t < haarLogicalEffect A u z ↔
      t * ‖residenceColumn (u * v) i‖ ^ 2 < residenceEnergy A (residenceColumn (u * v) i)
    rw [haarLogicalEffect_eq_energy, ← hv, residenceAction_column, residenceColumn_norm, one_pow, mul_one]
  change (levelMixerHaar n) {u | t < haarLogicalEffect A u z} ≤ _
  rw [hpre, (levelMixerHaar_right v).measure_preimage
    (hS.preimage (residenceColumn_measurable i)).nullMeasurableSet,
    residenceGaussian_measure_column i S hS hscale]
  let e := residenceRealAction hA.1.eigenvectorUnitary
  have hmap : (stdGaussian (ResidenceSpace n)).map e = stdGaussian (ResidenceSpace n) := stdGaussian_map e
  rw [← hmap, Measure.map_apply e.continuous.measurable hS]
  have he : e ⁻¹' S = {y | t * ‖y‖ ^ 2 < residenceQuadratic hA.1.eigenvalues y} := by
    ext y
    change t * ‖e y‖ ^ 2 < residenceEnergy A (residenceAction hA.1.eigenvectorUnitary y) ↔ _
    rw [e.norm_map, residenceEnergy_eigen]
    rfl
  rw [he]
  have htrace : A.trace.re = ∑ i, hA.1.eigenvalues i := by
    rw [hA.1.trace_eq_sum_eigenvalues]
    change Complex.reCLM (∑ i : Fin n, (hA.1.eigenvalues i : ℂ)) = _
    rw [map_sum]
    simp
  dsimp [t]
  rw [htrace]
  exact gaussian_centered_tail hn _ (residenceEigenvalues_mem A hA hI) hε hε₁

private theorem logical_complement {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (u : LevelMixer n)
    (z : ResidenceSpace n) (hz : ‖z‖ = 1) :
    haarLogicalEffect (1 - A) u z = 1 - haarLogicalEffect A u z := by
  rw [haarLogicalEffect_eq_energy, haarLogicalEffect_eq_energy]
  let y := residenceAction u z
  have hy : ‖y‖ = 1 := (residenceAction u).norm_map z |>.trans hz
  change (⟪y, residenceMatrixAction n (1 - A) y⟫_ℂ).re =
    1 - (⟪y, residenceMatrixAction n A y⟫_ℂ).re
  rw [map_sub, map_one, _root_.sub_apply, one_apply_eq_self,
    inner_sub_right, Complex.sub_re, inner_self_eq_norm_sq_to_K, hy]
  simp

/-- Two-sided concentration about the normalized trace for a prescribed unit input. -/
theorem tail {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.PosSemidef) (hI : (1 - A).PosSemidef)
    (z : EuclideanSpace ℂ (Fin n)) (hz : ‖z‖ = 1) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    (levelMixerHaar n) {u | ε < |haarLogicalEffect A u z - A.trace.re / (n : ℝ)|} ≤
      ENNReal.ofReal (2 * Real.exp (-(n : ℝ) * ε ^ 2 / 64)) := by
  have hn : 0 < n := by
    by_contra! h
    have hn : n = 0 := by omega
    subst n
    have hz₀ : z = 0 := Subsingleton.elim _ _
    simp [hz₀] at hz
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have htrace : (1 - A).trace.re / (n : ℝ) = 1 - A.trace.re / (n : ℝ) := by
    rw [Matrix.trace_sub, Complex.sub_re, Matrix.trace_one]
    simp [sub_div, hnR.ne']
  let S : Set (LevelMixer n) := {u | A.trace.re / (n : ℝ) + ε < haarLogicalEffect A u z}
  let T : Set (LevelMixer n) := {u | (1 - A).trace.re / (n : ℝ) + ε < haarLogicalEffect (1 - A) u z}
  have hset : {u | ε < |haarLogicalEffect A u z - A.trace.re / (n : ℝ)|} = S ∪ T := by
    ext u
    simp only [S, T, mem_union, mem_ofPred_eq, htrace, logical_complement A u z hz]
    by_cases h : 0 ≤ haarLogicalEffect A u z - A.trace.re / (n : ℝ)
    · rw [abs_of_nonneg h]
      constructor
      · intro he
        left
        linarith
      · rintro (he | he) <;> linarith
    · rw [abs_of_nonpos (le_of_not_ge h)]
      constructor
      · intro he
        right
        linarith
      · rintro (he | he) <;> linarith
  rw [hset]
  have hIc : (1 - (1 - A)).PosSemidef := by simpa only [sub_sub_cancel] using hA
  have hu := logical_upper hn A hA hI z hz hε hε₁
  have hl := logical_upper hn (1 - A) hI hIc z hz hε hε₁
  refine (measure_union_le S T).trans ((add_le_add hu hl).trans_eq ?_)
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← two_mul]

end QG.Scalar.Binding.PrivateHaarTail
