import QG.Scalar.Measurements.Area.Synthesis.MeshWickFinite
import QG.Scalar.Measurements.Area.Synthesis.MeshEvents

/-! Exponential tails for centered Hilbert-tensor Wick quadratics on the
infinite white product measure, by the actual L² approximation. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory QG.Boson QG.Recognition Gaussian Matrix Finset
open scoped ENNReal Topology

namespace QG.Scalar.Measurements.Area.Synthesis

open private wickQuad_eigen_sq_sum from QG.Scalar.Measurements.Area.Synthesis.MeshWickFinite

private theorem wickMatrix_prefix_bound (B : ℕ → ℕ → ℝ)
    (hB : Summable (fun ij : ℕ × ℕ => B ij.1 ij.2 ^ 2)) (n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, B i j ^ 2) ≤ ∑' ij : ℕ × ℕ, B ij.1 ij.2 ^ 2 := by
  have hinner (i : ℕ) : (∑ j : Fin n, B i j ^ 2) = ∑ j ∈ range n, B i j ^ 2 :=
    Fin.sum_univ_eq_sum_range (fun j => B i j ^ 2) n
  simp_rw [hinner]
  rw [show (∑ i : Fin n, ∑ j ∈ range n, B i j ^ 2) = ∑ i ∈ range n, ∑ j ∈ range n, B i j ^ 2
    from Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, B i j ^ 2) n]
  simpa only [sum_product] using hB.sum_le_tsum ((range n) ×ˢ (range n))
    (fun ij _ => sq_nonneg (B ij.1 ij.2))

private theorem wickMatrix_prefix_exp (B : ℕ → ℕ → ℝ) (hSymm : ∀ i j, B i j = B j i)
    (hB : Summable (fun ij : ℕ × ℕ => B ij.1 ij.2 ^ 2)) {σ : ℝ} (hσ : 0 ≤ σ)
    (hSize : (∑' ij : ℕ × ℕ, B ij.1 ij.2 ^ 2) ≤ σ^2)
    (t : ℝ) (ht : |t| * σ ≤ 1/4) (n : ℕ) :
    let f := fun y => Real.exp (t * wickVector B 0 0 n y)
    Integrable f law ∧ (∫ y, f y ∂law) ≤ Real.exp (4 * t^2 * σ^2) := by
  intro f
  let C : Matrix (Fin n) (Fin n) ℝ := fun i j => B i j
  have hC : C.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (Matrix.IsSymm.ext_iff.mpr (fun i j => hSymm j i))
  have hMass : ∑ i, ∑ j, C i j ^ 2 ≤ σ^2 := (wickMatrix_prefix_bound B hB n).trans hSize
  have ht' (i : Fin n) : t * hC.eigenvalues i < 1 / 2 := by
    have hh : hC.eigenvalues i ^ 2 ≤ σ^2 :=
      (single_le_sum (f := fun j => hC.eigenvalues j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)).trans
        ((wickQuad_eigen_sq_sum C hC).trans_le hMass)
    have he : |hC.eigenvalues i| ≤ σ := by
      apply (sq_le_sq₀ (abs_nonneg _) hσ).mp
      simpa only [sq_abs] using hh
    have hLe := (mul_le_mul_of_nonneg_left he (abs_nonneg t)).trans ht
    rw [← abs_mul] at hLe
    exact (abs_le.mp hLe).2.trans_lt (by norm_num)
  let g := fun x : Fin n → ℝ => Real.exp (t * wickQuad C x)
  have hg : Integrable g (gaussLaw 0) := wickQuad_exp_integrable C hC t ht'
  have hEq : f =ᵐ[law] g ∘ coords n := by
    filter_upwards [wickVector_ae B 0 0 n] with x hx
    have hy : wickVector B 0 0 n x = wickQuad C (coords n x) := by
      rw [hx]
      simp [C, wickPrefix, wickPoly, wickLinear]
    change Real.exp (t * wickVector B 0 0 n x) = _
    rw [hy]
    rfl
  refine ⟨((preserving n).integrable_comp_of_integrable hg).congr hEq.symm, ?_⟩
  rw [integral_congr_ae hEq]
  change (∫ y, g (coords n y) ∂law) ≤ _
  rw [integral_coords hg.aestronglyMeasurable]
  exact wickQuad_exp_bound C hC hσ hMass t ht

/-- The same dimension-free moment passes to an L² white Wick limit.
The exponent (t) can have either sign. -/
theorem wickVector_limit_exp_bound (B : ℕ → ℕ → ℝ) (hSymm : ∀ i j, B i j = B j i)
    (hB : Summable (fun ij : ℕ × ℕ => B ij.1 ij.2 ^ 2)) {σ : ℝ} (hσ : 0 ≤ σ)
    (hSize : (∑' ij : ℕ × ℕ, B ij.1 ij.2 ^ 2) ≤ σ^2)
    {Z : Lp ℝ 2 law} (hZ : Tendsto (wickVector B 0 0) atTop (𝓝 Z))
    (t : ℝ) (ht : |t| * σ ≤ 1/4) :
    Integrable (fun y => Real.exp (t * Z y)) law ∧
      (∫ y, Real.exp (t * Z y) ∂law) ≤ Real.exp (4 * t^2 * σ^2) := by
  obtain ⟨m, _, hm⟩ := (tendstoInMeasure_of_tendsto_Lp hZ).exists_seq_tendsto_ae
  let f := fun y => Real.exp (t * Z y)
  let F := fun n y => Real.exp (t * wickVector B 0 0 (m n) y)
  have hf : AEStronglyMeasurable f law :=
    Real.continuous_exp.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable Z).const_mul t)
  have hF n : Integrable (F n) law ∧ (∫ y, F n y ∂law) ≤ Real.exp (4 * t^2 * σ^2) :=
    wickMatrix_prefix_exp B hSymm hB hσ hSize t ht (m n)
  have hLim : ∀ᵐ y ∂law, Tendsto (fun n => ENNReal.ofReal (F n y)) atTop
      (𝓝 (ENNReal.ofReal (f y))) := by
    have hc : Continuous (fun r : ℝ => ENNReal.ofReal (Real.exp (t*r))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    filter_upwards [hm] with y hy
    exact (hc.continuousAt.tendsto.comp hy)
  have hLower (n : ℕ) : (∫⁻ y, ENNReal.ofReal (F n y) ∂law) ≤
      ENNReal.ofReal (Real.exp (4 * t^2 * σ^2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hF n).1 (ae_of_all _ fun y => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (hF n).2
  have hUpper : (∫⁻ y, ENNReal.ofReal (f y) ∂law) ≤
      ENNReal.ofReal (Real.exp (4 * t^2 * σ^2)) := by
    calc
      _ = ∫⁻ y, liminf (fun n => ENNReal.ofReal (F n y)) atTop ∂law :=
        lintegral_congr_ae (hLim.mono fun y hy => hy.liminf_eq.symm)
      _ ≤ liminf (fun n => ∫⁻ y, ENNReal.ofReal (F n y) ∂law) atTop :=
        lintegral_liminf_le' fun n => (hF n).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      _ ≤ _ := liminf_le_of_frequently_le' (.of_forall hLower)
  have hNonneg : ∀ y, 0 ≤ f y := fun y => (Real.exp_pos _).le
  have hfI : Integrable f law := ⟨hf, by
    change (∫⁻ y, ‖f y‖ₑ ∂law) < ∞
    simp_rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hNonneg _)]
    exact hUpper.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hfI, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hNonneg) hf]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hUpper).trans_eq
    (ENNReal.toReal_ofReal (Real.exp_pos _).le)

/-- A centered Wick quadratic has a two-sided exponential tail at its
Hilbert tensor scale. -/
theorem wickVector_limit_abs_tail (B : ℕ → ℕ → ℝ) (hSymm : ∀ i j, B i j = B j i)
    (hB : Summable (fun ij : ℕ × ℕ => B ij.1 ij.2 ^ 2)) {σ : ℝ} (hσ : 0 < σ)
    (hSize : (∑' ij : ℕ × ℕ, B ij.1 ij.2 ^ 2) ≤ σ^2)
    {Z : Lp ℝ 2 law} (hZ : Tendsto (wickVector B 0 0) atTop (𝓝 Z)) (A : ℝ) :
    law.real {y | A * σ ≤ |Z y|} ≤ 2 * Real.exp ((1 - A) / 4) := by
  let t := (4 * σ)⁻¹
  have ht : 0 < t := by dsimp [t]; positivity
  have hts : t * σ = 1/4 := by dsimp [t]; field_simp
  obtain ⟨hpI, hp⟩ := wickVector_limit_exp_bound B hSymm hB hσ.le hSize hZ t (by
    rw [abs_of_pos ht, hts])
  obtain ⟨hnI, hn⟩ := wickVector_limit_exp_bound B hSymm hB hσ.le hSize hZ (-t) (by
    rw [abs_neg, abs_of_pos ht, hts])
  have hT : 4 * t^2 * σ^2 = 1/4 := by
    calc
      _ = 4 * (t * σ)^2 := by ring
      _ = _ := by rw [hts]; norm_num
  rw [neg_sq, hT] at hn
  rw [hT] at hp
  have hUpper := measure_ge_le_exp_mul_mgf (X := Z) (A*σ) ht.le hpI
  have hLower := measure_le_le_exp_mul_mgf (X := Z) (-(A*σ)) (neg_nonpos.mpr ht.le) hnI
  have hUnion : {y | A * σ ≤ |Z y|} =
      {y | A * σ ≤ Z y} ∪ {y | Z y ≤ -(A * σ)} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_union, abs_eq_max_neg, le_max_iff]
    exact or_congr Iff.rfl (by constructor <;> intro h <;> linarith)
  rw [hUnion]
  refine (measureReal_union_le _ _).trans ?_
  rw [two_mul]
  have he : Real.exp (-t * (A * σ)) * Real.exp (1 / 4) = Real.exp ((1 - A) / 4) := by
    rw [← Real.exp_add, show -t * (A * σ) = -A * (t * σ) by ring, hts]
    congr 1
    ring
  apply add_le_add
  · exact hUpper.trans ((mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le).trans_eq he)
  · rw [neg_neg, mul_neg, ← neg_mul, ← neg_mul] at hLower
    simpa only [neg_mul] using hLower.trans ((mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le).trans_eq he)

theorem wickQuadratic_abs_tail (P : WickForm) (b : WhiteBasis) {σ : ℝ} (hσ : 0 < σ)
    (hSize : (∑' ij : ℕ × ℕ, P.matrix b ij.1 ij.2 ^ 2) ≤ σ^2) (A : ℝ) :
    law.real {y | A * σ ≤ |P.quadraticPart.random b y|} ≤ 2 * Real.exp ((1 - A) / 4) := by
  have hZ : Tendsto (wickVector (P.matrix b) 0 0) atTop (𝓝 (P.quadraticPart.random b)) :=
    (P.quadraticPart.random_limit b).1
  exact wickVector_limit_abs_tail (P.matrix b) (fun i j => P.symm _ _) (P.hs b) hσ hSize hZ A

/-- Clip every linear or Wick coefficient in one event. Its probability
bound is independent of their correlations and of the finite mesh
resolution. -/
theorem gaussian_linear_wick_good_event {ι η : Type*} [Fintype ι] [Fintype η]
    {K : QG.ScalarModel.Hilbert} (S : Sectors K) (b : WhiteBasis)
    (u : ι → realFrameSpace) (P : η → WickForm) (σ : ι → ℝ) (ω : η → ℝ)
    (hσ : ∀ i, 0 < σ i) (hω : ∀ j, 0 < ω j)
    (hu : ∀ i, ‖u i‖ ≤ σ i)
    (hP : ∀ j, (∑' ij : ℕ × ℕ, (P j).matrix b ij.1 ij.2 ^ 2) ≤ (ω j)^2)
    {A W : ℝ} (hA : 0 ≤ A) :
    ∃ G : Set (ℕ → ℝ), MeasurableSet G ∧
      (∀ y ∈ G, (∀ i, |whiteLinear b (u i) y| ≤ A*σ i) ∧
        (∀ j, |(P j).quadraticPart.random b y| ≤ W*ω j)) ∧
      law.real Gᶜ ≤ Fintype.card ι * (2 * Real.exp (-A^2 / 2)) +
        Fintype.card η * (2 * Real.exp ((1 - W) / 4)) := by
  classical
  let f : ι ⊕ η → (ℕ → ℝ) → ℝ := Sum.elim
    (fun i y => |whiteLinear b (u i) y|) (fun j y => |(P j).quadraticPart.random b y|)
  let r : ι ⊕ η → ℝ := Sum.elim (fun i => A*σ i) (fun j => W*ω j)
  let q : ι ⊕ η → ℝ := Sum.elim (fun _ => 2 * Real.exp (-A^2 / 2))
    (fun _ => 2 * Real.exp ((1 - W) / 4))
  have hMeas : ∀ i, Measurable (f i) := by
    intro i
    cases i <;> exact (Lp.stronglyMeasurable _).measurable.abs
  have hProb : ∀ i, law.real {y | r i < f i y} ≤ q i := by
    intro i
    have hs : {y | r i < f i y} ⊆ {y | r i ≤ f i y} := by
      intro y hy
      simp only [Set.mem_ofPred_eq] at hy ⊢
      exact le_of_lt hy
    refine (measureReal_mono hs (measure_ne_top _ _)).trans ?_
    cases i with
    | inl i => exact whiteLinear_abs_tail S b (u i) (hσ i) (hu i) hA
    | inr i => exact wickQuadratic_abs_tail (P i) b (hω i) (hP i) W
  obtain ⟨G, hG, hAll, hMass⟩ := gaussian_finite_good_event f hMeas r q hProb
  refine ⟨G, hG, fun y hy => ⟨fun i => hAll y hy (Sum.inl i), fun j => hAll y hy (Sum.inr j)⟩,
    hMass.trans_eq ?_⟩
  rw [Fintype.sum_sum_type]
  simp [q, sum_const, card_univ, nsmul_eq_mul]

end QG.Scalar.Measurements.Area.Synthesis
