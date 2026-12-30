import QG.Scalar.BlackHoles.Binding.Pressure.PressureLocalization
import QG.Scalar.BlackHoles.Binding.Pressure.ConditionalCap

/-! A finite compression transfers conditional marginal estimates to the dimension
of the singular subspace tested by pressure localization. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding
open QG.ScalarModel QG.Witness QG.Recognition QG.Scalar.Records

private theorem projection_norm_sq_sum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (U : Submodule ℂ E) [FiniteDimensional ℂ U] (v : E) :
    ‖U.starProjection v‖ ^ 2 =
      ∑ i, ‖⟪(stdOrthonormalBasis ℂ U i : E), v⟫_ℂ‖ ^ 2 := by
  change ‖U.orthogonalProjectionOnto v‖ ^ 2 = _
  rw [← (stdOrthonormalBasis ℂ U).sum_sq_norm_inner_right]
  exact Finset.sum_congr rfl fun i _ => by
    rw [U.inner_orthogonalProjectionOnto_eq_of_mem_left]

section Compression

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Compressing the input and then precomposing by a contraction bounds the energy
on any finite orthonormal family by the sum of energies on the compression basis. -/
theorem pressure_compression_energy_le (K : E →L[ℂ] F) (U : Submodule ℂ E)
    [FiniteDimensional ℂ U] (L₀ : E →L[ℂ] E) (hL : ‖L₀‖ ≤ 1)
    {m : ℕ} {v : Fin m → E} (hv : Orthonormal ℂ v) :
    ∑ i, ‖K (U.starProjection (L₀ (v i)))‖ ^ 2 ≤
      ∑ j, ‖K (stdOrthonormalBasis ℂ U j : E)‖ ^ 2 := by
  let B := K.comp U.starProjection
  let A := B.comp L₀
  let V := (K.toLinearMap.comp U.subtype).range
  let : FiniteDimensional ℂ V := inferInstanceAs
    (FiniteDimensional ℂ (K.toLinearMap.comp U.subtype).range)
  let b := stdOrthonormalBasis ℂ V
  let w (j : Fin (Module.finrank ℂ V)) : F := b j
  have hw : Orthonormal ℂ w := V.subtypeₗᵢ.orthonormal_comp_iff.mpr b.orthonormal
  have hmem (i : Fin m) : A (v i) ∈ V := ⟨⟨U.starProjection (L₀ (v i)), U.starProjection_apply_mem _⟩, rfl⟩
  have hparseval (i : Fin m) : ‖A (v i)‖ ^ 2 = ∑ j, ‖⟪w j, A (v i)⟫_ℂ‖ ^ 2 :=
    (b.sum_sq_norm_inner_right (⟨A (v i), hmem i⟩ : V)).symm
  change ∑ i, ‖A (v i)‖ ^ 2 ≤ _
  calc
    _ = ∑ j, ∑ i, ‖⟪v i, A.adjoint (w j)⟫_ℂ‖ ^ 2 := by
      simp_rw [hparseval]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [← A.adjoint_inner_left, norm_inner_symm]
    _ ≤ ∑ j, ‖A.adjoint (w j)‖ ^ 2 :=
      Finset.sum_le_sum fun j _ => hv.sum_inner_products_le (s := Finset.univ) _
    _ ≤ ∑ j, ‖U.starProjection (K.adjoint (w j))‖ ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [A, B, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
        (isSelfAdjoint_starProjection U).adjoint_eq]
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      have h := L₀.adjoint.le_opNorm (U.starProjection (K.adjoint (w j)))
      rw [ContinuousLinearMap.adjoint.norm_map] at h
      exact h.trans (by simpa using mul_le_mul_of_nonneg_right hL (norm_nonneg _))
    _ = ∑ k, ∑ j, ‖⟪w j, K (stdOrthonormalBasis ℂ U k : E)⟫_ℂ‖ ^ 2 := by
      simp_rw [projection_norm_sq_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      rw [K.adjoint_inner_right, norm_inner_symm]
    _ ≤ _ := Finset.sum_le_sum fun k _ => hw.sum_inner_products_le (s := Finset.univ) _

/-- The eigenvectors whose singular values meet the threshold must spend at
least its square per dimension in the finite compression's energy. -/
theorem pressure_singular_rank_le (K : E →L[ℂ] F) (U S : Submodule ℂ E)
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ S] (L : E →L[ℂ] E) (hL : ‖L‖ ≤ 1)
    {τ budget : ℝ} (hτ : 0 < τ)
    (hlarge : ∀ i, τ ≤ ‖K (U.starProjection (L (stdOrthonormalBasis ℂ S i : E)))‖)
    (hbudget : ∑ j, ‖K (stdOrthonormalBasis ℂ U j : E)‖ ^ 2 ≤ budget) :
    (Module.finrank ℂ S : ℝ) ≤ budget / τ ^ 2 := by
  apply (le_div_iff₀ (sq_pos_of_pos hτ)).2
  let v (i : Fin (Module.finrank ℂ S)) : E := stdOrthonormalBasis ℂ S i
  have hv : Orthonormal ℂ v :=
    S.subtypeₗᵢ.orthonormal_comp_iff.mpr (stdOrthonormalBasis ℂ S).orthonormal
  calc
    _ = ∑ _ : Fin (Module.finrank ℂ S), τ ^ 2 := by simp
    _ ≤ ∑ i, ‖K (U.starProjection (L (v i)))‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ hτ.le (hlarge i) 2
    _ ≤ _ := (pressure_compression_energy_le K U L hL hv).trans hbudget

private theorem density_error_triangle (ρ : Density E) (K K₁ K₀ : E →L[ℂ] F)
    {a ε : ℝ} (ha : Real.sqrt (ρ.read ((K - K₁).adjoint.comp (K - K₁))).re ≤ a)
    (hε : ‖K₁ - K₀‖ ≤ ε) :
    Real.sqrt (ρ.read ((K - K₀).adjoint.comp (K - K₀))).re ≤ a + ε := by
  let v := densityReference ρ
  rw [density_effect_norm_sq, Real.sqrt_sq (norm_nonneg _)] at ha ⊢
  have hd : ‖referenceOp (K₁ - K₀) ℕ v‖ ≤ ε := by
    have h := (referenceOp (K₁ - K₀) ℕ).le_opNorm v
    rw [densityReference_norm, mul_one] at h
    exact h.trans ((referenceOp_norm_le (K₁ - K₀) ℕ).trans hε)
  have hsum : referenceOp (K - K₀) ℕ v =
      referenceOp (K - K₁) ℕ v + referenceOp (K₁ - K₀) ℕ v := by
    ext i
    change (K - K₀) (v i) = (K - K₁) (v i) + (K₁ - K₀) (v i)
    simp only [sub_apply]
    abel
  rw [hsum]
  exact (norm_add_le _ _).trans (add_le_add ha hd)

/-- Pressure with a finite hard compression and the corresponding singular-space
projection. The original reached density supplies its rank-concentration bound.
Each retained compression row is compared with a test vector of the capped
marginal. The budget is the sum of squared norms of these test vectors. -/
theorem pressure_localization_marginal {Y : Hilbert} (M : Op Y) {cap cost : ℝ}
    (hM : ‖M‖ ≤ cap) (K K₁ K₀ : E →L[ℂ] F) (J L : E →L[ℂ] E)
    (U S : Submodule ℂ E) [FiniteDimensional ℂ U] [FiniteDimensional ℂ S] (ρ : Density E)
    (x : Fin (Module.finrank ℂ U) → Y.E)
    (hrow : ∀ i, ‖K₀ (stdOrthonormalBasis ℂ U i : E)‖ ^ 2 ≤ (ev (x i) M).re)
    (hcost : ∑ i, ‖x i‖ ^ 2 ≤ cost)
    (hK₀ : ‖K₀‖ ≤ 1) (hJ : K₀.comp J = K₀) (hL : ‖L‖ ≤ 1)
    {a b c ε τ r : ℝ} (hτ : 0 < τ)
    (hreplace : Real.sqrt (ρ.read ((K - K₁).adjoint.comp (K - K₁))).re ≤ a)
    (hdiscard : ‖K₁ - K₀‖ ≤ ε)
    (hexterior : Real.sqrt (ρ.read ((1 - L).adjoint.comp (1 - L))).re ≤ b)
    (hspace : ‖(J - U.starProjection).comp L‖ ≤ c)
    (hlarge : ∀ i, τ ≤ ‖K₀ (U.starProjection (L (stdOrthonormalBasis ℂ S i : E)))‖)
    (hsingular : ‖(K₀.comp (U.starProjection.comp L)).comp (1 - S.starProjection)‖ ≤ τ)
    (hreading : ∀ (T : Submodule ℂ E) [FiniteDimensional ℂ T],
      (Module.finrank ℂ T : ℝ) ≤ cap * cost / τ ^ 2 → (ρ.read T.starProjection).re ≤ r) :
    (Module.finrank ℂ S : ℝ) ≤ cap * cost / τ ^ 2 ∧
      Real.sqrt (ρ.read (K.adjoint.comp K)).re ≤ b + Real.sqrt r + (a + ε + c + τ) := by
  have hcap : 0 ≤ cap := (norm_nonneg _).trans hM
  have hbudget : ∑ i, ‖K₀ (stdOrthonormalBasis ℂ U i : E)‖ ^ 2 ≤ cap * cost := by
    calc
      _ ≤ ∑ i, cap * ‖x i‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => (hrow i).trans ?_
        calc
          _ ≤ ‖⟪x i, M (x i)⟫_ℂ‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
          _ ≤ ‖x i‖ * ‖M (x i)‖ := norm_inner_le_norm _ _
          _ ≤ ‖x i‖ * (cap * ‖x i‖) := mul_le_mul_of_nonneg_left
            ((M.le_opNorm (x i)).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))) (norm_nonneg _)
          _ = _ := by ring
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hcost hcap
  have hrank := pressure_singular_rank_le K₀ U S L hL hτ hlarge hbudget
  have hP : ‖U.starProjection‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]; exact U.norm_starProjection_apply_le v
  refine ⟨hrank, ?_⟩
  have h := pressure_localization_density K K₀ J U.starProjection L S.starProjection ρ
    hK₀ hJ hP hL isStarProjection_starProjection
    (density_error_triangle ρ K K₁ K₀ hreplace hdiscard) hexterior hspace hsingular
  linarith [Real.sqrt_le_sqrt (hreading S hrank)]

/-- Apply the finite compression estimate to the retained conditional Schmidt
vector. The difference of the two analysis maps is controlled by the discarded
vector, and `loss` bounds its squared norm. -/
theorem pressure_localization_schmidt {X Y Z : Hilbert} {Ω : Type}
    (Q : Split X Y Z) (e : Ω → X.E) (f : Ω → Y.E)
    (he : Orthonormal ℂ e) (hf : Orthonormal ℂ f) {p : Ω → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1) {cap loss : ℝ}
    (hcap : 0 ≤ cap) (hloss : (∑' i, discardedSchmidtWeight p cap i) ≤ loss)
    (K K₁ K₀ : E →L[ℂ] F) (J L : E →L[ℂ] E)
    (U S : Submodule ℂ E) [FiniteDimensional ℂ U] [FiniteDimensional ℂ S] (ρ : Density E)
    (x : Fin (Module.finrank ℂ U) → Y.E) {cost : ℝ} (hcost : ∑ i, ‖x i‖ ^ 2 ≤ cost)
    (hrow : ∀ i, ‖K₀ (stdOrthonormalBasis ℂ U i : E)‖ ^ 2 ≤
      (ev (schmidtWeightVector Q e f (retainedSchmidtWeight p cap)) (Q.right.pull (outer (x i) (x i)))).re)
    (hK₀ : ‖K₀‖ ≤ 1) (hJ : K₀.comp J = K₀) (hL : ‖L‖ ≤ 1)
    {a b c τ r : ℝ} (hτ : 0 < τ)
    (hreplace : Real.sqrt (ρ.read ((K - K₁).adjoint.comp (K - K₁))).re ≤ a)
    (htransfer : ‖K₁ - K₀‖ ≤ ‖schmidtWeightVector Q e f p -
      schmidtWeightVector Q e f (retainedSchmidtWeight p cap)‖)
    (hexterior : Real.sqrt (ρ.read ((1 - L).adjoint.comp (1 - L))).re ≤ b)
    (hspace : ‖(J - U.starProjection).comp L‖ ≤ c)
    (hlarge : ∀ i, τ ≤ ‖K₀ (U.starProjection (L (stdOrthonormalBasis ℂ S i : E)))‖)
    (hsingular : ‖(K₀.comp (U.starProjection.comp L)).comp (1 - S.starProjection)‖ ≤ τ)
    (hreading : ∀ (T : Submodule ℂ E) [FiniteDimensional ℂ T],
      (Module.finrank ℂ T : ℝ) ≤ cap * cost / τ ^ 2 → (ρ.read T.starProjection).re ≤ r) :
    (Module.finrank ℂ S : ℝ) ≤ cap * cost / τ ^ 2 ∧
      Real.sqrt (ρ.read (K.adjoint.comp K)).re ≤ b + Real.sqrt r + (a + Real.sqrt loss + c + τ) := by
  let kept := retainedSchmidtWeight p cap
  have hk (i : Ω) : 0 ≤ kept i ∧ kept i ≤ p i := by
    by_cases h : p i ≤ cap <;> simp [kept, retainedSchmidtWeight, h, hp i]
  have hkSum : Summable kept := Summable.of_nonneg_of_le (fun i => (hk i).1)
    (fun i => (hk i).2) hs.summable
  have hM := schmidtMarginal_norm_le hf (fun i => (hk i).1) hkSum hcap
    (retainedSchmidtWeight_le_cap hcap)
  have hid := schmidtWeightVector_rankOne_read Q he hf (fun i => (hk i).1) hkSum
  have hdiscard := (schmidtWeightVector_cutoff Q he hf hp hs cap).2.trans_le hloss
  have hε := Real.sqrt_le_sqrt hdiscard
  rw [Real.sqrt_sq (norm_nonneg _)] at hε
  apply pressure_localization_marginal (schmidtMarginal f kept) hM K K₁ K₀ J L U S ρ x
    (fun i => by rw [← hid]; exact hrow i) hcost hK₀ hJ hL hτ hreplace
    (htransfer.trans hε) hexterior hspace hlarge hsingular hreading

end Compression

private def finitePressureMap (g : ℝ) : ℂ →L[ℂ] ℂ := (g : ℂ) • 1

private def finitePressureDensity : Density ℂ := Density.pure 1 (norm_one (α := ℂ))

private theorem finitePressure_read (A : ℂ →L[ℂ] ℂ) :
    finitePressureDensity.read A = ⟪(1 : ℂ), A 1⟫_ℂ := by
  unfold finitePressureDensity Density.read Density.pure
  simp [apply_ite]

/-- Two Schmidt columns of weights `1/4` and `3/4`, with only the first retained.
The compression and singular space have dimension one. The capped map has
amplitude `1/2`, and the original analysis map has amplitude `3/4`. -/
theorem pressure_finite_model :
    let K : ℂ →L[ℂ] ℂ := ((3 / 4 : ℝ) : ℂ) • 1
    let ρ := Density.pure (1 : ℂ) (norm_one (α := ℂ))
    let pressure := Real.sqrt (ρ.read (K.adjoint.comp K)).re
    Module.finrank ℂ (⊤ : Submodule ℂ ℂ) = 1 ∧
      pressure = 3 / 4 ∧ pressure ≤ Real.sqrt 1 + (Real.sqrt (3 / 4) + 1 / 2) := by
  change Module.finrank ℂ (⊤ : Submodule ℂ ℂ) = 1 ∧
    Real.sqrt (finitePressureDensity.read ((finitePressureMap (3 / 4)).adjoint.comp
      (finitePressureMap (3 / 4)))).re = 3 / 4 ∧ _
  let p (i : Fin 2) : ℝ := if i = 0 then 1 / 4 else 3 / 4
  let Q := registerSplit (Equiv.refl (Fin 2 × Fin 2))
  let e (i : Fin 2) : (Register (Fin 2)).E := ket i
  let U : Submodule ℂ ℂ := ⊤
  let K := finitePressureMap (3 / 4)
  let K₀ := finitePressureMap (1 / 2)
  let P : ℂ →L[ℂ] ℂ := 1
  have hU : U.starProjection = P := Submodule.starProjection_top'
  have hrank : Module.finrank ℂ U = 1 := by simp [U]
  have he : Orthonormal ℂ e := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal
  have hp (i) : 0 ≤ p i := by fin_cases i <;> norm_num [p]
  have hs : HasSum p 1 := by
    exact (show ∑ i, p i = (1 : ℝ) by norm_num [p, Fin.sum_univ_two]) ▸ hasSum_fintype p
  have hloss : (∑' i, discardedSchmidtWeight p (1 / 4) i) ≤ 3 / 4 := by
    rw [tsum_fintype, Fin.sum_univ_two]
    norm_num [discardedSchmidtWeight, p]
  have hk (i : Fin 2) : 0 ≤ retainedSchmidtWeight p (1 / 4) i := by
    fin_cases i <;> norm_num [retainedSchmidtWeight, p]
  have hdiag :
      (ev (schmidtWeightVector Q e e (retainedSchmidtWeight p (1 / 4)))
        (Q.right.pull (outer (e 0) (e 0)))).re = 1 / 4 := by
    rw [← (schmidtWeightVector_right_hasSum Q he he hk (hasSum_fintype _).summable
      (outer (e 0) (e 0))).tsum_eq, tsum_fintype, Fin.sum_univ_two]
    have he₀ : ‖ket (0 : Fin 2)‖ = 1 := he.1 0
    norm_num [ev, e, outer, InnerProductSpace.rankOne_apply, ket_inner, he₀,
      retainedSchmidtWeight, p]
  have hnorm (i : Fin (Module.finrank ℂ U)) : ‖(stdOrthonormalBasis ℂ U i : ℂ)‖ = 1 :=
    (stdOrthonormalBasis ℂ U).norm_eq_one i
  have hK₀ (z : ℂ) : ‖K₀ z‖ = (1 / 2) * ‖z‖ := by
    norm_num [K₀, finitePressureMap, smul_apply, norm_smul, Complex.norm_real]
  have hδ : ‖K - K₀‖ = 1 / 4 := by
    have hm : K - K₀ = finitePressureMap (1 / 4) := by
      apply ContinuousLinearMap.ext
      intro z
      simp only [K, K₀, finitePressureMap, sub_apply, smul_apply, one_apply_eq_self, smul_eq_mul]
      norm_num; ring
    rw [hm]
    norm_num [finitePressureMap, norm_smul, Complex.norm_real]
  have hexact := (schmidtWeightVector_cutoff Q he he hp hs (1 / 4)).2
  have htransfer : ‖K - K₀‖ ≤ ‖schmidtWeightVector Q e e p -
      schmidtWeightVector Q e e (retainedSchmidtWeight p (1 / 4))‖ := by
    rw [hδ]
    rw [tsum_fintype, Fin.sum_univ_two] at hexact
    norm_num [discardedSchmidtWeight, p] at hexact
    nlinarith [norm_nonneg (schmidtWeightVector Q e e p -
      schmidtWeightVector Q e e (retainedSchmidtWeight p (1 / 4)))]
  have hreading (T : Submodule ℂ ℂ) [FiniteDimensional ℂ T] :
      (finitePressureDensity.read T.starProjection).re ≤ 1 := by
    rw [finitePressure_read]
    calc
      _ ≤ ‖⟪(1 : ℂ), T.starProjection 1⟫_ℂ‖ :=
        (le_abs_self _).trans (Complex.abs_re_le_norm _)
      _ ≤ ‖(1 : ℂ)‖ * ‖T.starProjection 1‖ := norm_inner_le_norm _ _
      _ ≤ _ := by simpa using T.norm_starProjection_apply_le (1 : ℂ)
  have h := pressure_localization_schmidt Q e e he he hp hs (by norm_num : (0 : ℝ) ≤ 1 / 4)
    hloss K K K₀ P P U U finitePressureDensity (fun _ => e 0)
    (cost := 1) (by simp [e, hrank, he.1])
    (fun i => by rw [hdiag, hK₀, hnorm]; norm_num)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => by rw [hK₀]; nlinarith [norm_nonneg z]))
    (ContinuousLinearMap.comp_id K₀) (by simp [P])
    (a := 0) (b := 0) (c := 0) (τ := 1 / 2) (r := 1) (by norm_num)
    (by simp [finitePressure_read]) htransfer (by simp [P, finitePressure_read])
    (by simp [hU]) (fun i => by simp [hU, P, hK₀, hnorm])
    (by simp [hU, P]) (fun T _ _ => hreading T)
  refine ⟨hrank, ?_, ?_⟩
  · rw [finitePressure_read, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]
    norm_num [finitePressureMap, smul_apply, norm_smul, Complex.norm_real]
  · change Real.sqrt (finitePressureDensity.read (K.adjoint.comp K)).re ≤ _
    simpa only [zero_add, add_zero] using h.2

end QG.Scalar.Binding
