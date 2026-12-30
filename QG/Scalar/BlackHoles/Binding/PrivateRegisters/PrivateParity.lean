import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSign
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Quantitative selection of one physical scalar parity on a finite-dimensional source. -/

noncomputable section

open QG.ScalarModel
open scoped InnerProductSpace

namespace QG.Scalar.Binding.PrivateParity

private theorem norm_sq_orthogonal_sum {ι E : Type} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (z : ι → E) (h : ∀ i j, i ≠ j → ⟪z i, z j⟫_ℂ = 0) :
    ‖∑ i, z i‖ ^ 2 = ∑ i, ‖z i‖ ^ 2 := by
  classical
  suffices ∀ I : Finset ι, ‖∑ i ∈ I, z i‖ ^ 2 = ∑ i ∈ I, ‖z i‖ ^ 2 from this _
  intro I
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
      have horth : ⟪z i, ∑ j ∈ I, z j⟫_ℂ = 0 := by
        rw [inner_sum]
        exact Finset.sum_eq_zero fun j hj => h i j (fun hEq => hi (hEq ▸ hj))
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
      simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth

private theorem image_of_basis_subset {H : Hilbert} {n : ℕ}
    (S : Submodule ℂ H.E) [FiniteDimensional ℂ S] (P : Op H)
    (b : OrthonormalBasis (Fin n) ℂ S) (I : Finset (Fin n))
    (horth : ∀ i j, i ≠ j → ⟪P (b i : S), P (b j : S)⟫_ℂ = 0)
    (hnorm : ∀ i ∈ I, (1 / 2 : ℝ) ≤ ‖P (b i : S)‖ ^ 2) :
    ∃ T : Submodule ℂ H.E, FiniteDimensional ℂ T ∧ Module.finrank ℂ T = I.card ∧
      ∀ v ∈ T, ∃ u ∈ S, P u = v ∧ ‖u‖ ≤ 2 * ‖v‖ := by
  classical
  let R := Submodule.span ℂ (I.image b : Set S)
  let B : OrthonormalBasis I ℂ R := OrthonormalBasis.span b.orthonormal I
  have hB (i : I) : (B i : S) = b i :=
    OrthonormalBasis.span_apply b.orthonormal I i
  let f : R →ₗ[ℂ] H.E := (P.toLinearMap.comp S.subtype).comp R.subtype
  have hf (i : I) : f (B i) = P (b i : S) := by
    change P ((B i : S) : H.E) = _
    rw [hB]
  have hlower (w : R) : ‖w‖ ≤ 2 * ‖f w‖ := by
    have hfw : f w = ∑ i, B.repr w i • f (B i) := by
      conv_lhs => rw [← B.sum_repr w]
      simp only [map_sum, map_smul]
    have hsq : ‖f w‖ ^ 2 = ∑ i : I, ‖B.repr w i‖ ^ 2 * ‖f (B i)‖ ^ 2 := by
      rw [hfw, norm_sq_orthogonal_sum]
      · simp only [norm_smul, mul_pow]
      · intro i j hij
        rw [inner_smul_left, inner_smul_right, hf, hf,
          horth i j (fun h => hij (Subtype.ext h)), mul_zero, mul_zero]
    have hw : ‖w‖ ^ 2 = ∑ i : I, ‖B.repr w i‖ ^ 2 := by
      rw [← B.repr.norm_map w, EuclideanSpace.norm_sq_eq]
    have hb : (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ ‖f w‖ ^ 2 := by
      rw [hw, hsq, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [mul_comm (1 / 2 : ℝ), hf]
      exact mul_le_mul_of_nonneg_left (hnorm i i.property) (sq_nonneg _)
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2 * ‖f w‖)).mp
    nlinarith [sq_nonneg ‖f w‖]
  have hinj : Function.Injective f := by
    intro u v huv
    apply sub_eq_zero.mp
    have h := hlower (u - v)
    rw [map_sub, huv, sub_self, norm_zero, mul_zero] at h
    exact norm_le_zero_iff.mp h
  refine ⟨f.range, inferInstance, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_eq_card_basis B.toBasis,
      Fintype.card_coe]
  · intro v hv
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hv
    exact ⟨((w : S) : H.E), (w : S).property, rfl, hlower w⟩

/-- One of the physical scalar parity projections maps a subspace of at least
half the original rank injectively, with inverse norm at most two on its image. -/
theorem select_parity (x : Realized c) (S : Submodule ℂ x.H.E) [FiniteDimensional ℂ S] :
    ∃ (e : Bool) (T : Submodule ℂ x.H.E), FiniteDimensional ℂ T ∧
      Module.finrank ℂ S ≤ 2 * Module.finrank ℂ T ∧
      ∀ v ∈ T, ∃ u ∈ S, RowSign.parity x.θ.boundary.symmetry e u = v ∧ ‖u‖ ≤ 2 * ‖v‖ := by
  classical
  let P := RowSign.parity x.θ.boundary.symmetry
  let U (e : Bool) : S →L[ℂ] x.H.E := (P e).comp S.subtypeL
  let A : S →ₗ[ℂ] S := ((U true).adjoint.comp (U true)).toLinearMap
  have hA : A.IsSymmetric := by
    intro u v
    change ⟪(U true).adjoint (U true u), v⟫_ℂ = ⟪u, (U true).adjoint (U true v)⟫_ℂ
    rw [(U true).adjoint_inner_left, (U true).adjoint_inner_right]
  let b := hA.eigenvectorBasis rfl
  let eigenvalue := hA.eigenvalues rfl
  let n := Module.finrank ℂ S
  have hgram (i j : Fin n) :
      ⟪U true (b i), U true (b j)⟫_ℂ = (eigenvalue j : ℂ) * if i = j then 1 else 0 := by
    calc
      _ = ⟪b i, A (b j)⟫_ℂ := ((U true).adjoint_inner_right _ _).symm
      _ = _ := by
        rw [show A (b j) = (eigenvalue j : ℂ) • b j from hA.apply_eigenvectorBasis rfl j,
          inner_smul_right, b.inner_eq_ite]
  have hprojected (e : Bool) (u v : S) :
      ⟪U e u, U e v⟫_ℂ = ⟪(u : x.H.E), U e v⟫_ℂ := by
    have he := RowSign.parity_isStarProjection x.θ.boundary.symmetry e
    have hid (z : x.H.E) : P e (P e z) = P e z :=
      congrArg (fun T : Op x.H => T z) he.isIdempotentElem.eq
    change ⟪P e u, P e v⟫_ℂ = ⟪(u : x.H.E), P e v⟫_ℂ
    rw [← (P e).adjoint_inner_right, show (P e).adjoint = P e from he.isSelfAdjoint, hid]
  have hsplit (u v : S) : ⟪U false u, U false v⟫_ℂ + ⟪U true u, U true v⟫_ℂ = ⟪u, v⟫_ℂ := by
    rw [hprojected false, hprojected true, ← inner_add_right]
    have hsum : P false v + P true v = (v : x.H.E) :=
      congrArg (fun T : Op x.H => T v) (RowSign.parity_sum x.θ.boundary.symmetry)
    change ⟪(u : x.H.E), P false v + P true v⟫_ℂ = ⟪(u : x.H.E), (v : x.H.E)⟫_ℂ
    rw [hsum]
  have horthTrue (i j : Fin n) (hij : i ≠ j) : ⟪U true (b i), U true (b j)⟫_ℂ = 0 := by
    rw [hgram, ite_eq_right hij, mul_zero]
  have horthFalse (i j : Fin n) (hij : i ≠ j) : ⟪U false (b i), U false (b j)⟫_ℂ = 0 := by
    have h := hsplit (b i) (b j)
    rwa [horthTrue i j hij, add_zero, b.inner_eq_ite, ite_eq_right hij] at h
  have hSelf {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (z : E) :
      (⟪z, z⟫_ℂ).re = ‖z‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) z
  have hsqTrue (i : Fin n) : ‖U true (b i)‖ ^ 2 = eigenvalue i := by
    simpa only [ite_true, mul_one, Complex.ofReal_re, hSelf] using congrArg Complex.re (hgram i i)
  have hsqFalse (i : Fin n) : ‖U false (b i)‖ ^ 2 = 1 - eigenvalue i := by
    have h := congrArg Complex.re (hsplit (b i) (b i))
    simp only [Complex.add_re, hSelf, hsqTrue i, b.orthonormal.norm_eq_one i, one_pow] at h
    linarith
  let Itrue := (Finset.univ : Finset (Fin n)).filter (fun i => (1 / 2 : ℝ) ≤ eigenvalue i)
  let Ifalse := (Finset.univ : Finset (Fin n)).filter (fun i => ¬ (1 / 2 : ℝ) ≤ eigenvalue i)
  have hcard : Itrue.card + Ifalse.card = n := by
    simpa only [Itrue, Ifalse, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (fun i => (1 / 2 : ℝ) ≤ eigenvalue i)
  by_cases hlarge : Ifalse.card ≤ Itrue.card
  · have hnorm (i : Fin n) (hi : i ∈ Itrue) : (1 / 2 : ℝ) ≤ ‖U true (b i)‖ ^ 2 := by
      rw [hsqTrue]
      exact (Finset.mem_filter.mp hi).2
    obtain ⟨T, hT, hrank, hpreimage⟩ :=
      image_of_basis_subset S (P true) b Itrue horthTrue hnorm
    refine ⟨true, T, hT, ?_, hpreimage⟩
    change n ≤ 2 * Module.finrank ℂ T
    omega
  · have hnorm (i : Fin n) (hi : i ∈ Ifalse) : (1 / 2 : ℝ) ≤ ‖U false (b i)‖ ^ 2 := by
      have hlt : eigenvalue i < (1 / 2 : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hi).2
      rw [hsqFalse]
      linarith
    obtain ⟨T, hT, hrank, hpreimage⟩ :=
      image_of_basis_subset S (P false) b Ifalse horthFalse hnorm
    refine ⟨false, T, hT, ?_, hpreimage⟩
    change n ≤ 2 * Module.finrank ℂ T
    omega

end QG.Scalar.Binding.PrivateParity
