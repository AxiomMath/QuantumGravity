import QG.Registration.Complement

/-! Fixed bases for conjugate-linear involutive isometries. -/

noncomputable section

open TopologicalSpace
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration.RegisteredLineRealBasis

set_option autoImplicit false

/-- A conjugation on a separable infinite-dimensional complex Hilbert space
fixes an orthonormal Hilbert basis indexed by the naturals. -/
theorem exists_fixed_natBasis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [SeparableSpace E] (M : E →SL[starRingEnd ℂ] E)
    (hM : Function.Involutive M) (hanti : ∀ u v, ⟪M u, M v⟫_ℂ = conj ⟪u, v⟫_ℂ)
    (hinf : ¬FiniteDimensional ℂ E) :
    ∃ b : HilbertBasis ℕ ℂ E, ∀ n, M (b n) = b n := by
  classical
  let := InnerProductSpace.rclikeToReal ℂ E
  let R : Submodule ℝ E :=
    { carrier := {x | M x = x}
      zero_mem' := map_zero M
      add_mem' := fun {x y} hx hy => by
        change M x = x at hx
        change M y = y at hy
        change M (x + y) = x + y
        rw [map_add, hx, hy]
      smul_mem' := fun r x hx => by
        change M x = x at hx
        change M ((r : ℂ) • x) = (r : ℂ) • x
        rw [map_smulₛₗ, Complex.conj_ofReal, hx] }
  have hclosedR : IsClosed (R : Set E) := isClosed_eq M.continuous continuous_id
  let : CompleteSpace R := hclosedR.completeSpace_coe
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℝ R
  let v : ι → E := fun i => b i
  have hfix (i : ι) : M (v i) = v i := (b i).property
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    have hconj := hanti (v i) (v j)
    rw [hfix, hfix] at hconj
    have hre : ((⟪v i, v j⟫_ℂ).re : ℂ) = ⟪v i, v j⟫_ℂ :=
      RCLike.conj_eq_iff_re.mp hconj.symm
    have hb := (orthonormal_iff_ite.mp b.orthonormal) i j
    change (⟪v i, v j⟫_ℂ).re = if i = j then 1 else 0 at hb
    rw [← hre, hb]
    split_ifs <;> norm_num
  let S := (Submodule.span ℂ (Set.range v)).topologicalClosure
  have hR (x : R) : (x : E) ∈ S := by
    have hd := b.dense_span
    have hle :
        (Submodule.span ℝ (Set.range (⇑b))).topologicalClosure ≤
          (S.restrictScalars ℝ).comap R.subtype := by
      apply Submodule.topologicalClosure_minimal
      · apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
      · exact (Submodule.isClosed_topologicalClosure _).preimage continuous_subtype_val
    rw [hd] at hle
    exact hle (Submodule.mem_top)
  have hS : ⊤ ≤ S := by
    intro x _
    have ha : M (x + M x) = x + M x := by rw [map_add, hM, add_comm]
    have hb : M (Complex.I • (x - M x)) = Complex.I • (x - M x) := by
      rw [map_smulₛₗ, Complex.conj_I, map_sub, hM, neg_smul, ← smul_neg, neg_sub]
    have h₁ := hR ⟨x + M x, ha⟩
    have h₂ := S.smul_mem (-Complex.I) (hR ⟨Complex.I • (x - M x), hb⟩)
    change (-Complex.I) • (Complex.I • (x - M x)) ∈ S at h₂
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h₂
    have hx := S.smul_mem ((1 / 2 : ℂ)) (S.add_mem h₁ h₂)
    change (1 / 2 : ℂ) • ((x + M x) + (x - M x)) ∈ S at hx
    convert hx using 1
    module
  let c := HilbertBasis.mk hv hS
  have hc : ⇑c = v := HilbertBasis.coe_mk hv hS
  have : Countable ι := QG.Registration.countableBasisIndex c
  have : Infinite ι := by
    constructor
    intro hfin
    let _ := Fintype.ofFinite ι
    exact hinf c.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  let e : ℕ ≃ ι := Classical.choice inferInstance
  have he := c.orthonormal.comp e e.injective
  have hd : ⊤ ≤ (Submodule.span ℂ (Set.range (c ∘ e))).topologicalClosure := by
    rw [e.surjective.range_comp, c.dense_span]
  refine ⟨HilbertBasis.mk he hd, ?_⟩
  intro n
  rw [show ⇑(HilbertBasis.mk he hd) = c ∘ e from HilbertBasis.coe_mk he hd]
  simp only [Function.comp_apply, hc, hfix]

end QG.Scalar.Integration.RegisteredLineRealBasis
