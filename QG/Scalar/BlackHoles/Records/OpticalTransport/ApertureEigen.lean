import QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureCompact
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! The finite spectral subspace used by the driven aperture. -/

noncomputable section

namespace QG.Scalar.Records

open QG.ScalarModel.BH.Driven MeasureTheory
open scoped InnerProductSpace

private theorem finite_orthonormal_of_totallyBounded {E I : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {v : I → E}
    (hv : Orthonormal ℂ v) (hb : TotallyBounded (Set.range v)) : Finite I := by
  obtain ⟨s, hs, hcover⟩ := Metric.totallyBounded_iff.mp hb (1 / 2) (by norm_num)
  have hcenter (i : I) : ∃ c : s, dist (v i) (c : E) < 1 / 2 := by
    have hi := hcover (Set.mem_range_self i)
    simp only [Set.mem_iUnion, Metric.mem_ball] at hi
    obtain ⟨c, hc, hd⟩ := hi
    exact ⟨⟨c, hc⟩, hd⟩
  choose c hc using hcenter
  have := hs.to_subtype
  apply Finite.of_injective c
  intro i j hij
  by_contra hne
  have hd : dist (v i) (v j) < 1 := by
    have hi := hc i
    have hj := hc j
    rw [hij] at hi
    have h := dist_triangle_right (v i) (v j) (c j : E)
    linarith
  rw [dist_eq_norm] at hd
  have h := norm_sub_sq (𝕜 := ℂ) (v i) (v j)
  rw [hv.1 i, hv.1 j, hv.2 hne, map_zero] at h
  nlinarith [norm_nonneg (v i - v j)]

/-- Every eigenspace at or above a positive real cutoff lies in the span of a finite
orthonormal family of eigenvectors at that cutoff. The family may be empty. -/
private theorem exists_orthonormal_threshold_basis {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (hT : IsCompactOperator T) (hSymm : T.IsSymmetric)
    {c : ℝ} (hc : 0 < c) :
    ∃ (n : ℕ) (v : Fin n → E) (r : Fin n → ℝ),
      Orthonormal ℂ v ∧ (∀ j, c ≤ r j ∧ T (v j) = (r j : ℂ) • v j) ∧
      ∀ (f : E) (eigenvalue : ℝ), c ≤ eigenvalue → T f = (eigenvalue : ℂ) • f →
        f ∈ Submodule.span ℂ (Set.range v) := by
  classical
  let P := {r : ℝ // c ≤ r}
  let W (r : P) := Module.End.eigenspace T.toLinearMap ((r : ℝ) : ℂ)
  have (r : P) : FiniteDimensional ℂ (W r) :=
    T.finite_dimensional_eigenspace hT _ (by exact_mod_cast (hc.trans_le r.property).ne')
  let b (r : P) := stdOrthonormalBasis ℂ (W r)
  let I := Σ r : P, Fin (Module.finrank ℂ (W r))
  let u (i : I) : E := (b i.1 i.2 : W i.1)
  have horth : Orthonormal ℂ u := by
    have hfamily := hSymm.orthogonalFamily_eigenspaces.comp
      (f := fun r : P => ((r : ℝ) : ℂ))
      (Complex.ofReal_injective.comp Subtype.val_injective)
    exact hfamily.orthonormal_sigma_orthonormal (fun r => (b r).orthonormal)
  have heig (i : I) : T (u i) = ((i.1 : ℝ) : ℂ) • u i :=
    Module.End.mem_eigenspace_iff.mp (b i.1 i.2).property
  have himage : Set.range u ⊆ T '' Metric.closedBall 0 c⁻¹ := by
    rintro _ ⟨i, rfl⟩
    have hpos := hc.trans_le i.1.property
    have hnz : ((i.1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    refine ⟨(((i.1 : ℝ) : ℂ)⁻¹) • u i, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hpos, horth.1 i, mul_one]
      exact inv_anti₀ hc i.1.property
    · rw [map_smul, heig, smul_smul, inv_mul_cancel₀ hnz, one_smul]
  have hclosure := (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap
    (inv_pos.mpr hc)).mp hT
  have : Finite I := finite_orthonormal_of_totallyBounded horth
    (hclosure.totallyBounded.subset (himage.trans subset_closure))
  let _ : Fintype I := Fintype.ofFinite I
  let e := (Fintype.equivFin I).symm
  let v := u ∘ e
  refine ⟨_, v, fun j => (e j).1, horth.comp e e.injective,
    fun j => ⟨(e j).1.property, heig (e j)⟩, ?_⟩
  intro f eigenvalue heigenvalue hf
  let r : P := ⟨eigenvalue, heigenvalue⟩
  let w : W r := ⟨f, Module.End.mem_eigenspace_iff.mpr hf⟩
  have hw := (b r).sum_repr_symm ((b r).repr w)
  rw [LinearIsometryEquiv.symm_apply_apply] at hw
  rw [← show (w : E) = f from rfl, ← hw]
  push_cast
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  apply Submodule.subset_span
  exact ⟨e.symm ⟨r, j⟩, by change u (e (e.symm ⟨r, j⟩)) = _; rw [e.apply_symm_apply]⟩

local notation "WaveL2" => (ℝ →₂[volume] ℂ)

/-- The driven aperture has a finite orthonormal family of eigenvectors with
eigenvalues at least one half, and its span contains every such eigenvector. -/
theorem aperture_eigenfamily {d : Mesh} {R : ℝ} (a : Aperture d R) :
    ∃ (n : ℕ) (f : Fin n → WaveL2),
      Orthonormal ℂ f ∧
      (∀ j, ∃ r ≥ (1 : ℝ) / 2, apertureOperator a (f j) = r • f j) ∧
      ∀ (v : WaveL2) (r : ℝ), (1 : ℝ) / 2 ≤ r →
        apertureOperator a v = r • v → v ∈ Submodule.span ℂ (Set.range f) := by
  have hSymm : (apertureOperator a).IsSymmetric := by
    intro f g
    change ⟪apertureOperator a f, g⟫_ℂ = ⟪f, apertureOperator a g⟫_ℂ
    rw [apertureOperator, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  obtain ⟨n, f, r, horth, heigen, hspan⟩ := exists_orthonormal_threshold_basis
    (apertureOperator a) (apertureOperator_isCompactOperator a) hSymm
    (c := 1 / 2) (by norm_num)
  refine ⟨n, f, horth, fun j => ⟨r j, (heigen j).1, ?_⟩, ?_⟩
  · have hj := (heigen j).2
    change apertureOperator a (f j) = (algebraMap ℝ ℂ (r j)) • f j at hj
    rwa [algebraMap_smul] at hj
  · intro v t ht hv
    apply hspan v t ht
    change apertureOperator a v = (algebraMap ℝ ℂ t) • v
    rwa [algebraMap_smul]

end QG.Scalar.Records
