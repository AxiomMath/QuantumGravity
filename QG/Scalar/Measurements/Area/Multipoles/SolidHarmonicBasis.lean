import QG.Scalar.Measurements.Area.Focusing.FischerDecomposition
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Completeness and Parseval for the actual solid-angle harmonics. -/

noncomputable section

open Filter MeasureTheory MvPolynomial QG.ScalarModel
open scoped Topology InnerProductSpace ENNReal

namespace QG.Scalar.Laboratory

open QG.Scalar.Barriers

local instance solidHarmonicBasisFiniteSolid : IsFiniteMeasure solid := by
  unfold solid
  infer_instance

local instance solidHarmonicBasisCompactAngle : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

/-- Restriction of Cartesian polynomials to the sphere of unit vectors. -/
def restrictSpherePolynomial : CartesianPolynomial →ₐ[ℝ] C(Angle, ℝ) where
  toFun P := ⟨fun n => polynomialFunction P n.val,
    (polynomialFunction_contDiff P 0).continuous.comp continuous_subtype_val⟩
  map_one' := by ext n; exact map_one (MvPolynomial.eval _)
  map_mul' P Q := by ext n; exact map_mul (MvPolynomial.eval _) _ _
  map_zero' := by
    ext n
    exact map_zero (MvPolynomial.eval (fun i => n.val i))
  map_add' P Q := by ext n; exact map_add (MvPolynomial.eval _) _ _
  commutes' r := by ext n; exact MvPolynomial.eval_C _

private theorem restrictSpherePolynomial_radius : restrictSpherePolynomial radiusSquared = 1 := by
  ext n
  have h : (‖n.val‖ : ℝ) = 1 := mem_sphere_zero_iff_norm.mp n.property
  change MvPolynomial.eval (fun i => n.val i) radiusSquared = 1
  rw [radiusSquared, map_sum]
  simp only [map_pow, eval_X]
  rw [← EuclideanSpace.real_norm_sq_eq n.val, h, one_pow]

/-- Index by degree and magnetic number, excluding any repeated species copies. -/
abbrev SolidHarmonicIndex := Σ l : ℕ, Fin (2*l+1)

/-- Continuous scalar harmonic actually used by the canonical face reads. -/
def solidHarmonic (i : SolidHarmonicIndex) : C(Angle, ℝ) :=
  restrictSpherePolynomial (normalizedHarmonicPolynomial i.1 i.2).val.val

theorem solidHarmonic_apply (i : SolidHarmonicIndex) (n : Angle) :
    solidHarmonic i n = modes.Y i.1 i.2 n.val := rfl

private def solidHarmonicSpan : Submodule ℝ C(Angle, ℝ) :=
  Submodule.span ℝ (Set.range solidHarmonic)

private theorem restrict_harmonic_mem_span {l : ℕ} (P : HarmonicPolynomial l) :
    restrictSpherePolynomial P.val.val ∈ solidHarmonicSpan := by
  let incl : HarmonicPolynomial l →ₗ[ℝ] C(Angle,ℝ) :=
    restrictSpherePolynomial.toLinearMap.comp
      ((homogeneousSubmodule Axis ℝ l).subtype.comp (homogeneousLaplacian l).ker.subtype)
  have he (i : Fin (2*l+1)) : incl (normalizedHarmonicBasis l i) = solidHarmonic ⟨l,i⟩ := rfl
  change incl P ∈ solidHarmonicSpan
  rw [← (normalizedHarmonicBasis l).sum_repr P, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul, he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨l,i⟩,rfl⟩)

private theorem restrict_homogeneous_mem_span (l : ℕ) :
    ∀ P : CartesianPolynomial, P.IsHomogeneous l →
      restrictSpherePolynomial P ∈ solidHarmonicSpan := by
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro P hP
    by_cases hsmall : l < 2
    · obtain ⟨H,hH⟩ := harmonicPolynomial_of_degree_lt_two hsmall P hP
      rw [← hH]
      exact restrict_harmonic_mem_span H
    · have hl : l-2+2 = l := by omega
      obtain ⟨H,Q,hQ,hEq⟩ := homogeneous_fischer_split (l-2) P (hl ▸ hP)
      rw [hEq, map_add, map_mul, restrictSpherePolynomial_radius, one_mul]
      exact solidHarmonicSpan.add_mem (restrict_harmonic_mem_span H)
        (ih (l-2) (by omega) Q hQ)

private theorem restrict_polynomial_mem_span (P : CartesianPolynomial) :
    restrictSpherePolynomial P ∈ solidHarmonicSpan := by
  rw [← sum_homogeneousComponent P, map_sum]
  apply Submodule.sum_mem
  intro i _
  exact restrict_homogeneous_mem_span i _ (homogeneousComponent_isHomogeneous i P)

private theorem polynomial_sphere_separates : restrictSpherePolynomial.range.SeparatesPoints := by
  intro x y hxy
  have hn : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
  obtain ⟨i,hi⟩ : ∃ i : Axis, x.val i ≠ y.val i := by
    by_contra! h
    apply hn
    apply (WithLp.equiv 2 (Axis → ℝ)).injective
    exact _root_.funext h
  refine ⟨_, ⟨restrictSpherePolynomial (MvPolynomial.X i), ⟨_, rfl⟩, rfl⟩, ?_⟩
  change MvPolynomial.eval (fun k => x.val k) (MvPolynomial.X i) ≠
    MvPolynomial.eval (fun k => y.val k) (MvPolynomial.X i)
  simpa only [eval_X] using hi

/-- The real harmonics span a uniformly dense subspace of continuous
functions on the unit sphere. -/
theorem solidHarmonic_continuous_dense_span :
    solidHarmonicSpan.topologicalClosure = ⊤ := by
  apply top_unique
  intro f _
  have hpoly : (restrictSpherePolynomial.range : Set C(Angle,ℝ)) ⊆ solidHarmonicSpan := by
    rintro _ ⟨p,rfl⟩
    exact restrict_polynomial_mem_span p
  exact closure_mono hpoly
    (ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints _ polynomial_sphere_separates f)

/-- The normalized canonical harmonics in the solid-angle Hilbert space. -/
def solidHarmonicLp (i : SolidHarmonicIndex) : Lp ℝ 2 solid :=
  ContinuousMap.toLp 2 solid ℝ (solidHarmonic i)

/-- Completeness in solid-angle L², with the actual canonical normalization. -/
theorem solidHarmonicLp_dense_span :
    (Submodule.span ℝ (Set.range solidHarmonicLp)).topologicalClosure = ⊤ := by
  let T : C(Angle, ℝ) →L[ℝ] Lp ℝ 2 solid := ContinuousMap.toLp 2 solid ℝ
  have hmap : solidHarmonicSpan.map T.toLinearMap = Submodule.span ℝ (Set.range solidHarmonicLp) := by
    rw [solidHarmonicSpan, Submodule.map_span, ← Set.range_comp]
    rfl
  have hT := ContinuousMap.toLp_denseRange ℝ solid ℝ (p := 2) ENNReal.ofNat_ne_top
  apply top_unique
  intro f _
  change f ∈ closure (Submodule.span ℝ (Set.range solidHarmonicLp) : Set (Lp ℝ 2 solid))
  refine closure_minimal ?_ isClosed_closure (hT f)
  rintro _ ⟨g, rfl⟩
  have hg : g ∈ closure (solidHarmonicSpan : Set C(Angle, ℝ)) := by
    change g ∈ solidHarmonicSpan.topologicalClosure
    rw [solidHarmonic_continuous_dense_span]
    exact Submodule.mem_top
  have h := mem_closure_image (T.continuous.continuousAt (x := g)) hg
  change T g ∈ (solidHarmonicSpan.map T.toLinearMap).topologicalClosure at h
  rwa [hmap] at h

/-- The real Hilbert pairing agrees with the solid-angle integral on
continuous representatives. -/
theorem solid_inner_toLp (f g : C(Angle, ℝ)) :
    ⟪ContinuousMap.toLp 2 solid ℝ f, ContinuousMap.toLp 2 solid ℝ g⟫_ℝ =
      ∫ n : Angle, f n * g n ∂solid := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) solid f,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) solid g] with n hf hg
  rw [hf, hg]
  exact mul_comm _ _

theorem solidHarmonicLp_orthonormal : Orthonormal ℝ solidHarmonicLp := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  have hinner : ⟪solidHarmonicLp i,solidHarmonicLp j⟫_ℝ =
      ∫ n : Angle, modes.Y i.1 i.2 n.val * modes.Y j.1 j.2 n.val ∂solid := by
    exact solid_inner_toLp _ _
  rw [hinner, modes.orthogonal]
  obtain ⟨i, ii⟩ := i
  obtain ⟨j, jj⟩ := j
  by_cases hij : i = j
  · subst j
    simp [Fin.val_inj]
  · have hne : (⟨i,ii⟩ : SolidHarmonicIndex) ≠ ⟨j,jj⟩ :=
      fun h => hij (congrArg Sigma.fst h)
    simp [hij,hne]

/-- Hilbert basis on the actual canonical sphere and solid-angle measure. -/
def solidHarmonicHilbertBasis : HilbertBasis SolidHarmonicIndex ℝ (Lp ℝ 2 solid) :=
  HilbertBasis.mk solidHarmonicLp_orthonormal solidHarmonicLp_dense_span.ge

@[simp] theorem solidHarmonicHilbertBasis_apply (i : SolidHarmonicIndex) :
    solidHarmonicHilbertBasis i = solidHarmonicLp i :=
  congrFun (HilbertBasis.coe_mk _ _) i

/-- The real bilinear Parseval expansion in the canonical modes. -/
theorem solidHarmonic_parseval (f g : Lp ℝ 2 solid) :
    (∑' i, ⟪f,solidHarmonicLp i⟫_ℝ * ⟪solidHarmonicLp i,g⟫_ℝ) = ⟪f,g⟫_ℝ := by
  simpa only [solidHarmonicHilbertBasis_apply] using
    solidHarmonicHilbertBasis.tsum_inner_mul_inner f g

end QG.Scalar.Laboratory
