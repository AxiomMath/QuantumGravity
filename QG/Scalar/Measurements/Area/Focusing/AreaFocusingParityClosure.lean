import QG.Scalar.Measurements.Area.Focusing.AreaFocusingConstantParity

/-! Reduce the full tensor Parseval basis to the coordinate recurrence. -/

noncomputable section

open Filter MeasureTheory MvPolynomial Set
open QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private tensorMode tensorMode_entry_continuous from QG.Scalar.Measurements.Area.Focusing.AreaFocusingAngular
open private TensorEntries matrixEntries tensorField from QG.Scalar.Measurements.Area.Focusing.AreaFocusingHilbertParseval
open private focusingTensorProjectPoint_smul
  matrixEntries_focusingTensorMatrix from QG.Scalar.Measurements.Area.Focusing.AreaFocusingTensorProjection
open private matrixEntriesLinear from QG.Scalar.Measurements.Area.Focusing.AreaFocusingConstantParity

local instance focusingParityClosureFinite : IsFiniteMeasure solid := by
  unfold solid
  infer_instance

local instance focusingParityClosureCompact : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

/-- Each coordinate times an original scalar, polar or odd mode is an
exact finite combination of the same modes on the unit sphere. -/
def FocusingParityCoordinateExpansion : Prop :=
  ∀ i : Axis, ∀ j : ModeIndex, ∃ (s : Finset ModeIndex) (q : ModeIndex → ℝ),
    ∀ n : Angle, n.val i • tensorMode modes j n = ∑ k ∈ s, q k • tensorMode modes k n

private def tensorParitySpan : Submodule ℝ (Angle → Mat3) :=
  Submodule.span ℝ (range (tensorMode modes))

private def multCoordinate (i : Axis) : (Angle → Mat3) →ₗ[ℝ] (Angle → Mat3) where
  toFun T n := n.val i • T n
  map_add' T U := funext fun n => smul_add (n.val i) (T n) (U n)
  map_smul' b T := by
    ext n a j
    simp only [RingHom.id_apply, Pi.smul_apply, smul_comm (n.val i) b]

private theorem multCoordinate_mem (h : FocusingParityCoordinateExpansion)
    (i : Axis) {T : Angle → Mat3} (hT : T ∈ tensorParitySpan) :
    multCoordinate i T ∈ tensorParitySpan := by
  have hsub : tensorParitySpan ≤ tensorParitySpan.comap (multCoordinate i) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    obtain ⟨s,q,hq⟩ := h i j
    have heq : multCoordinate i (tensorMode modes j) = ∑ k ∈ s, q k • tensorMode modes k := by
      funext n
      rw [Finset.sum_apply]
      exact hq n
    change multCoordinate i (tensorMode modes j) ∈ tensorParitySpan
    rw [heq]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k,rfl⟩)
  exact hsub hT

private theorem polynomial_times_mem (h : FocusingParityCoordinateExpansion)
    {T : Angle → Mat3} (hT : T ∈ tensorParitySpan) (P : CartesianPolynomial) :
    (fun n : Angle => polynomialFunction P n.val • T n) ∈ tensorParitySpan := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa only [polynomialFunction, eval_C, ← Pi.smul_def] using Submodule.smul_mem _ a hT
  | add P Q hP hQ =>
    simpa only [polynomialFunction, map_add, add_smul, ← Pi.add_def] using
      Submodule.add_mem _ hP hQ
  | mul_X P i hP =>
    simpa only [multCoordinate, LinearMap.coe_mk, AddHom.coe_mk, polynomialFunction,
      map_mul, eval_X, mul_comm, smul_smul] using multCoordinate_mem h i hP

private theorem projectedConstant_mem (u : TensorEntries) :
    (fun n : Angle => focusingTensorMatrix (focusingTensorProjectPoint n u)) ∈ tensorParitySpan := by
  obtain ⟨q,hq⟩ := focusingTensorProjectPoint_const_polarQuadrupole u
  have heq : (fun n : Angle => focusingTensorMatrix (focusingTensorProjectPoint n u)) =
      ∑ j : Fin 5, q j • tensorMode modes (polarQuadrupoleMode j) := by
    funext n
    rw [hq n, Finset.sum_apply]
    simp [tensorMode, polarQuadrupoleMode]
  rw [heq]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨polarQuadrupoleMode j,rfl⟩)

private theorem focusingModeLp_ae (j : ModeIndex) :
    (↑(focusingTensorModeLp modes j : Lp TensorEntries 2 solid) : Angle → TensorEntries)
      =ᵐ[solid] fun n => matrixEntries (tensorMode modes j n) :=
  ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) solid
    (tensorField (tensorMode modes j) (tensorMode_entry_continuous modes j))

/-- The coordinate recurrence on the original modes suffices for full
parity completeness in the canonical solid-angle tensor (L^2) space.
The proof puts every projected polynomial tensor coordinate in the
algebraic parity span before taking the (L^2) closure. -/
theorem focusingTensorModeLp_dense_of_coordinate_expansion
    (h : FocusingParityCoordinateExpansion) :
    (Submodule.span ℝ (range (focusingTensorModeLp modes))).topologicalClosure = ⊤ := by
  apply (focusingTensorModeLp_dense_iff_coordinates modes).mpr
  intro i j
  let u := EuclideanSpace.single i (1 : ℝ)
  let P := (normalizedHarmonicPolynomial j.1 j.2).val.val
  let F (n : Angle) := polynomialFunction P n.val • focusingTensorMatrix (focusingTensorProjectPoint n u)
  have hF : F ∈ tensorParitySpan := polynomial_times_mem h (projectedConstant_mem u) P
  classical
  obtain ⟨q,hq⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hF
  change q.sum (fun k c => c • tensorMode modes k) = F at hq
  let U := ∑ k ∈ q.support, q k • focusingTensorModeLp modes k
  have hU : U ∈ Submodule.span ℝ (range (focusingTensorModeLp modes)) :=
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k,rfl⟩)
  have hEq : focusingProjectedScalarCoordinate i j = U := by
    apply Subtype.ext
    unfold U
    simp only [Submodule.coe_sum,Submodule.coe_smul]
    apply Lp.ext
    let m (k : ModeIndex) := (focusingTensorModeLp modes k : Lp TensorEntries 2 solid)
    have hTerm : ∀ᵐ n ∂solid, ∀ k ∈ q.support,
        (q k • m k) n = q k • matrixEntries (tensorMode modes k n) := by
      have hEach (k : q.support) : ∀ᵐ n ∂solid,
          (q k • m k) n = q k • matrixEntries (tensorMode modes k n) := by
        filter_upwards [Lp.coeFn_smul (q k) (m k), focusingModeLp_ae k] with n hs hf
        exact hs.trans (congrArg (q k • ·) hf)
      exact (ae_all_iff.mpr hEach).mono fun n hn k hk => hn ⟨k,hk⟩
    filter_upwards [focusingProjectedScalarCoordinate_ae i j,
      Lp.coeFn_finsetSum q.support (fun k => q k • m k),hTerm] with n hn hSum hTerms
    change _ = (∑ k ∈ q.support, q k • m k) n
    rw [hn, focusingTensorProjectPoint_smul, hSum, Finset.sum_apply]
    have hpoint := congrFun hq n
    change (∑ k ∈ q.support, q k • tensorMode modes k) n = F n at hpoint
    rw [Finset.sum_apply] at hpoint
    have hMapped := congrArg matrixEntriesLinear hpoint
    simp only [map_sum] at hMapped
    rw [Finset.sum_congr rfl (fun k hk => hTerms k hk)]
    have hResult : matrixEntriesLinear (F n) =
        modes.Y j.1 j.2 n.val • focusingTensorProjectPoint n u := by
      change matrixEntriesLinear (polynomialFunction P n.val •
        focusingTensorMatrix (focusingTensorProjectPoint n u)) = _
      rw [map_smul]
      congr 1
    exact hResult.symm.trans hMapped.symm
  rw [hEq]
  exact Submodule.le_topologicalClosure _ hU

end QG.Scalar.Laboratory
