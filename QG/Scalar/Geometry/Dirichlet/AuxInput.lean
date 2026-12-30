import QG.Scalar.Geometry.Dirichlet.ScalarApprox
import QG.Scalar.Geometry.Dirichlet.PerturbKernel

/-! Scalar components and canonical coordinates of the strong auxiliary space. -/

noncomputable section
open MeasureTheory
open scoped BoundedContinuousFunction

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation QG.Canonical SmallBranch

set_option synthInstance.maxSize 2048

private def scalarComponentsTest : (Axis → Test) →L[ℝ] (Axis → ScalarCompletion 2) :=
  ContinuousLinearMap.pi fun i => includeScalar 2 ∘L ContinuousLinearMap.proj i

private theorem dense_scalarComponentsTest : DenseRange scalarComponentsTest := by
  exact DenseRange.piMap (fun _ : Axis => dense_scalar 2)

private def assembledVectorJets : (Axis → ScalarCompletion 2) →L[ℝ] Jets 2 :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun a : Orders 2 =>
      longitudinalL2 ∘L (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi fun ij : Axis × Axis =>
          PiLp.proj 2 (fun _ : Axis × Axis => RealL2) (𝕜 := ℝ) (ij.1, 0) ∘L
            PiLp.proj 2 (fun _ : Orders 2 => TensorL2) (𝕜 := ℝ) a ∘L
              (scalarSpace 2).subtypeL ∘L ContinuousLinearMap.proj ij.2

private theorem assembledVectorJets_test (Y : Axis → Test) :
    assembledVectorJets (scalarComponentsTest Y) = vectorJets 2 Y := rfl

private theorem assembledVectorJets_mem (u : Axis → ScalarCompletion 2) :
    assembledVectorJets u ∈ vectorSpace 2 := by
  refine DenseRange.induction_on dense_scalarComponentsTest u ?_ ?_
  · exact (Submodule.isClosed_topologicalClosure _).preimage assembledVectorJets.continuous
  · intro Y
    rw [assembledVectorJets_test]
    exact (includeVector 2 Y).property

/-- Assemble the three scalar components of a strong vector field. -/
def assembleVector : (Axis → ScalarCompletion 2) →L[ℝ] VectorField 2 :=
  assembledVectorJets.codRestrict _ assembledVectorJets_mem

theorem assembleVector_test (Y : Axis → Test) :
    assembleVector (fun i => includeScalar 2 (Y i)) = includeVector 2 Y :=
  Subtype.ext (assembledVectorJets_test Y)

@[simp] theorem vectorComponent_assembleVector (u : Axis → ScalarCompletion 2) (i : Axis) :
    vectorComponent i (assembleVector u) = u i := by
  have h := dense_scalarComponentsTest.equalizer
    ((vectorComponent i).continuous.comp assembleVector.continuous)
    (continuous_apply i) (show (fun u => vectorComponent i (assembleVector u)) ∘ scalarComponentsTest =
      (fun u => u i) ∘ scalarComponentsTest from funext fun Y => by
        change vectorComponent i (assembleVector (fun j => includeScalar 2 (Y j))) = includeScalar 2 (Y i)
        rw [assembleVector_test, vectorComponent_test])
  exact congrFun h u

@[simp] theorem assembleVector_vectorComponent (u : VectorField 2) :
    assembleVector (fun i => vectorComponent i u) = u := by
  have hc : Continuous (fun v : VectorField 2 => assembleVector (fun i => vectorComponent i v)) :=
    assembleVector.continuous.comp (continuous_pi fun i => (vectorComponent i).continuous)
  have h := (dense_vector 2).equalizer hc continuous_id (funext fun Y => by
    change assembleVector (fun i => vectorComponent i (includeVector 2 Y)) = includeVector 2 Y
    simp_rw [vectorComponent_test, assembleVector_test])
  exact congrFun h u

/-- The scalar projection corresponding to a physical auxiliary slot. -/
def slot : AuxiliarySlot → Auxiliary 2 →L[ℝ] ScalarCompletion 2
  | (false, none) => .fst ℝ _ _ ∘L .fst ℝ _ _
  | (false, some i) => vectorComponent i ∘L .snd ℝ _ _ ∘L .fst ℝ _ _
  | (true, none) => .fst ℝ _ _ ∘L .snd ℝ _ _
  | (true, some i) => vectorComponent i ∘L .snd ℝ _ _ ∘L .snd ℝ _ _

/-- The bounded continuous representatives of the eight auxiliary fields. -/
def realizeAux (p : Auxiliary 2) : Aux :=
  let value i := ⇑(scalarDerivativeBCF [] (by simp) (slot i p))
  ((value (false, none), fun i => value (false, some i)),
    value (true, none), fun i => value (true, some i))

@[simp] theorem auxiliarySlot_realizeAux (p : Auxiliary 2) (i : AuxiliarySlot) :
    auxiliarySlot (realizeAux p) i = ⇑(scalarDerivativeBCF [] (by simp) (slot i p)) := by
  rcases i with ⟨(_ | _), (_ | _)⟩ <;> rfl

def testSlot (i : AuxiliarySlot) (p : TestAux) : Test :=
  match i with
  | (false, none) => p.1.1
  | (false, some j) => p.1.2 j
  | (true, none) => p.2.1
  | (true, some j) => p.2.2 j

theorem slot_test (i : AuxiliarySlot) (p : TestAux) :
    slot i (includeAux 2 p) = includeScalar 2 (testSlot i p) := by
  rcases i with ⟨(_ | _), (_ | j)⟩
  · rfl
  · exact vectorComponent_test j p.1.2
  · rfl
  · exact vectorComponent_test j p.2.2

@[simp] theorem realizeAux_test (p : TestAux) : realizeAux (includeAux 2 p) = testAux p := by
  have hv (i : AuxiliarySlot) :
      ⇑(scalarDerivativeBCF [] (by simp) (slot i (includeAux 2 p))) = (testSlot i p : Function3) :=
    (congrArg (fun u : ScalarCompletion 2 => ⇑(scalarDerivativeBCF [] (by simp) u)) (slot_test i p)).trans
      (scalarDerivativeBCF_test [] (by simp) (testSlot i p))
  exact Prod.ext (Prod.ext (hv (false, none)) (funext fun j => hv (false, some j)))
    (Prod.ext (hv (true, none)) (funext fun j => hv (true, some j)))

/-- Translate the order in `auxFields` into the potential and multiplier slots. -/
def coordinateSlot (i : Fin 8) : AuxiliarySlot :=
  ![(false, none), (true, none), (false, some 0), (false, some 1), (false, some 2),
    (true, some 0), (true, some 1), (true, some 2)] i

theorem auxiliarySlot_coordinateSlot (a : Aux) (i : Fin 8) :
    auxiliarySlot a (coordinateSlot i) = (auxFields a)[i.val]?.getD 0 := by
  fin_cases i <;> rfl

theorem coordinateSlot_surjective : Function.Surjective coordinateSlot := by
  rintro ⟨(_ | _), (_ | i)⟩
  · exact ⟨0, rfl⟩
  · fin_cases i
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
  · exact ⟨1, rfl⟩
  · fin_cases i
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨7, rfl⟩

/-- Ordered spatial derivatives in the canonical small-branch coordinates. -/
def strongCoordinates : Auxiliary 2 →L[ℝ] AuxPhase :=
  ContinuousLinearMap.pi fun p : AuxCoordinate =>
    scalarDerivativeL2 (List.ofFn p.2.2) (by simp) (by simp) ∘L
      slot (coordinateSlot p.1)

theorem strongCoordinates_test (p : TestAux) :
    strongCoordinates (includeAux 2 p) = auxCoordinates (testAux p) := by
  ext q : 1
  simp only [strongCoordinates, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply]
  rw [slot_test]
  have hd : derivative (testAux p) q =
      spatialDerivative (testSlot (coordinateSlot q.1) p) (List.ofFn q.2.2) := by
    rw [derivative, ← auxiliarySlot_coordinateSlot]
    generalize coordinateSlot q.1 = i
    rcases i with ⟨(_ | _), (_ | _)⟩ <;> rfl
  have hL := scalarDerivativeL2_test_ae (List.ofFn q.2.2) (by simp)
    (by simp) (testSlot (coordinateSlot q.1) p)
  have hm : MemLp (derivative (testAux p) q) 2 volume := by
    rw [hd, ← testDerivatives_apply]
    exact (testDerivatives _ _).memLp 2 volume
  rw [auxCoordinates, dite_eq_left hm]
  exact Lp.ext (hL.trans ((Filter.EventuallyEq.of_eq hd.symm).trans hm.coeFn_toLp.symm))

end QG.Scalar.Geometry.Dirichlet
