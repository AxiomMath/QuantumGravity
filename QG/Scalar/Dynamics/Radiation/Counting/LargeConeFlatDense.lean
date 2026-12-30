import QG.Geometry.Constraints.FlatDirac
import QG.Scalar.Geometry.Dirichlet.RateSpace
import QG.Scalar.Geometry.Dirichlet.Auxiliary

/-! Dense range of the flat Pauli operator in the unweighted rate space. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel QG.Geometry QG.Approximation QG.Scalar.Geometry.Dirichlet
open private derivative_toSob from QG.Scalar.Geometry.Dirichlet.Auxiliary

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private theorem cone_rate_jet (o : Orders 2) :
    ∃ D : Sob 7 1 →L[ℝ] RealL2, ∀ f : Test,
      D (includeTest 7 1 f) = scalarL2 (testDerivatives (List.ofFn o.2) f) := by
  let a := List.ofFn o.2
  have ha : a.length ≤ 6 := by
    dsimp only [a]
    rw [List.length_ofFn]
    have h := o.1.isLt
    omega
  obtain ⟨E, hE⟩ := derivative_toSob (s := 6) (d := 1) a ha (by omega)
  refine ⟨sobL2 0 ∘L E, fun f => ?_⟩
  apply Lp.ext
  change ⇑((sobMemL2 (E (includeTest 7 1 f))).toLp _) =ᵐ[volume] _
  refine (sobMemL2 _).coeFn_toLp.trans ?_
  rw [hE, sobValue_test, ← testDerivatives_apply]
  exact ((testDerivatives a f).coeFn_toLp 2 volume).symm

private theorem cone_rate_embedding :
    ∃ R : Sob 7 1 →L[ℝ] Rate, ∀ f : Test, R (includeTest 7 1 f) = includeRate f := by
  classical
  choose D hD using cone_rate_jet
  let J : Sob 7 1 →L[ℝ] RateJets :=
    (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap ∘L ContinuousLinearMap.pi D
  have hJ (f : Test) : J (includeTest 7 1 f) = rateJets f := by
    apply PiLp.ext
    intro o
    exact hD o f
  have hMem (u : Sob 7 1) : J u ∈ rateSpace := by
    have hc : IsClosed (J ⁻¹' (rateSpace : Set RateJets)) :=
      (Submodule.isClosed_topologicalClosure _).preimage J.continuous
    apply closure_minimal _ hc (dense_tests 7 1 u)
    rintro _ ⟨f, rfl⟩
    change J (includeTest 7 1 f) ∈ rateSpace
    rw [hJ]
    exact (includeRate f).property
  exact ⟨J.codRestrict _ hMem, fun f => Subtype.ext (hJ f)⟩

/-- Schwartz spinors approximate the weighted inverse of each weighted test
source. The resulting Pauli images are dense in the unweighted rate space. -/
theorem cone_flat_dense :
    DenseRange (fun h : SpinIndex → ScalarCompletion 2 => fun r : SpinIndex => ∑ i : Axis, ∑ t : SpinIndex,
        pauli i r t • gradientRate i (h t)) := by
  obtain ⟨R, hR⟩ := cone_rate_embedding
  have hRDense : DenseRange R := by
    apply DenseRange.of_comp (g := includeTest 7 1)
    rw [show (R : Sob 7 1 → Rate) ∘ includeTest 7 1 = includeRate from funext hR]
    exact dense_rate
  let P : SobSpin 7 1 →L[ℝ] (SpinIndex → Rate) :=
    ContinuousLinearMap.piMap (fun _ : SpinIndex => R)
  have hP : DenseRange P := DenseRange.piMap (fun _ : SpinIndex => hRDense)
  have hDirac : Function.Surjective (flatDirac 7 0) :=
    fun g => ⟨diracInv 5 g, flatDirac_diracInv 5 g⟩
  let C := P ∘L flatDirac 7 0
  have hC : DenseRange C := hP.comp hDirac.denseRange P.continuous
  let I := Pi.map (fun _ : SpinIndex => includeTest 8 0)
  have hI : DenseRange I := DenseRange.piMap (fun _ : SpinIndex => dense_tests 8 0)
  have hTests := hC.comp hI C.continuous
  intro u
  refine closure_mono ?_ (hTests u)
  rintro _ ⟨f, rfl⟩
  refine ⟨fun t => includeScalar 2 (f t), ?_⟩
  funext r
  change (∑ i : Axis, ∑ t : SpinIndex, pauli i r t • gradientRate i (includeScalar 2 (f t))) =
    R (flatDirac 7 0 (I f) r)
  rw [flatDirac_apply]
  simp only [map_sum, map_smul, I, Pi.map_apply, sobDeriv_test, hR, gradientRate_test]

end QG.Scalar.Dynamics.Radiation
