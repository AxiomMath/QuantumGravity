import QG.Scalar.Fields.Peierls.WaitAuxiliaryEulerBridge

/-! The compact homogeneous Euler comparison implies the strong auxiliary Hessian equation. -/

noncomputable section

open Filter MeasureTheory
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

/-- Once the compact Euler derivative has been proved zero, the comparison
annihilates the auxiliary tests in the actual spatial action Hessian. The
dense compact tests then give the homogeneous strong equation. -/
theorem stationarySlice_auxiliary_hessian_of_compact_homogeneous {c : Constants}
    (B : StationaryEnergy c) {y v : Amp} (hy : inBall B.radius y)
    (hys : SmoothEnergy y) (hv : SmoothEnergy v) (w : Auxiliary 2)
    (hw : ∀ f ∈ auxFields (realizeAux w), ∀ n : ℕ, ContDiff ℝ n f)
    (t : ℝ) :
    let a := B.w (coordinates 2 y)
    (∀ b : TestAux, compactAux b → ∃ (g : ℝ → Metric4) (φ : ℝ → Function4) (W : ℝ → Source),
      CompactAuxiliaryADMFirstVariation c y v a w b g φ W t ∧
      HasDerivAt (fun s : ℝ => ∫ r, compactEulerPairDensity c g φ W t (s,r)) 0 0) →
    ∀ u : Auxiliary 2, fderiv ℝ (fderiv ℝ B.A) (coordinates 2 y,a) (coordinates 2 v,w) (0,u) = 0 := by
  intro a hADM
  let P : FieldInput := (coordinates 2 y,a)
  have hB (b : TestAux) (hb : compactAux b) :
      fderiv ℝ (fderiv ℝ B.A) P (coordinates 2 v,w) (0,includeAux 2 b) = 0 := by
    obtain ⟨g,φ,W,hCmp,hEuler⟩ := hADM b hb
    have hBase := (B.constrained y hy hys).1
    have hAction := compactAuxiliaryActionDerivative_hasDerivAt B hys hv (B.graph_in_action y hy)
      (fun f hf => (hBase.regular f hf).1) hw hb
    change _ at hAction
    have hTotal := hAction.fun_add hEuler
    simpa only [add_zero] using hTotal.unique hCmp
  let H := fderiv ℝ (fderiv ℝ B.A) P
  let L := (H (coordinates 2 v,w)).comp (ContinuousLinearMap.inr ℝ Phase (Auxiliary 2))
  have hEq (b : {b : TestAux // compactAux b}) :
      L (includeAux 2 b.val) = (0 : Auxiliary 2 →L[ℝ] ℝ) (includeAux 2 b.val) := hB b.val b.property
  exact congrFun ((dense_includeCompactAux 2).equalizer L.continuous continuous_zero (funext hEq))

end QG.Scalar.Fields
