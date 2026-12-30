import QG.Scalar.Geometry.Spacetime.AttachedRestartSection
import QG.Scalar.Geometry.Spacetime.VerticalBoundaryODE

/-! The local compatible comparison required at the spacelike restart. -/

noncomputable section
open Set Matrix
open scoped ContDiff

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment Gauge

/-- The single remaining local restart supplier. It receives the matched
spacelike section, the forward comparison's vertical transport state,
and a continuous local extension of the reverse comparison. -/
def CompatibleRestartAtSection (c : Constants) : Prop :=
  ∀ {A B : Wait} {O O' : Set Space3} {σ : SliceIdentification O O'}
    (F : Identification A B σ),
    MarkedCausalControl (c := c) A → MarkedCausalControl (c := c) B →
    (∀ q : Four, q.1 ∈ A.times → ∃ (h : Mat3) (N : ℝ) (V : Space3),
      h.PosDef ∧ 0 < N ∧ A.metric q = assemble h N (fun j => V j)) →
    (∀ q : Four, q.1 ∈ B.times → ∃ (h : Mat3) (N : ℝ) (V : Space3),
      h.PosDef ∧ 0 < N ∧ B.metric q = assemble h N (fun j => V j)) →
    ∀ {W W' : Set Four} {H K : Four → Four} {V : Four → VerticalState},
      IsOpen W → IsOpen W' → W ⊆ A.domain O → W' ⊆ B.domain O' → MapsTo H W W' →
      ContDiffOn ℝ ∞ H W → EqOn H F.toFun (W ∩ F.source) →
      ContinuousOn K W' → EqOn K F.invFun (W' ∩ F.target) →
      ContinuousOn V W → EqOn H (fun q => (V q).2.1) W →
      EqOn V (fun q => (q,H q,jacobian H q)) (W ∩ closure F.source) →
      (∀ s r, (s,r) ∈ W →
        HasDerivAt (fun t => V (t,r)) (verticalTransportField A B (V (s,r))) s) →
      ∀ {z : Four} {S : Set Space3} {f : Space3 → ℝ},
        z ∈ W → (z,H z) ∈ pairedExterior F → IsUnit (jacobian H z).det →
        IsOpen S → z.2 ∈ S → ContDiffOn ℝ ∞ f S → f z.2 = z.1 →
        (∀ x ∈ S, (f x,x) ∈ W ∩ closure F.source ∧ ∀ v : Space3, v ≠ 0 →
          0 < metricPair (A.metric (f x,x)) (fderiv ℝ f x v,v) (fderiv ℝ f x v,v)) →
        (let R := flattenRestartGraph f
         (commonSliceCoordinates S).matches
           (boundarySliceData (pullMetric R A.metric) (A.scalar ∘ R) 0)
           (boundarySliceData (pullMetric (H ∘ R) B.metric) (B.scalar ∘ H ∘ R) 0)) →
        ∃ P : OpenComparison A B, z ∈ P.source ∧ P.toFun z = H z ∧
          (OpenComparison.ofIdentification F).Compatible P ∧
          P.source ⊆ A.domain O ∧ P.target ⊆ B.domain O' ∧
          (∀ p ∈ P.source, ∀ w : Four, 0 ≤ w.1 → metricPair (A.metric p) w w ≤ 0 →
            0 ≤ (fderiv ℝ P.toFun p w).1) ∧
          (∀ p ∈ P.target, ∀ w : Four, 0 ≤ w.1 → metricPair (B.metric p) w w ≤ 0 →
            0 ≤ (fderiv ℝ P.invFun p w).1)

end QG.Scalar.Geometry
