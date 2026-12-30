import QG.Scalar.Measurements.Stations.InteriorDerivatives
import QG.Scalar.Measurements.Stations.MarkedRadius

/-! Interior fits using the direct comparison of the normalized affine marks. -/

noncomputable section

open Set
open scoped Classical NNReal

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H}

/-- Uniform interior fits from derivatives of the actual jets and the
clock and chart bounds on the moving closed radius intervals. -/
theorem exists_fitsInterior_of_marked_radius {K U : Set Four} {j : ℕ}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hScalar : ∀ θ : P.box, ContDiffOn ℝ j (P.D θ.val).field U)
    (hMetric : ∀ (θ : P.box) (i k : Index), ContDiffOn ℝ j (fun p => (P.D θ.val).g p i k) U)
    (hScalarParam : ∀ js : List Index, js.length ≤ j →
      ParameterDerivativeOn P.box K (fun θ => jet4 (P.D θ).field js))
    (hMetricParam : ∀ js : List Index, js.length ≤ j → ∀ i k : Index,
      ParameterDerivativeOn P.box K (fun θ => jet4 (fun p => (P.D θ).g p i k) js))
    {R k₀ : ℝ} {Lᵣ Lₐ L_q : ℝ≥0}
    (hR : ∀ θ : P.box, (P.D θ.val).rim ≤ R)
    (hRim : LipschitzOnWith Lᵣ (fun θ => (P.D θ).rim) P.box)
    (hk₀ : 0 < k₀)
    (hLower : ∀ θ : P.box, ∀ r ∈ Ioc 0 (P.D θ.val).rim, k₀ ≤ (P.D θ.val).k (0, r))
    (hAffine : LipschitzOnWith Lₐ (fun a : Param × ℝ => (P.D a.1).affine a.2) (priorRadiusPairs P))
    (hChart : LipschitzOnWith L_q (fun a : Param × ℝ => (P.D a.1).q (0, a.2)) (priorRadiusPairs P))
    (C : ℝ) :
    ∃ B > (0 : ℝ), ∀ {N : ℕ} {L C' : ℝ} (T : PilotPlan w P N L C') (β : P.box)
      (σ : State x.H), C' ≤ C → Accuracy T β σ →
        fitsInterior T σ β K j (B * (N : ℝ)^(-4 : ℤ)) := by
  obtain ⟨_, _, hMarks⟩ := exists_marks_lipschitz hR hRim hk₀ hLower hAffine hChart
  obtain ⟨_, hA⟩ :=
    exists_interiorLipschitz_of_jet_derivatives hK hScalarParam hMetricParam hMarks
  exact exists_fitsInterior_of_lipschitz hU hKU hScalar hMetric hA C

end QG.Scalar.Measurements.Stations
