import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryPackedRead
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalAllowedSamples
import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningPhysicalReduction

/-! The total ordinary momentum cut on the original packed insertion. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition
open QG.Canonical.PolygonView
open QG.Canonical.BH.IdleLaw (Opening Feed Live polygonMeasure places)
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalStationaryInsertionMomentum

open PhysicalPolygonRead (Base Coefficients Insertion OrderedEq coordinatesOnly orderedWave ordered_sampling chart_factor_pos chart_pull_ae)
open PhysicalAllowedSamples (inserted_momentum)
open QG.Scalar.Binding
open QG.Scalar.Integration (PhysicalPolygonReadData registeredStationaryCoefficient
  registeredStationaryPlaces_iff)
open private momentumCut from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockAngularActions
open private coordinates_qmp from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonLinearity

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {s : QG.ScalarModel.BH.IdleLaw.Setting} {P : Opening B s}

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

/-- The residual event uses mass-normalized Cartesian coordinates for
both summands and converts the sum to the ordinary charge units. -/
def residualEvent (c : Constants) (U : Set Space3) (p : Space3) : Set Space3 :=
  (fun q : Space3 => (c.hbar / c.length) • (p + q)) ⁻¹' U

theorem residualEvent_measurable {U : Set Space3} (hU : MeasurableSet U) (p : Space3) :
    MeasurableSet (residualEvent c U p) :=
  (show Measurable (fun q : Space3 => (c.hbar / c.length) • (p + q)) by fun_prop) hU

/-- Equality with the row-dependent residual projection in the original
Haar times three Cartesian coefficient measure. -/
def CoefficientMomentum (U : Set Space3) (V V' : Coefficients P) : Prop :=
  ∀ᵐ q ∂polygonMeasure P.frame.μ,
    V' q = RowMomentum.cut x (residualEvent c U q.2.1) (V q)

/-- On the original ordered wave, the ordinary spectral cut selects the
sum of the carrier-row momentum and the entire residual momentum. -/
theorem orderedWave_momentum (K : PhysicalPolygonReadData P)
    {U : Set Space3} (hU : MeasurableSet U) (v : x.H.E) (odd : Bool) :
    ∀ᵐ a ∂rows P.frame.μ odd, a ∈ P.polygonChart.domain odd →
      ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ j τ,
        orderedWave odd n (momentumCut U v) (P.polygonChart.momenta a) k j τ =
        if Body.momentum c k ∈ residualEvent c U a.momentum then
          orderedWave odd n v (P.polygonChart.momenta a) k j τ else 0 := by
  let V := (fun q : Space3 => (c.hbar / c.length) • q) ⁻¹' U
  have hV : MeasurableSet V := (measurable_const_smul (c.hbar / c.length)) hU
  have hCut : RowMomentum.cut x V = momentumCut U :=
    BindingFirstCopies.momentum_cut_eq x U
  have h (n : ℕ) := Measure.ae_ae_of_ae_prod
    ((ordered_sampling c odd n (P.polygonChart.momenta '' P.polygonChart.domain odd)).ae
      (RowMomentum.cut_wave x hV (16 + scalarCount odd + n) v))
  have hall := ae_all_iff.mpr h
  refine (chart_pull_ae P.polygonChart (K.coordinates.jacobianMeasurable odd) hall).mono ?_
  intro a ha hd n
  filter_upwards [ha hd n] with k hk j τ
  have he := congrFun hk (insertSpins odd τ j)
  rw [← hCut]
  by_cases hm : Body.momentum c k ∈ residualEvent c U a.momentum
  · have hm' : Body.momentum c (insertMomenta c odd (P.polygonChart.momenta a) k) ∈ V := by
      rw [inserted_momentum P.polygonChart hd k]
      exact hm
    rw [ite_eq_left hm]
    simpa only [ite_eq_left hm', orderedWave] using he
  · have hm' : Body.momentum c (insertMomenta c odd (P.polygonChart.momenta a) k) ∉ V := by
      rw [inserted_momentum P.polygonChart hd k]
      exact hm
    rw [ite_eq_right hm]
    simpa only [ite_eq_right hm', orderedWave, Pi.zero_apply] using he

/-- The physical momentum cut intertwines two actual packed slot
vectors when their coefficient rows satisfy the residual cut identity. -/
theorem slotInsertion_momentum (K : PhysicalPolygonReadData P)
    {U : Set Space3} (hU : MeasurableSet U) (z : Slot) (u u' : (K.insertion.space z).E)
    (hRead : CoefficientMomentum U (K.insertion.read z u) (K.insertion.read z u')) :
    momentumCut U (K.insertion.slotInsertion z u) = K.insertion.slotInsertion z u' := by
  let E := K.embedding
  let v := E.includePacked z u
  let v' := E.includePacked z u'
  have hv := E.packedPut z u
  have hv' := E.packedPut z u'
  rw [← hv, ← hv']
  have hOcc : PhysicalPolygonRead.IsOccupied P.polygonChart (momentumCut U (E.put z v)) := by
    intro n
    filter_upwards [E.occupied z v n, x.F.particles _ (measurable_snd hU) n (E.put z v)]
      with k hok hcut σ hne
    apply hok σ
    intro hzero
    apply hne
    rw [hcut]
    split_ifs
    · exact hzero
    · rfl
  apply K.coordinates.determines _ _ hOcc (E.occupied z v')
  apply PhysicalPolygonRead.orderedMomentumEq_of_rows P.polygonChart
  intro odd
  have hRead' : CoefficientMomentum U (E.read z v) (E.read z v') := by
    rw [E.packedRead, E.packedRead]
    exact hRead
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  filter_upwards [orderedWave_momentum K hU (E.put z v) odd,
    E.coefficient odd z v, E.coefficient odd z v',
    E.offArm odd z v, E.offArm odd z v', (coordinates_qmp (μ := P.frame.μ) odd).ae hRead']
    with a hcut hco hco' hoff hoff' hrow ha n
  by_cases harm : P.polygonChart.armAt a.shape = arm z
  · have hrow' : E.read z v' (coordinatesOnly a) =
        RowMomentum.cut x (residualEvent c U a.momentum) (E.read z v (coordinatesOnly a)) :=
      hrow
    filter_upwards [hcut ha n, hco ha harm n, hco' ha harm n,
      RowMomentum.cut_wave x (residualEvent_measurable (c := c) hU a.momentum) n
        (E.read z v (coordinatesOnly a))] with k hk hc hc' hr j τ
    apply smul_right_injective (M := ℂ) (chart_factor_pos (c := c) P.polygonChart ha n).ne'
    dsimp only
    rw [hk, hc' j τ, hrow']
    have hj := congrFun hr j
    by_cases hmem : Body.momentum c k ∈ residualEvent c U a.momentum
    · rw [ite_eq_left hmem, hj, ite_eq_left hmem]
      exact hc j τ
    · rw [ite_eq_right hmem, hj, ite_eq_right hmem]
      simp
  · filter_upwards [hcut ha n, hoff ha harm n, hoff' ha harm n] with k hk hz hz' j τ
    simp [hk j τ, hz j τ, hz' j τ]

end QG.Scalar.Microscopic.PhysicalStationaryInsertionMomentum
