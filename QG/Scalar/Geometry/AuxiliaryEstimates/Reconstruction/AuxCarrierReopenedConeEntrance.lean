import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedFourierReceiver
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutEinsteinCone
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferConstraintProjection

/-! The complete physical first jet of the reopened reduced limit on its entrance buffer. -/

noncomputable section
open Filter MeasureTheory Matrix Set QG.ScalarModel QG.Canonical
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.Scalar.Geometry.ADM QG.Scalar.Geometry.Gauge
open private shiftOf_differentiableAt from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutConstraintTrace

/-- The common localized Fourier readouts identify the full metric and scalar
first jet, with the reduced solution at elapsed time zero. -/
theorem CarrierReopenedFourierEntrance.matchingJet_of_readouts
    {c : Constants} {Q t τ θ : ℝ} {v : CarrierData}
    {Z : ℝ → Development} {a : ℝ → Aux} {B W : ℝ≥0∞}
    (E : CarrierReopenedFourierEntrance c Q t τ v Z a B W)
    {F : Development} {x : Space3}
    {A : ReducedComponent → ModeDensity} {D : ReducedRate → ModeDensity}
    (hConfig : ∀ j, carrierField F j (0,x) = (evalMode Q (A j) θ x).re)
    (hRate : ∀ k : ReducedRate, d4 (carrierField F k.2) k.1 (0,x) =
      (evalMode Q (D k) θ x).re)
    (hA : ∀ j, evalMode Q (A j) θ x = (carrierField (E.extension θ) j (τ,x) : ℂ))
    (hD : ∀ k : ReducedRate, evalMode Q (D k) θ x =
      (d4 (carrierField (E.extension θ) k.2) k.1 (τ,x) : ℂ)) :
    CarrierCauchyJetEq F (E.extension θ) (0,x) (τ,x) := by
  have hValue (j : ReducedComponent) :
      carrierField F j (0,x) = carrierField (E.extension θ) j (τ,x) := by
    rw [hConfig, hA, Complex.ofReal_re]
  have hDerivative (k : Index) (j : ReducedComponent) :
      d4 (carrierField F j) k (0,x) = d4 (carrierField (E.extension θ) j) k (τ,x) := by
    rw [hRate (k,j), hD, Complex.ofReal_re]
  refine ⟨Matrix.ext fun i j => ?_, hValue (.inr ()), fun k => Matrix.ext fun i j => ?_,
    fun k => hDerivative k (.inr ())⟩
  · exact sub_left_injective (hValue (.inl (i,j)))
  · simpa only [carrierField, Sum.elim_inl, matrixD_apply, d4, fderiv_sub_const]
      using hDerivative k (.inl (i,j))

/-- Wave gauge only depends on the complete coordinate first jet. -/
theorem CarrierCauchyJetEq.waveGauge_iff {F G : Development} {p q : Four}
    (h : CarrierCauchyJetEq F G p q) : waveGauge F.1 p ↔ waveGauge G.1 q := by
  have hD (k i j : Index) : d4 (fun r => F.1 r i j) k p = d4 (fun r => G.1 r i j) k q := by
    simpa only [matrixD_apply] using congrArg (fun M : Tensor => M i j) (h.2.2.1 k)
  simp only [waveGauge, connection, h.1, hD]

/-- The four canonical constraint slots read the same on the local matched
slice. For the differentiated shift in the momentum use the spatial germ. -/
theorem CarrierReopenedFourierEntrance.constraintSlots_of_matchingJet_on
    {c : Constants} {Q t τ θ : ℝ} {v : CarrierData}
    {Z : ℝ → Development} {a : ℝ → Aux} {B W : ℝ≥0∞}
    (E : CarrierReopenedFourierEntrance c Q t τ v Z a B W)
    {F : Development} {O : Set Space3} (hO : IsOpen O)
    (hMatch : ∀ x ∈ O, CarrierCauchyJetEq F (E.extension θ) (0,x) (τ,x))
    (hDiff : ∀ x ∈ O, ∀ i : Axis, DifferentiableAt ℝ (fun p => shiftOf (F.1 p) i) (0,x))
    {x : Space3} (hx : x ∈ O) :
    spatialBlock (F.1 (0,x)) = (reopenedOfferValues c v (Z θ) t (a θ) x).metric ∧
    densitized c F.1 (0,x) = (reopenedOfferRates c v (Z θ) t (a θ) x).momentum ∧
    F.2 (0,x) = reopenedOfferScalar v (Z θ) t x ∧
    scalarPi F (0,x) = (reopenedOfferRates c v (Z θ) t (a θ) x).scalarMomentum := by
  let G := E.extension θ
  have h := hMatch x hx
  have hV (k i : Axis) :
      d4 (fun p => shiftOf (F.1 p) i) k.succ (0,x) =
        d4 (fun p => shiftOf (G.1 p) i) k.succ (τ,x) := by
    have hPos : (spatialBlock (G.1 (τ,x))).PosDef := by
      change (offerDensityValues G (τ,x)).metric.PosDef
      rw [(E.adm_read θ x).1]
      have hHalf : ((1/2 : ℝ) • (1 : Mat3)).PosDef :=
        Matrix.PosDef.one.smul (by norm_num)
      simpa only [sub_add_cancel] using (E.metric_margin θ x).add hHalf
    have hDiffG := shiftOf_differentiableAt
      (fun j k => (E.metric_smooth θ j k).contDiffAt.of_le (by decide)) hPos i
    rw [d4_space (hDiff x hx i), d4_space hDiffG]
    have hNear : (fun y => shiftOf (F.1 (0,y)) i) =ᶠ[𝓝 x] (fun y => shiftOf (G.1 (τ,y)) i) :=
      Filter.mem_of_superset (hO.mem_nhds hx) fun y hy => congrArg (fun M : Tensor => shiftOf M i) (hMatch y hy).1
    exact congrArg (fun L : Space3 →L[ℝ] ℝ => L (axis k)) hNear.fderiv_eq
  have hD (k i j : Index) : d4 (fun p => F.1 p i j) k (0,x) =
      d4 (fun p => G.1 p i j) k (τ,x) := by
    simpa only [matrixD_apply] using congrArg (fun M : Tensor => M i j) (h.2.2.1 k)
  have hK : Kslice F.1 (0,x) = Kslice G.1 (τ,x) := by
    simp only [Kslice, h.1, hD, hV, G]
  have hMom : densitized c F.1 (0,x) = densitized c G.1 (τ,x) := by
    simp only [densitized, h.1, hK, G]
  have hPi : scalarPi F (0,x) = scalarPi G (τ,x) := by
    simp only [scalarPi, h.1, h.2.2.2, G]
  exact ⟨(congrArg spatialBlock h.1).trans (congrArg DensityValues.metric (E.adm_read θ x).1),
    hMom.trans (congrArg DensityRates.momentum (E.adm_read θ x).2),
    h.2.1.trans ((E.jet θ).scalar x),
    hPi.trans (congrArg DensityRates.scalarMomentum (E.adm_read θ x).2)⟩

end QG.Scalar.Geometry.AuxiliaryPrice
