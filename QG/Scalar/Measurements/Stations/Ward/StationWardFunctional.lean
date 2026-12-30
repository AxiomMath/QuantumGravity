import QG.Scalar.Measurements.Stations.Ward.StationWardCompatible
import QG.Scalar.Measurements.Stations.Ward.StationWardCutList
import QG.Scalar.Measurements.Stations.Ward.StationWardSingleLoad
import QG.Scalar.Measurements.Stations.Ward.StationWardLoadedForce
import QG.Scalar.Measurements.Stations.Ward.StationWardLinearCut
import QG.Scalar.Measurements.Area.Traces.Approx

/-! Each actual spacetime reading is a real-linear distribution of finite
order. The order may depend on the mark and precedes all the probes. -/

noncomputable section

open Filter Metric MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Interval Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

open scoped InnerProductSpace
open QG.Scalar.Geometry.Dirichlet (StationaryEnergy)
open Barriers (modes)

open private energy_weight from QG.Scalar.Measurements.Area.Traces.Approx

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

/-- On either quadrature of a single annular source, test the advanced
wave against the given master field on the larger physical cone. -/
theorem StationRankBox.wardFunctional (R : StationRankBox D B) (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    {M : ℝ} (hM : 1 ≤ M) (bound : C.CanonicalBound M)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    {δ : ℝ} (hδ : δ ∈ Ioc 0 e.small) (htime : τ ≤ e.time/δ)
    (A : StationProbeBox B δ) (hH : FlightWardOn (B.D θ) hχ θ τ H)
    {T h : ℝ} (ht : 0 < T) (hT : T < h) (hb : h < b)
    {ψ : QuotientPoint → ℝ} (cut : StationWaveWindow 0 T h ψ) :
    ∃ j : ℕ, ∀ (i : ModeIndex × ℤ) (y : Lp ℂ 2 (volume : Measure ℝ)), StationWaveAnnular y →
      ∀ P ∈ ({Complex.re,Complex.im} : Set (ℂ → ℝ)), ∃ (L : Amp → ℝ) (K : ℝ), 0 ≤ K ∧
        (∀ f, Annular f → ∀ g, Annular g → ∀ t : ℝ, L (f + t • g) = L f + t * L g) ∧
        (∀ f, Annular f → |L f| ≤ K * xNorm j f) ∧
        ∀ f, Annular f → ∀ Z, C.MasterRead f Z →
          L f = P (stationWaveSignal T ψ (Z i.1) i.2 y) := by
  classical
  have htb := hT.trans hb
  have wide : StationWaveWindow 0 T b ψ :=
    ⟨cut.smooth,cut.compact,cut.bound,fun q hq =>
      let ⟨ha,hl,hr⟩ := cut.support q hq
      ⟨ha,hl,hr.trans hb⟩⟩
  obtain ⟨j,K,hK,linear⟩ := R.wardLinear hθ C hM bound E hLift hRadius hδ htime A hH
  refine ⟨j+1,?_⟩
  intro i y hy P hp
  let I : Finset (ModeIndex × ℤ) := {i}
  let J := I.image Prod.fst
  obtain ⟨S,Q,ho,_,_,split⟩ := stationModePairs J
  obtain ⟨w,hw,off,_⟩ := stationWardPolynomial ht htb hb cut I (fun _ => y) (fun _ => hy)
  obtain ⟨⟨Y⟩,hf,hs,hf₀⟩ := R.loadedForce hθ C (ht.trans hT) hb cut J w (fun j => (hw j).1)
    (fun j => (hw j).2.1) off P hp
  obtain ⟨L,lin,price,read⟩ := linear S Q ho _ (R.advancedClosure hθ C Y hb S Q ho)
  refine ⟨L,K * ‖Y.cut S Q‖ * Real.sqrt c.hbar,by positivity,lin,?_,?_⟩
  · intro f hu
    have upper := (energy_weight c (xWeight_annular_amp hu (j+1))).2
    exact (price f hu).trans ((mul_le_mul_of_nonneg_left upper (by positivity :
      0 ≤ K * ‖Y.cut S Q‖)).trans_eq (mul_assoc ..).symm)
  · intro f hu Z hZ
    obtain ⟨_,X,hX,matchX⟩ := hZ.compatible hu
    rw [read f hu _ (hX S Q), R.masterList hθ C ht htb hb Y J S Q ho split hf hs hf₀ X Z matchX]
    exact (hZ.singleLoad ht htb wide i y w (fun j => (hw j).2.2) P hp).symm

end QG.Scalar.Measurements.Stations
