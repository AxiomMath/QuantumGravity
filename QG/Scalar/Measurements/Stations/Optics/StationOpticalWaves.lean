import QG.Scalar.Measurements.Stations.Optics.StationOpticalTerms
import QG.Scalar.Measurements.Stations.Optics.StationOpticalCurve
import QG.Scalar.Measurements.Stations.Optics.StationOpticalCuts

/-! The optical equation supplies one Ward family with affine readings on all marked cuts. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Laboratory
open QG.Scalar.Barriers (modes)
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false

/-- The same optical points and original metric variation give the probes on
the closed cone away from the centre. The chart can exceed either marked cut. -/
def StationOpticalWard {c : Constants} {x : Realized c} (e : Canonical.Background x)
    {χ : Test} (hχ : Completion χ) (θ : Param) (z : Label) (τ d t : ℝ)
    (F : QuotientPoint → QuotientPoint) (u v : QuotientPoint → ℝ)
    (W : Label → ModeIndex → QuotientPoint → ℝ) : Prop :=
  ∃ (P : SeedDiamondRawInputs e z τ d) (hz : Seed c χ θ z)
      (Q : QuotientPoint → QuotientPoint),
    StationProbeChart P d t Q u v ∧
    ∀ p : QuotientPoint, t ≤ p.1 → p.1+p.2 ≤ d → 0 < p.2 →
      P.q (Q p) = F p ∧ ∀ w m, m.type = .odd →
        let D := P.realize hχ hz
        W w m p = stationProbeCurl D modes m (faceWardVariation D w).1 (Q p)

theorem StationOpticalSlice.waves {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ ε : ℝ} {F : QuotientPoint → QuotientPoint}
    (A : StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
      (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)) F)
    {χ : Test} {θ : Param} (hχ : Completion χ) (hz : Seed c χ θ z)
    (hReg : ∀ t ∈ Ioo (-τ) τ, Canonical.Regular e [(z,t)])
    {b : ℝ} {D : Canonical.Null.Diamond e b z} (S : FacePastSphericalFields D)
    (hSlab : D.slab = Ioo (-τ) τ)
    (hE : ∀ {q : ℝ} (D' : Canonical.Null.Diamond e q z), D'.slab = Ioo (-τ) τ →
      Nonempty (StationEquatorFamily D'))
    {d t : ℝ} (hd : 0 < d) (ht : t ≤ 0) (he : d-t < ε) (he' : 2*d < ε)
    {u v : QuotientPoint → ℝ} (hu : ContDiffOn ℝ ∞ u (stationOpticalSquare ε))
    (hv : ContDiffOn ℝ ∞ v (stationOpticalSquare ε))
    (hUV : stationOpticalEquation e z ε F u v) :
    ∃ W : Label → ModeIndex → QuotientPoint → ℝ, StationWaveWard d t u v W ∧
      StationOpticalWard e hχ θ z τ d t F u v W ∧
      ∀ {a : ℝ} (D₀ : Canonical.Null.Diamond e a z), a ≤ d →
        (∃ P₀ : SeedDiamondRawInputs e z τ a, P₀.realize hχ hz = D₀) →
        (∀ m ∈ Icc 0 D₀.rim, D₀.q (0,m) ∈ Icc 0 (2*a) ×ˢ Icc 0 a) →
        ∀ {C : ℝ} (V : Inverse modes D₀ true C), StationWaveReading V (stationProbeFace D₀) →
          ∃ X : ℝ → ℝ, StationWaveCone 0 a D₀.B X u v ∧
            StationWaveReading V (stationWaveFace a X W) ∧
            ∀ x ∈ Icc 0 a, X (D₀.affine (stationOpticalRadius e z F (a-x,x))) = x := by
  obtain ⟨P,hq,hProbe⟩ := A.probe hχ hz hReg S hSlab hd ht he hUV
  obtain ⟨E⟩ := hE (P.realize hχ hz) rfl
  obtain ⟨W,hWard,hCurl,hCuts⟩ := A.cuts hχ hz ht he' hu hv hq E hProbe
  refine ⟨W,hWard,⟨P,hz,_,hProbe,?_⟩,?_⟩
  · intro p hDate hSum hr
    refine ⟨?_,fun w m hm => hCurl w m hm p hDate hSum hr⟩
    have hp : p ∈ stationOpticalSquare ε :=
      ⟨⟨by linarith,by linarith⟩,⟨(neg_lt_zero.mpr A.width).trans hr,by linarith⟩⟩
    rw [hq,← A.clock p hp]
    exact A.recover (A.image p hp) d
  intro a D₀ ha hRaw hArc C V hRead
  obtain ⟨P₀,rfl⟩ := hRaw
  obtain ⟨E₀⟩ := hE (P₀.realize hχ hz) rfl
  exact hCuts P₀ ha hArc E₀ V hRead

end QG.Scalar.Measurements.Stations
