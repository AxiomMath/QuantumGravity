import QG.Scalar.Measurements.Stations.Optics.StationLowPullback
import QG.Scalar.Measurements.Stations.Optics.StationLowDivision
import QG.Scalar.Measurements.Stations.Optics.StationLowRadial
import QG.Scalar.Measurements.Stations.Optics.StationLowIdentification

/-! One set of smooth signed factors for all physical radii and clock translations. -/

noncomputable section

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry (EinsteinFlow)
open PilotGrazingAmbient PilotGrazingNewtonMargin
open private rimStrengthToAmplitude from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm
open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {a τ b δ : ℝ} {J : Param × QuotientPoint → QuotientPoint}

/-- The signed parameters, clock and areal radius vary independently. -/
abbrev stationLowRegion (a δ : ℝ) :=
  ball (((0,a) : Param),(0:ℝ)) δ ×ˢ Ioo (-δ) δ

/-- The two scalar partials have one amplitude factor. The dipole pivot
has two amplitude factors and five radius factors on this same product. -/
structure StationLowFactors (e : Canonical.Background x) (χ : Test)
    (τ a δ : ℝ) (J : Param × QuotientPoint → QuotientPoint) where
  width : 0 < δ
  k : (Param × ℝ) × ℝ → ℝ
  F : (Param × ℝ) × ℝ → ℝ
  U : (Param × ℝ) × ℝ → ℝ
  W : (Param × ℝ) × ℝ → ℝ
  metric : ContDiffOn ℝ ∞ k (stationLowRegion a δ)
  radial : ContDiffOn ℝ ∞ F (stationLowRegion a δ)
  clock : ContDiffOn ℝ ∞ U (stationLowRegion a δ)
  pivot : ContDiffOn ℝ ∞ W (stationLowRegion a δ)
  read : ∀ {θ : Param} {z : Label} {b σ : ℝ} (P : SeedDiamondRawInputs e z τ b),
    z = seedLabel c χ θ →
    let y := rimStrengthToAmplitude c θ
    y.1 ≠ 0 → (∀ p, P.q p = J (y,p.1+σ,p.2)) →
    ∀ p ∈ P.U ×ˢ P.S, let w := ((y,p.1+σ),p.2)
      w ∈ stationLowRegion a δ → 0 ≤ p.2 →
      radialSliceDeriv P.fields.φ p = y.1 * F w ∧
      angularSliceDeriv P.fields.φ p = y.1 * U w ∧
      (0 < p.2 → P.fields.k p = k w ∧
        seedMasterDipolePivot P p = p.2^5 * y.1^2 * W w)

/-- The signed inverse fixes the factors before any positive cut is made. -/
theorem stationLowFactors (e : Canonical.Background x) (G : EinsteinFlow c)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (hχ : Completion χ) (a τ : ℝ) {V : Set (Param × QuotientPoint)}
    (hV : IsOpen V) (h₀ : ((0,a),0,0) ∈ V)
    (hJ : ContDiffOn ℝ ∞ J V) (hZero : J ((0,a),0,0) = (0,0)) :
    ∃ δ : ℝ, Nonempty (StationLowFactors e χ τ a δ J) := by
  obtain ⟨S,hS,hs,hk,hf,hg,hz⟩ := stationLowPullback e G hFlow hLift χ a hV h₀ hJ hZero
  obtain ⟨δ,hδ,hsub,F,U,hF,hU,hfu⟩ := stationLowDivision hS hs hf hg hz
  have hI : (0:ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ,hδ⟩
  have hk' := hk.mono hsub
  obtain ⟨W,hW,hR⟩ := stationLowJointPivot isOpen_ball isOpen_Ioo (convex_Ioo _ _)
    hI hk' hF hU
  refine ⟨δ,⟨⟨hδ,_,F,U,W,hk',hF,hU,hW,?_⟩⟩⟩
  intro θ z b σ P he
  subst z
  intro y hη hq p hp w hw hr
  let d := (y,p.1+σ)
  have hRead (r : ℝ) (hr : r ∈ Ioo (-δ) δ ∩ P.S) (hpos : 0 < r) :
      P.fields.k (p.1,r) = stationLowMetric e χ J (d,r) ∧
      radialSliceDeriv P.fields.φ (p.1,r) = y.1 * F (d,r) ∧
      angularSliceDeriv P.fields.φ (p.1,r) = y.1 * U (d,r) := by
    obtain ⟨h₁,h₂,h₃⟩ := stationLowIdentification P hχ (J := fun t => J (y,t)) (σ := σ)
      (p := (p.1,r)) ⟨hp.1,hr.2⟩ hpos (Eventually.of_forall hq)
    obtain ⟨h₄,h₅⟩ := hfu (d,r) ⟨hw.1,hr.1⟩
    exact ⟨h₁,h₂.trans h₄,h₃.trans h₅⟩
  have hr' : p.2 ∈ Ioo (-δ) δ ∩ P.S := ⟨hw.2,hp.2⟩
  obtain ⟨h₁,h₂,h₃⟩ := hR P hχ (seedLabel_spec c χ θ) hp.1 d hw.1 y.1 hη hRead p.2 hr' hr
  exact ⟨h₁,h₂,fun hpos => ⟨(hRead p.2 hr' hpos).1,h₃ hpos⟩⟩

end QG.Scalar.Measurements.Stations
