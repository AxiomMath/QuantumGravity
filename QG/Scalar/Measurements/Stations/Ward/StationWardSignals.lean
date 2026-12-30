import QG.Scalar.Measurements.Stations.Ward.StationWardLowLoad
import QG.Scalar.Measurements.Stations.Ward.StationWardPathSub
import QG.Scalar.Measurements.Stations.Waves.StationWaveSignal

/-! The real and imaginary source readings for the actual Green waves of a mark. -/

noncomputable section

open Filter Metric MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Interval Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

open scoped InnerProductSpace
open private angularSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

variable {u v : QuotientPoint → ℝ}

namespace StationRankCone

/-- The two signs form the real quadratures of a single smooth radial
test. The test includes the spatial and time cutoff, in the chart of C. -/
def WardSignals (C : StationRankCone D B θ u v H) (T : ℝ)
    (ψ : QuotientPoint → ℝ) (F : Tangent) (K : StationWardColumns) : Prop :=
  ∀ f, Annular f → ∀ Z, C.MasterRead f Z →
    ∀ (i : ModeIndex × ℤ) (y : Lp ℂ 2 (volume : Measure ℝ)), StationWaveAnnular y →
    let r := stationWaveSignal T ψ (Z i.1) i.2 y
    let g := ampLp (F.direct f)
    let direct := ⟪g,K i y⟫_ℂ
    let reflected := ⟪g,K (i.1,-i.2) (stationWaveConj y)⟫_ℂ
    r.re = direct.im + reflected.im ∧ r.im = reflected.re - direct.re

/-- The infrared estimate only uses probes supported below unit
momentum, and permits any fixed finite incident energy order. -/
def WardLow (C : StationRankCone D B θ u v H) (ψ : QuotientPoint → ℝ) (m : ℕ) (A : ℝ) : Prop :=
  ∀ f, Annular f → (∀ p : Space3, 1 ≤ ‖p‖ → f p = 0) →
    ∃ Z, C.MasterRead f Z ∧ ∀ J : Finset ModeIndex, ∀ q ∈ tsupport ψ, 0 < q.2 →
      (∑ j ∈ J, ((Z j q)^2 + (angularSliceDeriv (Z j) q)^2)) ≤ A * xNorm m (toEnergy c f)^2

theorem WardSignals.coefficients {C : StationRankCone D B θ u v H} {T : ℝ}
    {ψ : QuotientPoint → ℝ} {F : Tangent} {K : StationWardColumns}
    (sig : C.WardSignals T ψ F K) (ht : 0 < T)
    {f : Amp} (hf : Annular f) {Z : ModeIndex → QuotientPoint → ℝ} (hz : C.MasterRead f Z)
    {P : ModeIndex → ℝ → Lp ℝ 2 (volume : Measure ℝ)} (hP : ∀ j, Continuous (P j))
    (load : ∀ j t, ⇑(P j t) =ᵐ[volume] fun x => stationWaveLoad ψ (Z j) (t,x)) :
    StationWardCoefficientRead K (ampLp (F.direct f)) (stationWaveCoeff ht P) := by
  intro i y hy
  rw [stationWaveCoeff_signal ht ψ (Z i.1) P i (hP i.1) (load i.1) (x := y) EventuallyEq.rfl]
  exact (sig f hf Z hz i y hy).1

end StationRankCone

end QG.Scalar.Measurements.Stations
