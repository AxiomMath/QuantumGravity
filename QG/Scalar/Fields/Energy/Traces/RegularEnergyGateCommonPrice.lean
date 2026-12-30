import QG.Scalar.Fields.Energy.Traces.RegularEnergyGateProbeCost

/-! Full-gate prices for a given common fraction template. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open ScalarModel.BH (Schedule r units)
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet NativeAperture
open NativeAntiWickCoherent (label)
open NativeMeshInputSymbol (projectCoefficients)
open NativeProbeRegularity (native_probePower_fourth_integral_energy_le)
open private gateProbe_clearance from QG.Scalar.Fields.Energy.Traces.RegularEnergyGateAperture

set_option maxHeartbeats 1150000

/-- Given the fixed annular bank and its factor-four gate margin, select
the collar, exterior and moment prices before the dyadic starts. The
conclusions use the same template for every installed stage. -/
theorem exists_regularEnergyGate_depth_probe_cost_of_templates {J : ℝ}
    (a : QG.Canonical.BH.Pair J) (k : ℕ) (H : ℕ → ℝ) (hH : ∀ n, 1 ≤ H n)
    {s₀ : Schedule} (V : ℕ → Stage s₀ 0)
    (hPower : ∀ n i t, t ∈ regularEnergyActivationDates a (n + k) i → ∀ L ∈ Icc (H n)⁻¹ (H n),
      4 * (V n).edge ≤ probePower (V n).probe (regularEnergyGateReferenceLabel a i t L))
    (M : ℕ → ℝ) (hM : ∀ n, 0 ≤ M n) :
    ∃ lower B b C W : ℕ → ℝ,
      (∀ n, 0 < lower n ∧ 0 < B n ∧ 0 < b n ∧ 0 ≤ C n ∧ 0 ≤ W n ∧
        (lower n)⁻¹ ≤ W n ∧ B n ≤ W n ∧ (V n).edge⁻¹ ≤ W n ∧
        (b n)⁻¹ ≤ W n ∧ C n ≤ W n ∧
        C n * (H n)^2 / ((V n).edge^2 * lower n) ≤ W n) ∧
      (∀ n {s : Schedule} {j : ℕ} (S : Stage s j), RegularEnergyGateProbeMatch (V n) S →
        (∀ q ξ, ‖ξ‖ ≤ b n → S.probe q ξ = 0) ∧
        ∀ {R : ℝ}, 0 < R → ∀ {y : Amp}, Amplitude y →
          (∫ x : Space3, probePower S.probe (DS.translate x (native R j y)) ^ 2) ≤
            C n * (R / r j)^2 * normAmp y^4) ∧
      (∀ n {s : Schedule} {j : ℕ} (S : Stage s j), RegularEnergyGateProbeMatch (V n) S →
        S.project = nativeRadialPhysicalProject s j →
        1 ≤ s.m j → W n ≤ 2 * s.band j → W n ≤ 2 * r j →
        ∀ i t, t ∈ regularEnergyActivationDates a (n + k) i →
          ∀ {R : ℝ}, R / r j ∈ Icc (H n)⁻¹ (H n) → ∀ {z : Amp}, Amplitude z →
          ∀ x ∉ closedBall (0 : Space3) (s.band j),
            let w := native R j ((a.ref i).evolution.y t)
            let f := toEnergy units (S.project (DS.translate x z) - S.project (DS.translate x w))
            X 0 f → xNorm 0 f ≤ M n / s.band j →
            probePower S.probe (S.project (DS.translate x z)) ≤ S.edge / 2) ∧
      ∀ s : Schedule, ∀ᶠ j in atTop, ∀ n (S : Stage s j), RegularEnergyGateProbeMatch (V n) S →
        S.modes = (nativeRadialMeshSpeciesCoordinates s j).modes →
        S.project = nativeRadialPhysicalProject s j → W n ≤ 2 * s.band j →
        ∀ i t, t ∈ regularEnergyActivationDates a (n + k) i →
          ∀ R, R / r j ∈ Icc (H n)⁻¹ (H n) →
          ∀ x : Space3, ‖x‖ ≤ s.band j → ∀ (u : Amp) (p : Coeff S) {σ : ℝ},
            s.band j ^ (8 : ℕ) * (6 * σ) * (S.modes.d : ℝ) ≤ 1 →
            dist p (projectCoefficients S (label S.modes u)) ≤ 6 * σ →
            let w := DS.translate x (native R j ((a.ref i).evolution.y t))
            let f := toEnergy units (S.project u - S.project w)
            X 0 f → xNorm 0 f ≤ M n / s.band j →
            lower n ≤ aperture S p ∧ Function.support (weight S.probe S.cutoff (amplitude S p)) ⊆
              closedBall (0 : Space3) (B n + ‖x‖) := by
  obtain ⟨K, hK, hMesh⟩ := exists_regularEnergyGate_reference_mesh a k H hH 0 1 (by decide)
  choose lower hLower B hB A hA hInv hRadius hEdge hCollar using fun n =>
    regularEnergyGate_template_collar_aperture a (n + k) (hH n) (V n) (hPower n) (hK n) (hM n)
  choose b hb hOff using fun n => gateProbe_clearance (V n)
  choose C hC hMoment using fun n =>
    native_probePower_fourth_integral_energy_le (V n).probe (fun q => ((V n).probes q).1) (hb n) (hOff n)
  choose E hE hExterior using fun n =>
    regularEnergyGate_template_exterior_price a (n + k) (hH n) (hM n) (V n)
  let D n := C n * (H n)^2 / ((V n).edge^2 * lower n)
  let W n := max (A n) (max (2 * E n) (max ((b n)⁻¹) (max (C n) (D n))))
  have hW n : A n ≤ W n := le_max_left _ _
  have hWE n : 2 * E n ≤ W n := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨lower, B, b, C, W, ?_, ?_, ?_, ?_⟩
  · intro n
    have hbW : (b n)⁻¹ ≤ W n :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _)))
    have hCW : C n ≤ W n := (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
    have hDW : D n ≤ W n :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    exact ⟨hLower n, hB n, hb n, hC n, (hA n).trans (hW n), (hInv n).trans (hW n),
      (hRadius n).trans (hW n), (hEdge n).trans (hW n), hbW, hCW, hDW⟩
  · intro n s j S hMatch
    refine ⟨hMatch.clearance (hOff n), ?_⟩
    intro R hR y hy
    simp_rw [hMatch.power]
    exact hMoment n hR j hy
  · intro n s j S hMatch hProject hm hBand hRad i t ht R hR z hz x hx w f hX hNorm
    have hBand' : E n ≤ s.band j := by linarith only [(hWE n).trans hBand]
    have hRad' : E n ≤ r j := by linarith only [(hWE n).trans hRad]
    have hMesh (u : Amp) (_ : Amplitude u) :
        scalar (S.project u) = scalar (nativeRadialPhysicalProject s j u) := by rw [hProject]
    apply hExterior n S hMatch.count hMatch.probe hMatch.edge hm hBand' hRad' hMesh i t ht hR hz x hx
    · simpa only [f, hProject, w] using hX
    · simpa only [f, hProject, w] using hNorm
  · intro s
    filter_upwards [hMesh s] with j hj n S hMatch hModes hProject hPaid
    intro i t ht R hR x hx u p σ hWidth hp w f hX hNorm
    obtain ⟨hRefX, hRefNorm⟩ := hj n i t ht R hR x hx
    apply hCollar n S hMatch.weight hModes ((hW n).trans hPaid)
      i t ht R hR x u p hWidth hp hX hNorm
    · rw [hProject]
      exact hRefX
    · rw [hProject]
      simpa only [pow_one] using hRefNorm

end QG.Scalar.Fields
