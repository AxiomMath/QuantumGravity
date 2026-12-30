import QG.Scalar.Fields.Energy.Traces.RegularEnergyGateAperture
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockProbeEnergy
import QG.Scalar.Geometry.Radial.Mesh.RadialNativeStageAssembly

/-! One bank and one pre-schedule price for the full-gate quotient,
exterior exclusion and native probe moment. -/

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

/-- Exact installed data for the selected fixed probe template. Only
the mesh, taper and other non-probe fields can depend on the stage. -/
structure RegularEnergyGateProbeMatch {s₀ s : Schedule} {j₀ j : ℕ}
    (T : Stage s₀ j₀) (S : Stage s j) : Prop where
  count : S.count = T.count
  probe : ∀ q, S.probe q = T.probe (Fin.cast count q)
  edge : S.edge = T.edge
  cutoff : S.cutoff = T.cutoff

namespace RegularEnergyGateProbeMatch

variable {s₀ s : Schedule} {j₀ j : ℕ} {T : Stage s₀ j₀} {S : Stage s j}

/-- The original probe power is unchanged by installing the common bank
in the mesh of a later stage. -/
theorem power (h : RegularEnergyGateProbeMatch T S) :
    probePower S.probe = probePower T.probe := by
  funext z
  unfold probePower
  simp_rw [h.probe]
  exact Fintype.sum_equiv (finCongr h.count) _ _ (fun _ => rfl)

/-- The equality holds for the literal weight, at every translation. -/
theorem weight (h : RegularEnergyGateProbeMatch T S) (z : Amp) :
    FractionSymbol.weight S.probe S.cutoff z = FractionSymbol.weight T.probe T.cutoff z := by
  unfold FractionSymbol.weight
  rw [h.cutoff, h.power]

/-- The uniform annular clearance survives the installed index cast. -/
theorem clearance (h : RegularEnergyGateProbeMatch T S) {b : ℝ}
    (hOff : ∀ q ξ, ‖ξ‖ ≤ b → T.probe q ξ = 0) :
    ∀ q ξ, ‖ξ‖ ≤ b → S.probe q ξ = 0 := by
  intro q ξ hξ
  rw [h.probe]
  exact hOff _ ξ hξ

end RegularEnergyGateProbeMatch

/-- Install the chosen probe template and its exact cutoff on the full
native physical mesh, using the seed stage's taper. -/
def regularEnergyGateInstallBank {s₀ s : Schedule} {j₀ j : ℕ}
    (T : Stage s₀ j₀) (S : Stage s j) : Stage s j :=
  { nativeRadialPhysicalStage S with
    count := T.count
    probe := T.probe
    probes := T.probes
    radial := T.radial
    centredPower := T.centredPower
    edge := T.edge
    edgePositive := T.edgePositive
    cutoff := T.cutoff
    cutoffStep := T.cutoffStep }

theorem regularEnergyGateInstallBank_spec {s₀ s : Schedule} {j₀ j : ℕ}
    (T : Stage s₀ j₀) (S : Stage s j) :
    let V := regularEnergyGateInstallBank T S
    RegularEnergyGateProbeMatch T V ∧
      V.modes = (nativeRadialMeshSpeciesCoordinates s j).modes ∧
      V.project = nativeRadialPhysicalProject s j ∧ V.taper = S.taper :=
  ⟨⟨rfl, fun _ => rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- For both enlarged date families at every depth, select one finite
bank before the dyadic starts. The same installed bank gives the collar
floor, exterior gap, positive clearance and native fourth moment.
Both fitted inputs are charged only in the projected order-zero
Fourier energy norm. -/
theorem exists_regularEnergyGate_depth_probe_cost {J : ℝ}
    (a : QG.Canonical.BH.Pair J) (k : ℕ) (H : ℕ → ℝ) (hH : ∀ n, 1 ≤ H n)
    {s₀ : Schedule} (T : ℕ → Stage s₀ 0)
    (M : ℕ → ℝ) (hM : ∀ n, 0 ≤ M n) :
    ∃ (V : ℕ → Stage s₀ 0) (lower B b C W : ℕ → ℝ),
      (∀ n, 0 < lower n ∧ 0 < B n ∧ 0 < b n ∧ 0 ≤ C n ∧ 0 ≤ W n ∧
        (lower n)⁻¹ ≤ W n ∧ B n ≤ W n ∧ (V n).edge⁻¹ ≤ W n ∧
        (b n)⁻¹ ≤ W n ∧ C n ≤ W n ∧
        C n * (H n)^2 / ((V n).edge^2 * lower n) ≤ W n) ∧
      (∀ n, ∃ emb : Fin (T n).count ↪ Fin (V n).count, ∀ q, (V n).probe (emb q) = (T n).probe q) ∧
      (∀ n i t, t ∈ regularEnergyActivationDates a (n + k) i → ∀ L ∈ Icc (H n)⁻¹ (H n),
        4 * (V n).edge ≤ probePower (V n).probe (regularEnergyGateReferenceLabel a i t L)) ∧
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
  obtain ⟨V, lower, B, A, hCosts, hKeep, hPower, hAperture⟩ :=
    exists_regularEnergyGate_depth_aperture a k H hH T M hM
  choose b hb hOff using fun n => gateProbe_clearance (V n)
  choose C hC hMoment using fun n =>
    native_probePower_fourth_integral_energy_le (V n).probe (fun q => ((V n).probes q).1) (hb n) (hOff n)
  choose E hE hExterior using fun n =>
    regularEnergyGate_template_exterior_price a (n + k) (hH n) (hM n) (V n)
  let D n := C n * (H n)^2 / ((V n).edge^2 * lower n)
  let W n := max (A n) (max (2 * E n) (max ((b n)⁻¹) (max (C n) (D n))))
  have hW n : A n ≤ W n := le_max_left _ _
  have hWE n : 2 * E n ≤ W n := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨V, lower, B, b, C, W, ?_, hKeep, hPower, ?_, ?_, ?_⟩
  · intro n
    obtain ⟨hl, hB, hA, hInv, hRad, hEdge⟩ := hCosts n
    have hbW : (b n)⁻¹ ≤ W n :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _)))
    have hCW : C n ≤ W n := (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
    have hDW : D n ≤ W n :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    exact ⟨hl, hB, hb n, hC n, hA.trans (hW n), hInv.trans (hW n), hRad.trans (hW n),
      hEdge.trans (hW n), hbW, hCW, hDW⟩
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
    filter_upwards [hAperture s] with j hj n S hMatch hModes hProject hPaid
    exact hj n S hMatch.weight hModes hProject ((hW n).trans hPaid)

end QG.Scalar.Fields
