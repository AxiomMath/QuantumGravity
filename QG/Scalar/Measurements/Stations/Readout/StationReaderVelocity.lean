import QG.Scalar.Measurements.Stations.Readout.StationReaderMoving
import QG.Scalar.Measurements.Stations.Readout.StationVelocityDifference
import QG.Scalar.Measurements.Stations.Pulses.StationPredictionReaderStep
import QG.Scalar.Measurements.Stations.Pulses.StationPhysicalSynthesis

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Boson QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (Record)
open Set Metric
open scoped Topology

set_option autoImplicit false

private theorem stationPulseTaylor_restrict_enlarge {ι : Type} [Fintype ι]
    {f : ℝ → AxisIndex ι → Amp} {σ a ω m M : ℝ}
    (h : StationPulseTaylor f a ω m) (hσ : σ ≤ a) (hω : 0 ≤ ω) (hm : m ≤ M) :
    StationPulseTaylor f σ ω M := by
  obtain ⟨hShift, u, v, hu, hv, hZero, hLinear, hQuad, hTest⟩ := h
  refine ⟨hShift, u, v, hu, hv, hZero.enlarge hm,
    hLinear.enlarge (mul_le_mul_of_nonneg_right hm hω),
    hQuad.enlarge (mul_le_mul_of_nonneg_right hm (sq_nonneg ω)), ?_⟩
  intro s hs ρ
  have hρ : 0 ≤ ρ := mul_nonneg hω (abs_nonneg s)
  obtain ⟨hValue, hFirst, hSecond, hThird⟩ :=
    hTest s ⟨(neg_le_neg hσ).trans hs.1, hs.2.trans hσ⟩
  exact ⟨hValue.enlarge hm, hFirst.enlarge (mul_le_mul_of_nonneg_right hm hρ),
    hSecond.enlarge (mul_le_mul_of_nonneg_right hm (pow_nonneg hρ _)),
    hThird.enlarge (mul_le_mul_of_nonneg_right hm (pow_nonneg hρ _))⟩

/-- Compare the actual and fitted reader velocities on the common test window.
The Taylor bounds for the actual returned columns then apply on the pulse. -/
theorem stationReaderVelocity {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {τ : ℝ} {S : History → Tangent} {Φ : Geometry.EinsteinFlow c}
    (hΦ : QG.Scalar.Integration.PilotBounds Φ e S) (hS : Canonical.Linearizes e S) (hτ : 0 < τ) :
    ∃ d > (0:ℝ), ∃ K ≥ (1:ℝ), ∀ {χ : Test} {hχ : Completion χ} {p : Param} {b : ℝ}
      (B : SeedBox e hχ b τ p),
    (∀ θ ∈ closedBall p B.r, xNorm 6 (energyData c (B.z θ)) < d) →
    ∃ R ≥ (1:ℝ), ∀ {C₀ : ℝ} {H : Harmonics} (V : ∀ θ ∈ closedBall p B.r,
      Canonical.Null.Inverse H (B.D θ) true C₀) (I : Band) (hI : I.B ≤ 7*b/8),
    let P := B.prior hτ V I hI
    ∀ {w : Field x} {N : ℕ} {k : Scale N} {L C : ℝ} {A : Slots P k}
      {T : PilotPlan w P N L C} (D : Reader w S A T) (r : Record), r ∈ T.records →
    Nonempty (StationEquatorFamily (P.D (T.estimate r).val)) →
    ∀ (i : QG.Canonical.StationRows.Group k A.layout.rows) {ω m a : ℝ},
    0 < L → 0 ≤ ω → 0 ≤ m → D.approximationError ≤ 1 → 0 < a →
    (∀ s ∈ Icc (-a) a, D.date r i + s ∈ Ioo 0 P.time) →
    let g := fun j : AxisIndex ↥(A.layout.group i) => dilate L⁻¹ (D.sources r i j.1 j.2).axis
    stationSynthesisBound g m →
    (∀ u : AxisIndex ↥(A.layout.group i) → ℝ, let q := toEnergy c (∑ j, u j • g j)
      ∀ n : ℕ, n ≤ 3 → xNorm n q ≤ m*ω^n*Real.sqrt ω*Real.sqrt (∑ j, (u j)^2)) →
    let f := fun θ : P.box => returnedGroup w S (P.z θ.val) L (D.date r i)
      (D.frame r i) (A.layout.group i)
    ∀ (β : P.box) {M ν : ℝ}, K*m ≤ M → D.σ ≤ a →
      let δ := R*m*(1+ω)*‖(T.estimate r).val-β.val‖
      δ ≤ M*ν → δ+2*M*(ω*a)^3 ≤ M*(ω*a)*ν →
      let y := stationPredictionReaderAxes D r i
      let v := stationVelocity (D.quadratic r i)
      StationPulseTaylor (f β) D.σ ω M ∧
      (∀ j, Amplitude (y j)) ∧ (∀ j, Amplitude (v j)) ∧
      stationSynthesisBound y M ∧ stationSynthesisBound v (M*ω) ∧
      stationSynthesisBound (f β 0-y) (M*ν) ∧
      ∃ u : AxisIndex ↥(A.layout.group i) → Amp,
        (∀ j, L2Limit (𝓝[≠] (0:ℝ)) (fun s => s⁻¹ • (f β s j - f β 0 j)) (u j)) ∧
        stationSynthesisBound (u-v) (M*ω*ν) := by
  classical
  obtain ⟨d, hd, K, hK, hMoving⟩ := stationReaderMoving hΦ hS hτ
  refine ⟨d, hd, K, hK, ?_⟩
  intro χ hχ p b B hSize
  obtain ⟨R, hR, hRows⟩ := hMoving B hSize
  refine ⟨R, hR, ?_⟩
  intro C₀ H V I hI P w N k L C A T D r hr hU i ω m a
    hL hω hm hError ha hInterior g hNorm hEnergy f β M ν hM hσ δ hδ hSmall y v
  have hWindow := hRows V I hI D r hr hU i (a := a)
    hL hω hm hError ha hInterior hNorm hEnergy
  obtain ⟨hActual, hDistance⟩ := hWindow β
  have hFit : StationPulseTaylor (f (T.estimate r)) a ω M :=
    stationPulseTaylor_restrict_enlarge (hWindow (T.estimate r)).1 le_rfl hω hM
  have hActualWindow : StationPulseTaylor (f β) a ω M :=
    stationPulseTaylor_restrict_enlarge hActual le_rfl hω hM
  have hM₀ : 0 ≤ M := (mul_nonneg (zero_le_one.trans hK) hm).trans hM
  obtain ⟨hVelocity, hPositionBound, hVelocityBound, hPositionGap, hVelocityGap⟩ :=
    stationVelocityDifference ha hω hM₀ hActualWindow hFit hDistance hδ hSmall
      v (D.quadratic r i).derivative
  exact ⟨stationPulseTaylor_restrict_enlarge hActual hσ hω hM,
    stationAxis_valid (f := f (T.estimate r) 0) (hFit.1 0), hVelocity, hPositionBound,
    hVelocityBound, hPositionGap, hVelocityGap⟩

end QG.Scalar.Measurements.Stations
