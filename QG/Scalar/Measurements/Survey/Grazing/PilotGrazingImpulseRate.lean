import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingImpulseVary
import QG.Scalar.Measurements.Survey.Estimation.PilotPredictionCalibrated
import QG.Scalar.Measurements.Survey.Estimation.PilotRefinementMoments
import QG.Scalar.Measurements.Survey.Estimation.StationForceLaw

/-! The grazing displacement bound in terms of the preceding fitted error. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Set
open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Stations QG.Canonical.StationSources Metric
open QG.ScalarModel.Stations (Record)
open QG.Scalar.Laboratory.PilotChordInverse (leftArm rightArm)
open Geometry.DifferenceProof (mapValid)

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Decay on the physical displacement at the end of each grazing arm.
The prediction of either arm in the pair is the preceding fit on that record. -/
theorem pilotGrazingImpulse_rate {c : Constants} {x : Realized c} {w : Field x}
    {e : QG.Canonical.Background x} {b τ : ℝ} {χ : Test} {hχ : Completion χ} {p : Param}
    {S : History → Tangent} {Φ : Geometry.EinsteinFlow c}
    (hΦ : QG.Scalar.Integration.PilotBounds Φ e S) (hS : Canonical.Linearizes e S) (hτ : 0 < τ)
    (B : SeedBox e hχ b τ p)
    (hSize : ∀ θ ∈ closedBall p B.r, xNorm 6 (energyData c (B.z θ)) < stationVaryCap hΦ hS hτ) :
    ∀ M ≥ (0:ℝ), ∃ kG ≥ (0:ℝ), ∀ {C₀ : ℝ} (V : ∀ θ ∈ closedBall p B.r,
      Canonical.Null.Inverse Barriers.modes (B.D θ) true C₀) (I : Band) (hI : I.B ≤ 7*b/8),
    let P := B.prior hτ V I hI
    ∀ {N : ℕ} {L C : ℝ} (T : PilotPlan w P N L C) (D : PilotPrediction w P N L C), D.Matches T →
      (∀ i r, pairedFlight S T i r) →
      (∀ (i : Fin 6), 2 ≤ i.val → ∀ r, ∀ {y q : ℝ → Space3} {u : ℝ → ℝ}
        {date : Bool → ℝ} {E : Bool → BumpFrame w}, T.sites i r = .grazing y q u date E →
        ∃ f : Amp, Amplitude f ∧ Amplitude (weightedAmp f (fun k => 1+b*‖k‖)) ∧
          normAmp (weightedAmp f (fun k => 1+b*‖k‖)) ≤ M*pilotDecay N (-(9/4)) ∧
          ∀ side t, t ∈ bumpDates u (date side) →
            normAmp ((T.arms i r).axis t - (S [(P.z (T.predict i r).val,t)]).direct f) ≤
              M*pilotDecay N 2) →
    ∀ (β : P.box) (l : Fin 3), 0 < l.val → ∀ i : Fin 6, i.val/2 = l.val → ∀ r,
      normAmp (stationForceDisplacement S P β (T.arms i r) (T.arms i r).stop) ≤ kG *
        (pilotDecay N (-(9/4))*refinementError T (previousFit l) β r + pilotDecay N 2) := by
  intro M hM
  obtain ⟨K, hK, hVary⟩ := pilotGrazingImpulse_vary (w := w) hΦ hS hτ B hSize
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  refine ⟨K*M, mul_nonneg hK₀ hM, ?_⟩
  intro C₀ V I hI P N L C T D hMatch hp hPackets β l hl i hi r
  have hi₂ : 2 ≤ i.val := by omega
  obtain ⟨y, q, u, date, E, site⟩ : ∃ (y q : ℝ → Space3) (u : ℝ → ℝ)
      (date : Bool → ℝ) (E : Bool → BumpFrame w), T.sites i r = .grazing y q u date E := by
    cases hs : T.sites i r with
    | rim f y q =>
      have hWindow := (T.limits.2.2 i r).2.2
      unfold Window at hWindow
      rw [hs] at hWindow
      exact (Nat.not_lt_of_ge hi₂ hWindow.2.2.2.2.2.1).elim
    | grazing y q u date E => exact ⟨y, q, u, date, E, rfl⟩
  obtain ⟨f, hf, hfWeighted, hWeight, hAxis⟩ := hPackets i hi₂ r site
  have hDecay₂ : 0 ≤ pilotDecay N 2 := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hImpulse := hVary V I hI T β i r (hp i r) site (mul_nonneg hM hDecay₂) f hf hfWeighted hAxis
  have hArms : i = leftArm l ∨ i = rightArm l := by
    rcases (show i.val = 2*l.val ∨ i.val = 2*l.val+1 by omega) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have hPred : T.predict i r = T.predict (leftArm l) r := by
    rcases hArms with h | h
    · rw [h]
    · rw [h, hMatch.predict_eq, D.predict_pair]
  have hPrevious : refinementParameter T (previousFit l) r = T.predict (leftArm l) r := by
    have hCases : l = 1 ∨ l = 2 := by
      have hb := l.isLt
      rcases (show l.val = 1 ∨ l.val = 2 by omega) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hCases with rfl | rfl <;> rfl
  have hDist : ‖(T.predict i r).val - β.val‖ = refinementError T (previousFit l) β r := by
    rw [hPred, refinementError, hPrevious]
  let a := T.arms i r
  let g := returnedAxis S P a β.val
  have hg (t : ℝ) : Amplitude (g t) :=
    mapValid (S [(P.z β.val,t)]).continuous.2 (a.valid.2.2 t)
  obtain ⟨hPath, hStop, _⟩ := stationForceIntegral g a.h a.forward.le hg a.valid.2.1
    (stationForceContinuous hΦ T β i r (hp i r))
  have hDisp := impulse_norm (hPath a.stop).1 ((hPath a.stop).2.1.trans hStop)
  change normAmp (frameRep (stationForcePrefix g a.h a.start a.stop)) ≤ _
  rw [hDisp]
  refine (impulseBound_norm hImpulse).trans ?_
  change K*(M*pilotDecay N 2 +
    normAmp (weightedAmp f (fun k => 1+b*‖k‖))*‖(T.predict i r).val - β.val‖) ≤ _
  rw [hDist]
  calc
    _ ≤ K*(M*pilotDecay N 2 + (M*pilotDecay N (-(9/4)))*
        refinementError T (previousFit l) β r) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hWeight
        (refinementError_nonneg T (previousFit l) β r))) hK₀
    _ = _ := by ring

end QG.Scalar.Measurements.Stations
