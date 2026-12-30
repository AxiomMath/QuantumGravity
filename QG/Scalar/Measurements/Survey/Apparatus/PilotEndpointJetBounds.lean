import QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointFourier

/-! The two joint Fourier bounds supply both hypotheses of the paired
coefficient jet theorem on the literal registered endpoints. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel ScalarModel.Null Boson Boson.Labels Canonical Canonical.Stations Canonical.StationSources
  QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet QG.Scalar.Fields
open ScalarModel.Stations (Record)
open private grazingWindow_data from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrazingForm

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

variable {c : Constants}
variable {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}
  {T : PilotPlan w P N L C}

private theorem grazingCarrier_positive {i : Fin 6} {r : Record} {y p : ℝ → Space3}
    {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date E) : 0 < T.K i := by
  have hw := (T.limits.2.2 i r).2.2
  unfold Window at hw
  rw [site] at hw
  rcases hw with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hK, hin, _⟩
  rw [← hK, norm_pos_iff]
  intro h
  simp [h] at hin

/-- Uniform synthesis on both closed powered supports and the resulting
paired compression jets. The quantitative premises involve only the
underlying TT tensors of the same registered frame. -/
theorem matchedEinstein_grazingFrameJets_of_tensorBounds (F : EinsteinFlow c)
    {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) :
    ∃ d > 0, d ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧ ∃ Bvalue ≥ 0, ∃ Bvelocity ≥ 0, ∃ B ≥ 1,
      ∀ {x : Realized c} {w : Field x} {e : Canonical.Background x}
        {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}
        {T : PilotPlan w P N L C},
      e.flow = F.flow → e.small ≤ d → e.time ≤ τ → 0 < L →
      ∀ S : History → Tangent, Canonical.Linearizes e S →
      ∀ {i : Fin 6} {r : Record} {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ}
        {E : Bool → BumpFrame w},
      T.sites i r = .grazing y p u date E → pairedFlight S T i r →
      ∀ {endDate lo hi : ℝ},
      Canonical.Regular e [(P.z (T.predict i r).val, endDate)] →
      0 ≤ endDate → 0 ≤ lo → hi ≤ endDate →
      (∀ side, bumpDates u (date side) ⊆ Ioo lo hi) →
      (∀ side, GrazingTensorHigh (E side) (T.K i) M) →
      (∀ side, GrazingTensorInfrared (E side) (T.K i) R) →
      (∀ side v, normAmp (PilotSettings.synthesis ((E side).q (T.K i))
        ((E side).p (T.K i)) v) ≤ Bvalue * ‖grazingQuadratureVector v‖) ∧
      (∀ side t, t ∈ bumpDates u (date side) → ∀ v,
        let G := grazingAxisRate F (P.z (T.predict i r).val) (E side) (T.K i) t
        normAmp (PilotSettings.synthesis (fun j => G j false) (fun j => G j true) v) ≤
          (Bvelocity * T.K i) * ‖grazingQuadratureVector v‖) ∧
      Nonempty (GrazingCompressionJets (T.arms i r) u date E C (T.K i)
        (2 * (Bvalue * B * C) * Real.sqrt C) (2 * (Bvelocity * B * C) * Real.sqrt C)) := by
  let J := 2 * ‖(Real.sqrt 2 : ℂ)⁻¹‖ * Real.sqrt c.hbar
  let M₀ := J * (M + 1)
  let M₁ := J * (M ^ 2 + M)
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀, J]; positivity
  have hM₁ : 0 ≤ M₁ := by dsimp [M₁, J]; positivity
  obtain ⟨d₀, hd₀, _, Bvelocity, hBvelocity, hVelocity⟩ :=
    grazingAxisRate_bound_of_energySynthesis F hM₀ hM₁
  obtain ⟨d₁, hd₁, hd₁F, τ, hτ, hτF, B, hB, hJets⟩ := matchedEinstein_grazingFrameJets F
  let Bvalue := (2 * ‖fieldScale c.hbar‖ * Real.sqrt c.hbar) * (Real.sqrt M + R)
  have hBvalue : 0 ≤ Bvalue := by dsimp [Bvalue]; positivity
  refine ⟨min d₀ d₁, lt_min hd₀ hd₁, (min_le_right ..).trans hd₁F,
    τ, hτ, hτF, Bvalue, hBvalue, Bvelocity, hBvelocity, B, hB, ?_⟩
  intro x w e H b χ P N L C T hFlow hSmall hTime hL S hS i r y p u date E site flight
    endDate lo hi hReg hEnd hLo hHi window high infrared
  let z := P.z (T.predict i r).val
  let hist : History := [(z, endDate)]
  have hd : 0 < hist.length := by simp [hist]
  obtain ⟨_, δ, hδ, hSize, hHorizon⟩ := regular_restart e hReg hd
  have hRest : Canonical.restart e hist 0 = energyData c z := by
    simp [hist, Canonical.restart, Canonical.follow]
  have hDate : waitTime hist 0 = endDate := by simp [hist, waitTime]
  rw [hRest] at hSize
  rw [hDate, abs_of_nonneg hEnd] at hHorizon
  have hK := grazingCarrier_positive site
  have axes (side : Bool) : ∀ j, (E side).frame.q j = dilate L ((E side).q (T.K i) j) ∧
      (E side).frame.p j = dilate L ((E side).p (T.K i) j) :=
    ((grazingWindow_data T i r site).1 side).2.2.2.2.1
  have hb (side : Bool) (v : Fin (E side).n → Bool → ℝ) :=
    grazingSynthesis_of_tensorBounds (E side) hL hK hM hR (axes side) (high side) (infrared side) v
  have values (side : Bool) (v : Fin (E side).n → Bool → ℝ) :
      normAmp (PilotSettings.synthesis ((E side).q (T.K i)) ((E side).p (T.K i)) v) ≤
        Bvalue * ‖grazingQuadratureVector v‖ := (hb side v).1
  have velocities (side : Bool) (t : ℝ) (ht : t ∈ bumpDates u (date side))
      (v : Fin (E side).n → Bool → ℝ) :
      let G := grazingAxisRate F z (E side) (T.K i) t
      normAmp (PilotSettings.synthesis (fun j => G j false) (fun j => G j true) v) ≤
        (Bvelocity * T.K i) * ‖grazingQuadratureVector v‖ := by
    have hwin := window side ht
    have hH : |t| ≤ F.time / δ := by
      rw [abs_of_nonneg (hLo.trans hwin.1.le)]
      exact (hwin.2.le.trans hHi).trans (hHorizon.trans
        (div_le_div_of_nonneg_right (hTime.trans hτF) hδ.1.le))
    exact hVelocity (E side) z ⟨hδ.1, hδ.2.trans (hSmall.trans (min_le_left ..))⟩
      hSize hH hK.le v (hb side v).2.1 (hb side v).2.2
  exact ⟨values, velocities,
    hJets hFlow (hSmall.trans (min_le_right ..)) hTime S hS site flight hReg hEnd hLo hHi window
      hBvalue hBvelocity values velocities⟩

end QG.Scalar.Laboratory.NativePilotAdmission
