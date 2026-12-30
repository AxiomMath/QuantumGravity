import QG.Scalar.Integration.Calibration.StationaryPacketSlope
import QG.Scalar.Geometry.Normalization.CalibrationStaticPacket

/-! The ordered calibration control consumes the stationary ray estimate. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private toEnergy_smul_eq from QG.Scalar.Geometry.Normalization.CalibrationStaticPacket

private theorem calibration_packet_deriv_scaled {y : Amp} {z : Aux} {M : Branch y z}
    {v : Amp} (m : ℝ) (h : HasDerivAt (M.energy ∘ packet y v) (M.energy y) 0) :
    HasDerivAt (M.energy ∘ packet y (m • v)) (m * M.energy y) 0 := by
  have hs : HasDerivAt (fun t : ℝ => t * m) m 0 := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id (0 : ℝ)).mul_const m
  have h' : HasDerivAt (M.energy ∘ packet y v) (M.energy y) (0 * m) := by
    simpa only [zero_mul] using h
  simpa only [Function.comp_def, packet, toEnergy_smul_eq, smul_smul, mul_comm m] using h'.comp 0 hs

/-- One stationary radius serves every fixed-stage compact date test.
The actual continuation chart supplies the base slope, and the uniform
multiplier and velocity bounds control the physical packet. -/
theorem stationaryControlSlope_uniform_of_localLift (E : StationaryEnergy units) :
    ∃ δ > (0 : ℝ), ∀ {c : Constants} {x : Realized c} {w : Field x}
      {J : ℝ} {prior : Prior} {S : ScalarModel.BH.Shape} {width : ℝ}
      {g : ScalarModel.BH.Geometry S width} {A : Canonical.BH.Continuation g J} {n : ℕ}
      (T : ∀ a, Control prior w A a n) (K : Set ℝ) {M V ρ : ℝ}, 0 < ρ →
      (∀ a ∈ K, normAmp (A.y a) ≠ 0 →
        xNorm 6 (A.y a) ≤ δ ∧
        (∀ t ∈ Ioo (-ρ) ρ,
          let u := packet (A.y a) (multiplier (T a).diff (T a).mass • (T a).velocity) t
          (T a).mass.lift u = E.lift u) ∧
        Amplitude (T a).velocity ∧ SmoothEnergy (toEnergy units (T a).velocity) ∧
        |multiplier (T a).diff (T a).mass| ≤ M ∧ xNorm 6 (toEnergy units (T a).velocity) ≤ V ∧
        HasDerivAt ((T a).mass.energy ∘ packet (A.y a) (T a).velocity) ((T a).mass.energy (A.y a)) 0) →
      ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ a ∈ K, normAmp (A.y a) ≠ 0 →
        |R ^ 2 * ((T a).mass.energy (packet (A.y a)
          (multiplier (T a).diff (T a).mass • (T a).velocity) (R⁻¹ ^ 2)) -
          (T a).mass.energy (A.y a)) -
          multiplier (T a).diff (T a).mass * (T a).mass.energy (A.y a)| ≤ ε := by
  obtain ⟨δ, hδ, hSlope⟩ := stationaryPacketSlope_uniform_of_localLift E
  refine ⟨δ, hδ, ?_⟩
  intro c x w J p S width g A n T K M V ρ hρ hData ε hε
  let active := {a ∈ K | normAmp (A.y a) ≠ 0}
  let m (a : ℝ) := multiplier (T a).diff (T a).mass
  let v (a : ℝ) := m a • (T a).velocity
  have hRay (a : ℝ) (ha : a ∈ active) :
      SmoothEnergy (A.y a) ∧ xNorm 6 (A.y a) ≤ δ ∧ Amplitude (v a) ∧
        SmoothEnergy (toEnergy units (v a)) ∧
        xNorm 6 (toEnergy units (v a)) ≤ max 0 M * max 0 V ∧
        ∀ t ∈ Ioo (-ρ) ρ, (T a).mass.lift (packet (A.y a) (v a) t) = E.lift (packet (A.y a) (v a) t) := by
    obtain ⟨hSize, hLift, hv, hvSmooth, hMass, hVelocity, _⟩ := hData a ha.1 ha.2
    have hSmooth : SmoothEnergy (toEnergy units (v a)) := by
      intro k
      change X k (toEnergy units (m a • (T a).velocity))
      rw [toEnergy_smul_eq]
      exact x_smul _ (hvSmooth k)
    refine ⟨(A.lift a).2.1, hSize, amplitude_smul (m a : ℂ) hv, hSmooth, ?_, hLift⟩
    change xNorm 6 (toEnergy units (m a • (T a).velocity)) ≤ max 0 M * max 0 V
    rw [toEnergy_smul_eq, xNorm_smul _ (hvSmooth 6)]
    exact mul_le_mul (hMass.trans (le_max_right _ _)) (hVelocity.trans (le_max_right _ _))
      (xNorm_nonneg _ _) (le_max_left _ _)
  filter_upwards [hSlope (K := active) (fun a => (T a).mass) hρ hRay ε hε] with R hR
  intro a ha hn
  have hZero := (calibration_packet_deriv_scaled (m a) (hData a ha hn).2.2.2.2.2.2).deriv
  simpa only [v, m, hZero] using hR a ⟨ha, hn⟩

theorem stationaryControlSlope_uniform (E : StationaryEnergy units) :
    ∃ δ > (0 : ℝ), ∀ {c : Constants} {x : Realized c} {w : Field x}
      {J : ℝ} {prior : Prior} {S : ScalarModel.BH.Shape} {width : ℝ}
      {g : ScalarModel.BH.Geometry S width} {A : Canonical.BH.Continuation g J} {n : ℕ}
      (T : ∀ a, Control prior w A a n) (K : Set ℝ) {M V : ℝ},
      (∀ a ∈ K, normAmp (A.y a) ≠ 0 →
        xNorm 6 (A.y a) ≤ δ ∧ (T a).mass.lift = E.lift ∧
        Amplitude (T a).velocity ∧ SmoothEnergy (toEnergy units (T a).velocity) ∧
        |multiplier (T a).diff (T a).mass| ≤ M ∧ xNorm 6 (toEnergy units (T a).velocity) ≤ V ∧
        HasDerivAt ((T a).mass.energy ∘ packet (A.y a) (T a).velocity) ((T a).mass.energy (A.y a)) 0) →
      ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ a ∈ K, normAmp (A.y a) ≠ 0 →
        |R ^ 2 * ((T a).mass.energy (packet (A.y a)
          (multiplier (T a).diff (T a).mass • (T a).velocity) (R⁻¹ ^ 2)) -
          (T a).mass.energy (A.y a)) -
          multiplier (T a).diff (T a).mass * (T a).mass.energy (A.y a)| ≤ ε := by
  obtain ⟨δ, hδ, hSlope⟩ := stationaryControlSlope_uniform_of_localLift E
  refine ⟨δ, hδ, ?_⟩
  intro c x w J p S width g A n T K M V hData
  apply hSlope T K (ρ := 1) zero_lt_one
  intro a ha hn
  obtain ⟨hSize, hLift, hv, hSmooth, hm, hV, hd⟩ := hData a ha hn
  exact ⟨hSize, fun _ _ => congrFun hLift _, hv, hSmooth, hm, hV, hd⟩

end QG.Scalar.Integration
