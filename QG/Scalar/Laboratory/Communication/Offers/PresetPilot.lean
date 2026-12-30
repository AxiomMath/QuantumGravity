import QG.Scalar.Laboratory.Communication.Offers.PilotAddresses
import QG.Scalar.Laboratory.Communication.Offers.PilotAllowance

/-! The signed pilot comparison on the literal installed preset tables. -/

noncomputable section

open Set

namespace QG.Scalar.Measurements.Laboratory.PresetTable

open ScalarModel Canonical.Timing
open ScalarModel.Lab (Ordinary Program)

set_option autoImplicit false

/-- At physical scale the signed trajectory is compared with the same
gate path using the dated pilot labels of the installed means. -/
theorem pilot_signed_compare {c : Constants} {x : Realized c} {w : Field x}
    {j n : ℕ} {ε κ M R : ℝ}
    (E : Equipment w (physicalS j) n) (install : Program → State x.H) (s : Preset)
    {D : Ordinary E.modes}
    (C : Circle D (physicalS j) ε (means E install s) (gates E install s) (slots E install s))
    (T : Trajectory C) (hAllowance : ∀ u, 5 * C.Δ * ‖deriv C.B u‖ ≤ κ)
    (hM : 0 < M) (hCutoff : C.cutoff = QG.Scalar.Laboratory.labMomentumClip M)
    (hUse : uses C (StageParity.drive D (physicalS j)))
    {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 4)
    (hRate : ∀ u ∈ Icc (-1 : ℝ) 4,
      ∑ i ∈ StageLayout.pilotModes n, |deriv (means E install s i) u| ≤ R) :
    ∃ G : ℝ → Unitary x.H x.H, (∀ z, G a z = z) ∧
      (∀ u z, HasDerivAt (fun t => G t z) ((-Complex.I) • (∑ j, C.rate j u • C.K j) (G u z)) u) ∧
      ∀ b ∈ Icc (-1 : ℝ) 4, ∀ v : x.H.E,
        (∀ i ∈ StageLayout.pilotModes n, v ∈ zeroOccupation D.toColumns i) →
        ∀ θ, |θ| ≤ C.Δ →
        ‖x.F.D (datedPilotLabel E.modes (means E install s) b) (G b v) -
          T.U θ (physicalS j * b)
            ((T.U θ (physicalS j * a)).symm (x.F.D (datedPilotLabel E.modes (means E install s) a) v))‖ ≤
          ((R * (3 / M)) * |b - a| + κ) * ‖v‖ := by
  obtain ⟨J, hJ⟩ := QG.Scalar.Laboratory.labWorkingGauge_exists E.a E.B E.b E.hx E.modes
  have hSmooth (i : StageIndex n) (u : ℝ) :
      HasDerivAt (means E install s i) (deriv (means E install s i) u) u :=
    ((means_smooth E install s i 1).differentiable (by decide) u).hasDerivAt
  obtain ⟨G, hInitial, hDerivative, hCompare⟩ :=
    pilotGate_signed_compare_with_allowance C T hAllowance (StageLayout.pilotModes n) hM E.hS
      hCutoff hUse (gates_separated E install s) (gates_avoid_pilots E install s) J hJ ha
      (fun u i _ _ => hSmooth i u) (fun u i _ hi => deriv_means_eq_zero_off_pilots E install s hi u) hRate
  refine ⟨G, hInitial, hDerivative, fun b hb v hv θ hθ => ?_⟩
  have hShift (u : ℝ) :
      pilotShiftAt E.modes (StageLayout.pilotModes n) (means E install s) u =
        x.F.D (datedPilotLabel E.modes (means E install s) u) :=
    pilotShiftAt_eq_dated E.modes (StageLayout.pilotModes n) (means E install s) u
      (fun i hi => congrFun (means_eq_zero_off_pilots E install s hi) u)
  simpa only [hShift] using hCompare b hb v hv θ hθ

end QG.Scalar.Measurements.Laboratory.PresetTable
