import QG.Scalar.Laboratory.Communication.Offers.PresetTable
import QG.Scalar.Laboratory.Communication.Offers.ScaledEntry

/-! Carry each unit preset circle to the literal scaled equipment table. -/

noncomputable section
open Filter
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.PresetScale

open ScalarModel ScalarModel.Lab Boson Recognition Canonical.Timing Canonical.InstalledSupply
open QG.Scalar.Laboratory
open private carry_norm from QG.Scalar.Laboratory.Communication.Offers.ScaledCircle
open private commute_carry from QG.Scalar.Scattering.UpperClock.TrialRows.FittedCartesianSymmetryDilation

private theorem carry_projector {H K : Hilbert} (U : Unitary H H) (V : Iso K H) :
    carry U (projector V) = projector (U.toLinearIsometry.comp V) := by
  unfold carry includeOp projector
  change (U.toLinearIsometry.toContinuousLinearMap.comp
      (V.toContinuousLinearMap.comp V.toContinuousLinearMap.adjoint)).comp
        U.toLinearIsometry.toContinuousLinearMap.adjoint =
    (U.toLinearIsometry.toContinuousLinearMap.comp V.toContinuousLinearMap).comp
      (U.toLinearIsometry.toContinuousLinearMap.comp V.toContinuousLinearMap).adjoint
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]

private theorem carry_commutes {H : Hilbert} (U : Unitary H H) {P Q : Op H} (h : Commute P Q) :
    Commute (carry U P) (carry U Q) := by
  apply ContinuousLinearMap.ext
  intro v
  change carry U P (carry U Q v) = carry U Q (carry U P v)
  rw [← carryMul, ← carryMul, h.eq]

private theorem derivative_carry {H : Hilbert} (U : Unitary H H) {f : ℝ → Op H} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) :
    deriv (fun u => carry U (f u)) t = carry U (deriv f t) := by
  simp only [← ScaledGate.carryLinear_apply]
  exact (((ScaledGate.carryLinear U).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    hf.hasDerivAt).deriv

variable {c : Constants} {x : Realized c} {w₀ w : Field x} {n m : ℕ} {S : ℝ}
  {ε M ρ η δ : ℝ} (E₀ : Equipment w₀ 1 n) (E : Equipment w S n)
  (install₀ install : Program → State x.H)

theorem unit_fock : x.F = E₀.B.fock c.hbar := by
  unfold Realized.F
  rw [E₀.hx]
  rfl

/-- At a scaled preset the selected unit circle has the same normalized
pulse, and its actual trajectory covers the scaled physical dates. The
same carry preserves admissible zero-clock projections and clock blocks. -/
theorem selected_scale (hD : E.D = ScaledSpares.stageOrdinary E₀ E)
    {F : Canonical.Spares.Frame E₀.D m} {s : Preset}
    (T₀ : StageCircles.Selected (S := 1) (ε := ε) (y := PresetTable.means E₀ install₀ s)
      (g := PresetTable.gates E₀ install₀ s) (slots := PresetTable.slots E₀ install₀ s) F M ρ η n δ)
    (hUses : uses T₀.circle (StageParity.drive E₀.D 1))
    (hSign : ∀ u, Function.Commute (T₀.circle.B u) E₀.B.sign) :
    let U := E₀.B.scaling S
    ∃ C : Canonical.Timing.Circle E.D S ε (PresetTable.means E install s)
        (PresetTable.gates E install s) (PresetTable.slots E install s),
      ∃ P : Trajectory C,
        uses C (StageParity.drive E.D S) ∧
        (∀ u, C.B u = carry U (T₀.circle.B u)) ∧
        (∀ u, Function.Commute (C.B u) E.B.sign) ∧
        (∀ θ t v, P.U θ t (U v) = U (T₀.trajectory.U θ (t / S) v)) ∧
        C.cutoff = labMomentumClip M ∧ C.ψ = T₀.circle.ψ ∧ C.Δ = T₀.circle.Δ ∧
        C.Δ < ρ ∧ S * C.Δ < δ * window S n ∧ (∀ u, 5 * C.Δ * ‖deriv C.B u‖ < η) ∧
        (∀ (r : ℕ) (B : Canonical.Timing.DialBank x r) (_ : Canonical.Spares.disjointClock F B)
          (T : Columns x.H (Clock r → ℕ))
          (_ : ∀ j, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
            (w₀.freeΦ (modeQ (clockAmp B j))) (w₀.freeΦ (modeP (clockAmp B j))) j) z,
          Commute (projector ((ScaledLadders.columns E₀.B S T).V 0)) (C.B z)) ∧
        ∀ {r : ℕ} (B : Canonical.Timing.DialBank x r) {d : Op x.H}, blockClock B T₀.circle d s →
          blockClock (ScaledBank.bank E₀.B (unit_fock E₀) E.hS B) C (carry U d) s := by
  dsimp only
  rw [hD, PresetTable.means_scale E install E₀ install₀,
    PresetTable.gates_scale E install E₀ install₀, PresetTable.slots_scale E install E₀ install₀]
  let hAxes := StageScaling.axes_dilate E.hS E₀.axes E.axes
  let U := E₀.B.scaling S
  let C := ScaledCircle.circle E₀.a E₀.B E₀.b E₀.hx E.hS hAxes.1 hAxes.2 T₀.circle
  let P := ScaledTrajectory.trajectory E₀.a E₀.B E₀.b E₀.hx E.hS hAxes.1 hAxes.2 T₀.trajectory
  have hSg₀ : x.θ.boundary.symmetry.sign = E₀.B.sign :=
    congrArg (fun d : BoundaryData c x.H => d.symmetry.sign) E₀.hx
  have hSg : x.θ.boundary.symmetry.sign = E.B.sign :=
    congrArg (fun d : BoundaryData c x.H => d.symmetry.sign) E.hx
  have hWindow : window S n = S * window 1 n := by
    unfold window
    rw [ScaledCommands.cell_scale S]
    ring
  refine ⟨C, P, ?_, (fun _ => rfl), ?_, ?_, T₀.clip_eq, rfl, rfl,
    T₀.pulse_radius, ?_, ?_, ?_, ?_⟩
  · exact ScaledCircle.circle_uses E₀.a E₀.B E₀.b E₀.hx E.hS hAxes.1 hAxes.2 T₀.circle
      (PresetTable.gates_separated E₀ install₀ s) hUses
  · intro u
    change Function.Commute (carry U (T₀.circle.B u)) E.B.sign
    rw [← hSg]
    exact commute_carry U _ _ (ScaledBank.sign_commute _ (unit_fock E₀) E.hS)
      (hSg₀.symm ▸ hSign u)
  · exact ScaledTrajectory.trajectory_U E₀.a E₀.B E₀.b E₀.hx E.hS hAxes.1 hAxes.2 T₀.trajectory
  · change S * T₀.circle.Δ < δ * window S n
    rw [hWindow, mul_left_comm δ S]
    exact mul_lt_mul_of_pos_left (by simpa only [one_mul] using T₀.pulse_window) E.hS
  · intro u
    change 5 * T₀.circle.Δ * ‖deriv (fun t => carry U (T₀.circle.B t)) u‖ < η
    rw [derivative_carry _ ((T₀.circle.regular.1 1).differentiable (by norm_num) u), carry_norm]
    exact T₀.pulse_budget u
  · intro r B hB T hL z
    have h := carry_commutes U (T₀.commute_bank r B hB T hL z)
    rw [carry_projector] at h
    exact h
  · intro r B d h
    exact ScaledEntry.blockClock_scaling E₀.a E₀.B E₀.b E₀.hx E.hS hAxes.1 hAxes.2
      T₀.circle (unit_fock E₀) B h


/-- A single unit drive for the complete preset family gives a single
drive for the entire carried family on that same carried bank. -/
theorem common_drive_scale {F : Canonical.Spares.Frame E₀.D m}
    (T₀ : ∀ s, StageCircles.Selected (S := 1) (ε := ε) (y := PresetTable.means E₀ install₀ s)
      (g := PresetTable.gates E₀ install₀ s) (slots := PresetTable.slots E₀ install₀ s) F M ρ η n δ)
    (C : ∀ s, Canonical.Timing.Circle E.D S ε (PresetTable.means E install s)
      (PresetTable.gates E install s) (PresetTable.slots E install s))
    (hBlock : ∀ s {r : ℕ} (B : Canonical.Timing.DialBank x r) {d : Op x.H},
      blockClock B (T₀ s).circle d s →
      blockClock (ScaledBank.bank E₀.B (unit_fock E₀) E.hS B) (C s) (carry (E₀.B.scaling S) d) s)
    (hDrive : ∀ᶠ r in atTop, ∀ B : Canonical.Timing.DialBank x r,
      Function.Commute B.Q x.θ.boundary.symmetry.sign →
      ∃ d : Op x.H, conjugateRows B d ∧ ∀ s, blockClock B (T₀ s).circle d s) :
    ∀ᶠ r in atTop, ∀ B : Canonical.Timing.DialBank x r,
      Function.Commute B.Q x.θ.boundary.symmetry.sign →
      ∃ d : Op x.H, conjugateRows (ScaledBank.bank E₀.B (unit_fock E₀) E.hS B) d ∧
        ∀ s, blockClock (ScaledBank.bank E₀.B (unit_fock E₀) E.hS B) (C s) d s := by
  filter_upwards [hDrive] with r h
  intro B hQ
  obtain ⟨d, hd, hs⟩ := h B hQ
  exact ⟨carry (E₀.B.scaling S) d, ScaledBank.conjugateRows_bank E₀.B (unit_fock E₀) E.hS B hd,
    fun s => hBlock s B (hs s)⟩

end QG.Scalar.Measurements.Laboratory.PresetScale
