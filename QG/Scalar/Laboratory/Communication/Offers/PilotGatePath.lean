import QG.Scalar.Laboratory.Communication.Offers.PresetPilot
import QG.Scalar.Laboratory.Communication.Offers.GateInterval

/-! A single normalized gate evolution for all restarts of the preset comparison. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Canonical.Timing
open ScalarModel.Lab (Means Ordinary Program Step)
open private skewODE_unique from QG.Scalar.Fields.Reconstruction.StrongSourceODE

set_option autoImplicit false

private theorem gateDerivative_unique_at {c : Constants} {x : Realized c} {w : Field x}
    {ι : Type} [Fintype ι] {A : OscFrame w ι} {D : Ordinary A}
    {S ε : ℝ} {y : Means ι} {g : List (Step ι)} {slots : List (ℝ × ℝ)}
    {C : Circle D S ε y g slots} {G H : ℝ → Unitary x.H x.H}
    (hG : GateDerivative C G) (hH : GateDerivative C H)
    {a : ℝ} {v z : x.H.E} (hEq : G a v = H a z) (b : ℝ) : G b v = H b z := by
  let K (u : ℝ) : Op x.H := ∑ j, C.rate j u • C.K j
  let B (u : ℝ) : Op x.H := (-Complex.I) • K u
  have hSelf (u : ℝ) : IsSelfAdjoint (K u) := by
    unfold IsSelfAdjoint K
    simp only [star_sum, star_smul, star_trivial, fun j => (C.gates j).1.star_eq]
  have hSkew (u : ℝ) : (B u).adjoint = -B u := by
    change star ((-Complex.I) • K u) = -((-Complex.I) • K u)
    simp [star_smul, Complex.conj_I, (hSelf u).star_eq]
  exact congrFun (skewODE_unique hSkew (fun u => hG u v) (fun u => hH u z) hEq) b

namespace PresetTable

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ} {ε κ M R : ℝ}
  (E : Equipment w (physicalS j) n) (install : Program → State x.H) (s : Preset)
  {D : Ordinary E.modes}
  (C : Circle D (physicalS j) ε (means E install s) (gates E install s) (slots E install s))

/-- Each selected pilot zero-occupation subspace is preserved at every
date by any gate path normalized at the start of the drive. -/
theorem gate_path_preserves_pilots (hUse : uses C (StageParity.drive D (physicalS j)))
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ z, G (-1) z = z) :
    ∀ i ∈ StageLayout.pilotModes n, ∀ u,
      MapsTo (G u) (zeroOccupation D.toColumns i) (zeroOccupation D.toColumns i) := by
  obtain ⟨H, hHInit, hH, hPreserves⟩ :=
    exists_pilotGate_path C hUse (gates_separated E install s) (StageLayout.pilotModes n)
      (gates_avoid_pilots E install s) (-1)
  intro i hi u v hv
  rw [gateDerivative_unique_at hG hH ((hInit v).trans (hHInit v).symm) u]
  exact hPreserves i hi u hv

/-- Restarting any differentiated gate path at the input date yields the
same endpoint comparison for the actual preset means. -/
theorem pilot_signed_compare_restarted (T : Trajectory C)
    (hAllowance : ∀ u, 5 * C.Δ * ‖deriv C.B u‖ ≤ κ)
    (hM : 0 < M) (hCutoff : C.cutoff = QG.Scalar.Laboratory.labMomentumClip M)
    (hUse : uses C (StageParity.drive D (physicalS j)))
    (hRate : ∀ u ∈ Icc (-1 : ℝ) 4,
      ∑ i ∈ StageLayout.pilotModes n, |deriv (means E install s i) u| ≤ R)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) :
    ∀ a ∈ Icc (-1 : ℝ) 4, ∀ b ∈ Icc (-1 : ℝ) 4, ∀ v : x.H.E,
      (∀ i ∈ StageLayout.pilotModes n, v ∈ zeroOccupation D.toColumns i) →
      ∀ θ, |θ| ≤ C.Δ →
      ‖x.F.D (datedPilotLabel E.modes (means E install s) b) (G b ((G a).symm v)) -
        T.U θ (physicalS j * b)
          ((T.U θ (physicalS j * a)).symm (x.F.D (datedPilotLabel E.modes (means E install s) a) v))‖ ≤
        ((R * (3 / M)) * |b - a| + κ) * ‖v‖ := by
  intro a ha b hb v hv θ hθ
  obtain ⟨H, hInit, hH, hCompare⟩ :=
    pilot_signed_compare E install s C T hAllowance hM hCutoff hUse ha hRate
  have hStart : G a ((G a).symm v) = H a v :=
    ((G a).apply_symm_apply v).trans (hInit v).symm
  rw [gateDerivative_unique_at hG hH hStart b]
  exact hCompare b hb v hv θ hθ

/-- A single path starting at minus one preserves the pilot zero-occupation
subspaces and supports the comparison at every pair of active dates. -/
theorem exists_pilot_signed_compare (T : Trajectory C)
    (hAllowance : ∀ u, 5 * C.Δ * ‖deriv C.B u‖ ≤ κ)
    (hM : 0 < M) (hCutoff : C.cutoff = QG.Scalar.Laboratory.labMomentumClip M)
    (hUse : uses C (StageParity.drive D (physicalS j)))
    (hRate : ∀ u ∈ Icc (-1 : ℝ) 4,
      ∑ i ∈ StageLayout.pilotModes n, |deriv (means E install s i) u| ≤ R) :
    ∃ G : ℝ → Unitary x.H x.H, (∀ z, G (-1) z = z) ∧ GateDerivative C G ∧
      (∀ i ∈ StageLayout.pilotModes n, ∀ u,
        MapsTo (G u) (zeroOccupation D.toColumns i) (zeroOccupation D.toColumns i)) ∧
      ∀ a ∈ Icc (-1 : ℝ) 4, ∀ b ∈ Icc (-1 : ℝ) 4, ∀ v : x.H.E,
        (∀ i ∈ StageLayout.pilotModes n, v ∈ zeroOccupation D.toColumns i) →
        ∀ θ, |θ| ≤ C.Δ →
        ‖x.F.D (datedPilotLabel E.modes (means E install s) b) (G b ((G a).symm v)) -
          T.U θ (physicalS j * b)
            ((T.U θ (physicalS j * a)).symm (x.F.D (datedPilotLabel E.modes (means E install s) a) v))‖ ≤
          ((R * (3 / M)) * |b - a| + κ) * ‖v‖ := by
  obtain ⟨G, hInit, hG, hPreserves⟩ :=
    exists_pilotGate_path C hUse (gates_separated E install s) (StageLayout.pilotModes n)
      (gates_avoid_pilots E install s) (-1)
  exact ⟨G, hInit, hG, hPreserves,
    pilot_signed_compare_restarted E install s C T hAllowance hM hCutoff hUse hRate hG⟩

end PresetTable
end QG.Scalar.Measurements.Laboratory
