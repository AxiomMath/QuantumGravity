import QG.Scalar.BlackHoles.Records.Outgoing.FieldGram
import QG.Scalar.BlackHoles.Records.Outgoing.ReflectionGate

/-! The exact arming and return permutations on the full installed product. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven

variable {c : Constants} {x : Realized c} {F : Barrier}
variable {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀} {E : Base x d R}
variable {f : Factors x} {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
variable {C δ : ℝ} {G : Housing M d R s₀ C δ} {T : Ports E t}
variable {H : HousingTensor G} {P : PortBank T}

private abbrev GateLabels (d : Mesh) (R : ℝ) (s₀ : ℕ) :=
  Option (LevelIndex d R s₀) × Bool

private def alterColumn (σ : GateLabels d R s₀ → GateLabels d R s₀)
    (a : JointColumn H P) : JointColumn H P :=
  { a with level := (σ (a.level, a.armed)).1, armed := (σ (a.level, a.armed)).2 }

private theorem alterColumn_involutive {σ : GateLabels d R s₀ → GateLabels d R s₀}
    (hs : Function.Involutive σ) : Function.Involutive (alterColumn (H := H) (P := P) σ) := by
  intro a
  cases a
  simp only [alterColumn, Prod.mk.eta]
  rw [hs _]

private theorem alterColumn_inner {σ : GateLabels d R s₀ → GateLabels d R s₀}
    (hs : Function.Involutive σ) (a b : JointColumn H P) :
    ⟪(alterColumn σ a).vector, (alterColumn σ b).vector⟫_ℂ = ⟪a.vector, b.vector⟫_ℂ := by
  rw [jointColumn_inner, jointColumn_inner]
  have hlabel :
      ((alterColumn σ a).level, (alterColumn σ a).armed, (alterColumn σ a).number) =
        ((alterColumn σ b).level, (alterColumn σ b).armed, (alterColumn σ b).number) ↔
      (a.level, a.armed, a.number) = (b.level, b.armed, b.number) := by
    simp only [alterColumn, Prod.mk.injEq]
    constructor
    · rintro ⟨hl, ha, hn⟩
      have hp := hs.injective (Prod.ext hl ha)
      exact ⟨congrArg (fun x : GateLabels d R s₀ => x.1) hp,
        congrArg (fun x : GateLabels d R s₀ => x.2) hp, hn⟩
    · rintro ⟨hl, ha, hn⟩
      rw [hl, ha]
      exact ⟨rfl, rfl, hn⟩
  rw [if_congr hlabel] <;> rfl

private def armLabels (a : GateLabels d R s₀) : GateLabels d R s₀ :=
  (a.1, if a.1.isSome then !a.2 else a.2)

private theorem armLabels_involutive : Function.Involutive (armLabels (d := d) (R := R) (s₀ := s₀)) := by
  rintro ⟨a, b⟩
  cases a <;> cases b <;> rfl

private def returnLabels (a : GateLabels d R s₀) : GateLabels d R s₀ :=
  if a.2 then
    match a.1 with
    | none => (some (parked d R s₀), a.2)
    | some s => if s = parked d R s₀ then (none, a.2) else a
  else a

private theorem returnLabels_involutive :
    Function.Involutive (returnLabels (d := d) (R := R) (s₀ := s₀)) := by
  rintro ⟨a, b⟩
  cases b
  · rfl
  · cases a with
    | none => simp [returnLabels]
    | some s =>
      by_cases h : s = parked d R s₀
      · subst s
        simp [returnLabels]
      · simp [returnLabels, h]

/-- Flip the arming bit on the exact housed sector and fix the empty
sector and the orthogonal complement of the complete occupied span. -/
def armingGate (H : HousingTensor G) (P : PortBank T) : Unitary E.kit.H E.kit.H :=
  columnInvolutionUnitary (JointColumn.vector (H := H) (P := P)) (alterColumn armLabels)

theorem armingGate_apply (a : JointColumn H P) :
    armingGate H P a.vector = a.armedVector := by
  rw [armingGate, columnInvolutionUnitary_apply _ _
    (alterColumn_involutive armLabels_involutive) (alterColumn_inner armLabels_involutive)]
  cases a with
  | mk level armed number soft rest rotor =>
    cases level <;> rfl

/-- Exchange the parked and empty columns under the arming bit, for
every port configuration and all three spectator factors. -/
def returnGate (H : HousingTensor G) (P : PortBank T) : Unitary E.kit.H E.kit.H :=
  columnInvolutionUnitary (JointColumn.vector (H := H) (P := P)) (alterColumn returnLabels)

theorem returnGate_apply (a : JointColumn H P) :
    returnGate H P a.vector = a.returned := by
  rw [returnGate, columnInvolutionUnitary_apply _ _
    (alterColumn_involutive returnLabels_involutive) (alterColumn_inner returnLabels_involutive)]
  cases a with
  | mk level armed number soft rest rotor =>
    cases armed
    · rfl
    · cases level with
      | none => rfl
      | some s =>
        by_cases h : s = parked d R s₀ <;>
          simp [JointColumn.returned, alterColumn, returnLabels, h]

/-- Exact canonical arming generator and coherent applied-column estimate. -/
def armingPulse_tracks (H : HousingTensor G) (P : PortBank T)
    {a b : ℝ} (hab : a < b) (φ : ℝ → ℝ) (hφ : smoothDensity φ a b) (hδ : 0 ≤ δ) :
    LogTracks H P (positivePulse (armingGate H P) hab φ hφ) JointColumn.armedVector δ :=
  positivePulse_logTracks _ hab φ hφ hδ armingGate_apply
    (columnInvolutionUnitary_fixed _ _)

/-- Exact return generator and fixed action on the complement. -/
def returnPulse_tracks (H : HousingTensor G) (P : PortBank T)
    {a b : ℝ} (hab : a < b) (φ : ℝ → ℝ) (hφ : smoothDensity φ a b) (hδ : 0 ≤ δ) :
    LogTracks H P (positivePulse (returnGate H P) hab φ hφ) JointColumn.returned δ :=
  positivePulse_logTracks _ hab φ hφ hδ returnGate_apply
    (columnInvolutionUnitary_fixed _ _)

theorem armingPulse_applied (H : HousingTensor G) (P : PortBank T)
    {a b : ℝ} (hab : a < b) (φ : ℝ → ℝ) (hφ : smoothDensity φ a b) (hδ : 0 ≤ δ) :
    JointColumn.applied H P (positivePulse (armingGate H P) hab φ hφ) JointColumn.armedVector δ :=
  positivePulse_jointColumn_applied _ hab φ hφ hδ armingGate_apply

theorem returnPulse_applied (H : HousingTensor G) (P : PortBank T)
    {a b : ℝ} (hab : a < b) (φ : ℝ → ℝ) (hφ : smoothDensity φ a b) (hδ : 0 ≤ δ) :
    JointColumn.applied H P (positivePulse (returnGate H P) hab φ hφ) JointColumn.returned δ :=
  positivePulse_jointColumn_applied _ hab φ hφ hδ returnGate_apply

end QG.Scalar.Records
