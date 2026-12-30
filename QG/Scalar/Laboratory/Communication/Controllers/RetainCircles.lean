import QG.Scalar.Measurements.Laboratory.ElementaryCut
import QG.Scalar.Laboratory.Communication.Offers.StageParity

/-! Retain the fixed circle and its selected trajectory at registration. -/

noncomputable section

open scoped Classical
open QG.ScalarModel QG.Recognition QG.Canonical.Timing QG.Canonical.InstalledSupply
open QG.ScalarModel.Lab (Ordinary Means Step)
open QG.Scalar.Laboratory (labStepSeparated labStep_involution)
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Measurements.Laboratory.Registration

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {c : Constants} (r : Registration c)
variable {ι : Type} [Fintype ι]
  {A : OscFrame (baseField c) ι} {A' : OscFrame r.field ι}
  {D : Ordinary A} {D' : Ordinary A'}
  {S ε : ℝ} {y : Means ι} {g : List (Step ι)} {slots : List (ℝ × ℝ)}

omit [Fintype ι] in
private theorem does_iff (hD : D'.toColumns = D.toColumns)
    (V : Unitary (base c).H (base c).H) (k : Step ι) :
    does D' V k ↔ does D V k := by
  obtain ⟨T, hT⟩ := D
  obtain ⟨T', hT'⟩ := D'
  change T' = T at hD
  subst T'
  cases k <;> rfl

/-- The same generators, slot rates, drive and pulse on the registered field. -/
def circle (hp : A'.p = A.p) (hD : D'.toColumns = D.toColumns)
    (C : Circle D S ε y g slots) : Circle D' S ε y g slots :=
  { C with
    gates := fun i => by
      obtain ⟨hSA, hNorm, V, hDoes, hExp, hFix⟩ := C.gates i
      exact ⟨hSA, hNorm, V, (r.does_iff hD V _).2 hDoes, hExp, hFix⟩
    step := fun t ht => by
      rw [r.ordinary, hp]
      exact C.step t ht }

/-- The same fibrewise evolution on the retained circle. -/
def trajectory (hp : A'.p = A.p) (hD : D'.toColumns = D.toColumns)
    {C : Circle D S ε y g slots} (P : Trajectory C) :
    Trajectory (r.circle hp hD C) :=
  ⟨P.U, P.initial, P.continuous, P.derivative⟩

private theorem choose_eq_of_pred_eq {α : Type} {p q : α → Prop}
    (h : p = q) (hp : ∃ a, p a) (hq : ∃ a, q a) :
    hp.choose = hq.choose := by
  cases h
  rfl

private theorem drive_generator_eq (hD : D'.toColumns = D.toColumns) (S : ℝ)
    (k : Step ι) :
    (StageParity.drive D' S).generator k = (StageParity.drive D S).generator k := by
  by_cases hk : labStepSeparated k
  · have hPred :
        (fun V : Unitary (base c).H (base c).H => Function.Involutive V ∧ does D' V k) =
        (fun V : Unitary (base c).H (base c).H => Function.Involutive V ∧ does D V k) := by
      funext V
      rw [r.does_iff hD]
    have hChoice := choose_eq_of_pred_eq hPred (labStep_involution D' k hk)
      (labStep_involution D k hk)
    simp only [StageParity.drive, dite_eq_left hk]
    exact congrArg (fun V : Unitary (base c).H (base c).H =>
      (Real.pi / 2) • (1 - unitaryOp V)) hChoice
  · simp only [StageParity.drive, dite_eq_right hk]
    rfl

/-- A retained circle uses the registered frame's same chosen logarithms and
the same firing levels. -/
theorem circle_uses (hp : A'.p = A.p) (hD : D'.toColumns = D.toColumns)
    {C : Circle D S ε y g slots} (h : uses C (StageParity.drive D S)) :
    uses (r.circle hp hD C) (StageParity.drive D' S) := by
  intro i
  exact ⟨(h i).1.trans (r.drive_generator_eq hD S (g.get i)).symm, (h i).2⟩

private def reverseBank {n : ℕ} (B : DialBank r.x n) : DialBank (base c) n := { B with }

/-- The selected pulse and trajectory retain their guarantees for every
admissible bank on the registered field. -/
def selected {m n : ℕ} {M ρ η δ : ℝ}
    {F : Canonical.Spares.Frame D m} {F' : Canonical.Spares.Frame D' m}
    (hp : A'.p = A.p) (hD : D'.toColumns = D.toColumns)
    (hqF : F'.q = F.q) (hpF : F'.p = F.p)
    (P : StageCircles.Selected (S := S) (ε := ε) (y := y) (g := g) (slots := slots)
      F M ρ η n δ) :
    StageCircles.Selected (S := S) (ε := ε) (y := y) (g := g) (slots := slots)
      F' M ρ η n δ :=
  { circle := r.circle hp hD P.circle
    trajectory := r.trajectory hp hD P.trajectory
    clip_eq := P.clip_eq
    pulse_radius := P.pulse_radius
    pulse_window := P.pulse_window
    pulse_budget := P.pulse_budget
    commute_bank := fun k B hB T hT z => by
      let B₀ := r.reverseBank B
      have hB₀ : Canonical.Spares.disjointClock F B₀ := by
        simp only [Canonical.Spares.disjointClock, hqF, hpF] at hB
        exact hB
      exact P.commute_bank k B₀ hB₀ T hT z }

end QG.Scalar.Measurements.Laboratory.Registration
