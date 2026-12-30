import QG.Scalar.Measurements.Survey.Estimation.PilotMinimizer
import QG.Scalar.Measurements.Survey.Apparatus.PilotChordInverse

/-! The causal two-chord fits computed before the pilot plan is assembled. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations
open QG.ScalarModel.Stations (Record prefixRecord)
open QG.Scalar.Laboratory.PilotChordInverse (leftArm rightArm pairPrefix)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}

/-- The inputs needed to compute predictions, independent of a completed
`PilotPlan`. In particular, the arms are indexed by predicted parameters. -/
structure PilotPrediction (w : Field x) (P : Prior e χ b H) (N : ℕ) (L C : ℝ) where
  S : History → Tangent
  arms : Fin 6 → P.box → Arm w L
  K : Fin 6 → ℝ
  h₀ : ℝ → ℝ
  rim : P.box
  cap_pos : 0 < C
  carrier_pos : ∀ i, 0 < K i

namespace PilotPrediction

variable (D : PilotPrediction w P N L C)

def grid : Finset P.box := pilotGrid N D.rim

private def initial : ↥D.grid := ⟨D.rim, rim_mem_pilotGrid N D.rim⟩

/-- The fit uses the entire grid at the first pair and its intersection with
the closed ball of the left arm at both later pairs. -/
def inside (l : Fin 3) (u β : P.box) : Prop :=
  l.val = 0 ∨ ‖β.val-u.val‖ ≤ 1/(C*D.K (leftArm l))

private theorem inside_self (l : Fin 3) (u : P.box) : D.inside l u u := by
  right
  rw [sub_self, norm_zero]
  exact div_nonneg zero_le_one (mul_nonneg D.cap_pos.le (D.carrier_pos _).le)

def armChord (u : P.box) (i : Fin 6) (read : ℕ) (β : Param) : ℝ :=
  let a := D.arms i u
  let chord := ‖cis (2*Real.pi*read/a.P) - cis (-QG.Canonical.Stations.phase D.S P a β)‖
  let m := ∫ t in (0 : ℝ)..1, (∫ v in (0 : ℝ)..t, D.h₀ v)^2
  if i.val < 2 then chord / (D.K i*(a.stop-a.start)*m/2) else chord

/-- The literal objective is defined for every natural pair of readings,
including padded and other impossible words. -/
def objective (l : Fin 3) (u : P.box) (readLeft readRight : ℕ) (β : Param) : ℝ :=
  D.armChord u (leftArm l) readLeft β ^ 2 + D.armChord u (rightArm l) readRight β ^ 2

private def choose (l : Fin 3) (u : ↥D.grid) (r : Record) : ↥D.grid :=
  pilotGridMinimizer D.grid (D.inside l u.val)
    (fun β => D.objective l u.val (r (leftArm l)) (r (rightArm l)) β.val) u (D.inside_self l u.val)

private theorem choose_congr (l : Fin 3) (u : ↥D.grid) {r s : Record}
    (hl : r (leftArm l) = s (leftArm l)) (hr : r (rightArm l) = s (rightArm l)) :
    D.choose l u r = D.choose l u s := by
  unfold choose
  rw [hl, hr]

private def first (r : Record) : ↥D.grid := D.choose 0 D.initial r
private def second (r : Record) : ↥D.grid := D.choose 1 (D.first r) r

private theorem first_prefix (r : Record) (i : Fin 6) (hi : 2 ≤ i.val) :
    D.first r = D.first (prefixRecord r i) := by
  apply D.choose_congr
  · rw [prefixRecord, ite_eq_left (show leftArm 0 < i from (by decide : (leftArm 0).val < 2).trans_le hi)]
  · rw [prefixRecord, ite_eq_left (show rightArm 0 < i from (by decide : (rightArm 0).val < 2).trans_le hi)]

private theorem second_prefix (r : Record) (i : Fin 6) (hi : 4 ≤ i.val) :
    D.second r = D.second (prefixRecord r i) := by
  unfold second
  rw [← D.first_prefix r i (by omega)]
  apply D.choose_congr
  · rw [prefixRecord, ite_eq_left (show leftArm 1 < i from (by decide : (leftArm 1).val < 4).trans_le hi)]
  · rw [prefixRecord, ite_eq_left (show rightArm 1 < i from (by decide : (rightArm 1).val < 4).trans_le hi)]

private def anchor (l : Fin 3) (r : Record) : ↥D.grid :=
  if l.val = 0 then D.initial else if l.val = 1 then D.first r else D.second r

private def pairIndex (i : Fin 6) : Fin 3 := ⟨i.val / 2, by omega⟩

private theorem pairIndex_left (l : Fin 3) : pairIndex (leftArm l) = l := by
  apply Fin.ext
  change 2*l.val / 2 = l.val
  omega

private theorem pairIndex_right (l : Fin 3) : pairIndex (rightArm l) = l := by
  apply Fin.ext
  change (2*l.val+1) / 2 = l.val
  omega

/-- The two arms of each pair use one prediction. The earlier pairs
determine the next prediction even on records carrying impossible readings. -/
def predict (i : Fin 6) (r : Record) : P.box := (D.anchor (pairIndex i) r).val

def y (l : Fin 3) (r : Record) : P.box := (D.choose l (D.anchor l r) r).val

def estimate (r : Record) : P.box := D.y 2 r

theorem predict_prefix (i : Fin 6) (r : Record) : D.predict i r = D.predict i (prefixRecord r i) := by
  have hi : i.val < 6 := i.isLt
  unfold predict anchor
  change (if i.val/2 = 0 then D.initial else if i.val/2 = 1 then D.first r else D.second r).val =
    (if i.val/2 = 0 then D.initial else if i.val/2 = 1 then D.first (prefixRecord r i)
      else D.second (prefixRecord r i)).val
  by_cases h₀ : i.val/2 = 0
  · simp only [ite_eq_left h₀]
  by_cases h₁ : i.val/2 = 1
  · rw [ite_eq_right h₀, ite_eq_right h₀, ite_eq_left h₁, ite_eq_left h₁, D.first_prefix r i (by omega)]
  · rw [ite_eq_right h₀, ite_eq_right h₀, ite_eq_right h₁, ite_eq_right h₁, D.second_prefix r i (by omega)]

theorem arms_prefix (i : Fin 6) (r : Record) :
    D.arms i (D.predict i r) = D.arms i (D.predict i (prefixRecord r i)) :=
  congrArg (D.arms i) (D.predict_prefix i r)

theorem predict_mem_grid (i : Fin 6) (r : Record) : D.predict i r ∈ D.grid :=
  (D.anchor (pairIndex i) r).property

private theorem predict_left (l : Fin 3) (r : Record) : D.predict (leftArm l) r = (D.anchor l r).val := by
  rw [predict, pairIndex_left]

theorem predict_pair (l : Fin 3) (r : Record) : D.predict (rightArm l) r = D.predict (leftArm l) r := by
  rw [predict, predict, pairIndex_left, pairIndex_right]

theorem predict_left_eq_earlier (l : Fin 3) (hl : 0 < l.val) (r : Record) :
    D.predict (leftArm l) r = D.y ⟨l.val-1, by omega⟩ (prefixRecord r (leftArm l)) := by
  rw [D.predict_prefix (leftArm l) r, D.predict_left]
  have hCases : l = 1 ∨ l = 2 := by
    have hlt := l.isLt
    rcases (show l.val = 1 ∨ l.val = 2 by omega) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  rcases hCases with rfl | rfl <;> rfl

theorem y_pairPrefix (l : Fin 3) (r : Record) : D.y l (pairPrefix l r) = D.y l r := by
  have hCases : l = 0 ∨ l = 1 ∨ l = 2 := by
    have hlt := l.isLt
    rcases (show l.val = 0 ∨ l.val = 1 ∨ l.val = 2 by omega) with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  rcases hCases with rfl | rfl | rfl
  · exact (congrArg Subtype.val (D.first_prefix r 2 (by decide))).symm
  · exact (congrArg Subtype.val (D.second_prefix r 4 (by decide))).symm
  · rfl

/-- The exact two-chord choice belongs to the grid and to its own local
search domain and attains the minimum there. -/
theorem y_minimizes (l : Fin 3) (r : Record) :
    D.y l r ∈ D.grid ∧ D.inside l (D.predict (leftArm l) r) (D.y l r) ∧
      ∀ u ∈ D.grid, D.inside l (D.predict (leftArm l) r) u →
        D.objective l (D.predict (leftArm l) r) (r (leftArm l)) (r (rightArm l)) (D.y l r).val ≤
          D.objective l (D.predict (leftArm l) r) (r (leftArm l)) (r (rightArm l)) u.val := by
  rw [D.predict_left]
  let u := D.anchor l r
  obtain ⟨hInside, hMin⟩ := pilotGridMinimizer_spec D.grid (D.inside l u.val)
    (fun β => D.objective l u.val (r (leftArm l)) (r (rightArm l)) β.val) u (D.inside_self l u.val)
  exact ⟨(D.choose l u r).property, hInside, fun v hv hi => (hMin v hv hi).1⟩

end PilotPrediction
end QG.Scalar.Measurements.Stations
