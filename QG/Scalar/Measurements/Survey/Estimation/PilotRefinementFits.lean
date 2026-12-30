import QG.Scalar.Measurements.Survey.Apparatus.PilotChordInverse

/-! The three errors on the original records and their literal padded chord bounds. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations
open QG.ScalarModel.Stations (Record prefixRecord)
open QG.Scalar.Laboratory.PilotChordInverse

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}

/-- The initial two fits are the actual predictions of the next pair. The
last fit is the terminal estimate on the unpadded record. -/
def refinementParameter (T : PilotPlan w P N L C) (l : Fin 3) (r : Record) : P.box :=
  if l.val = 0 then T.predict (leftArm 1) r
  else if l.val = 1 then T.predict (leftArm 2) r else T.estimate r

def refinementError (T : PilotPlan w P N L C) (l : Fin 3) (β : P.box) (r : Record) : ℝ :=
  ‖(refinementParameter T l r).val - β.val‖

theorem refinementError_nonneg (T : PilotPlan w P N L C) (l : Fin 3) (β : P.box) (r : Record) :
    0 ≤ refinementError T l β r := norm_nonneg _

theorem refinementError_diameter (T : PilotPlan w P N L C) (l : Fin 3) (β : P.box) (r : Record) :
    refinementError T l β r ≤ 2*P.radius := by
  let u := refinementParameter T l r
  have hu : ‖u.val-P.center‖ ≤ P.radius := by
    simpa only [Prior.box, Metric.mem_closedBall, dist_eq_norm] using u.property
  have hβ : ‖β.val-P.center‖ ≤ P.radius := by
    simpa only [Prior.box, Metric.mem_closedBall, dist_eq_norm] using β.property
  change ‖u.val-β.val‖ ≤ _
  calc
    _ = ‖(u.val-P.center)+(P.center-β.val)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖u.val-P.center‖ + ‖P.center-β.val‖ := norm_add_le _ _
    _ ≤ P.radius+P.radius := add_le_add hu (by simpa only [norm_sub_rev] using hβ)
    _ = _ := by ring

/-- Keep the divided rim chords, the raw grazing chords and exactly the
padded records of the canonical fitter. -/
def refinementChord (S : History → Tangent) (T : PilotPlan w P N L C)
    (l : Fin 3) (β : P.box) (r : Record) : ℝ :=
  let p := pairPrefix l r
  ‖readPair T p (leftArm l) (rightArm l) - chordPair S T p (leftArm l) (rightArm l) β.val‖

theorem refinementChord_nonneg (S : History → Tangent) (T : PilotPlan w P N L C)
    (l : Fin 3) (β : P.box) (r : Record) : 0 ≤ refinementChord S T l β r := norm_nonneg _

structure PilotFitSecants (S : History → Tangent) (T : PilotPlan w P N L C) where
  lower : Fin 3 → ℝ
  upper : Fin 3 → ℝ
  lower_pos : ∀ l, 0 < lower l
  upper_nonneg : ∀ l, 0 ≤ upper l
  bounds : ∀ l r, r ∈ T.records → T.authorized (rightArm l) r →
    ∀ β ∈ domain T l r, ∀ γ ∈ domain T l r,
      let F := chordPair S T r (leftArm l) (rightArm l)
      lower l * ‖β-γ‖ ≤ ‖F β - F γ‖ ∧ ‖F β - F γ‖ ≤ upper l * ‖β-γ‖

private theorem predict_pairPrefix (T : PilotPlan w P N L C) (l : Fin 3) (r : Record) :
    T.predict (leftArm l) (pairPrefix l r) = T.predict (leftArm l) r := by
  rw [(T.prefixLaw (leftArm l) (pairPrefix l r)).1, (T.prefixLaw (leftArm l) r).1]
  congr 1
  unfold pairPrefix
  split
  · exact StationPlacement.prefixRecord_nested r (show (leftArm l).val ≤ 2*l.val+2 by
      simp only [leftArm, Fin.val_mk]
      omega)
  · rfl

private theorem refinementParameter_eq_padded (T : PilotPlan w P N L C)
    {y : Fin 3 → Record → P.box}
    (hY : ∀ r ∈ T.records, T.estimate r = y 2 r ∧ ∀ l : Fin 3, l.val > 0 →
      T.predict (leftArm l) r = y ⟨l.val-1,by omega⟩ (prefixRecord r (leftArm l)) ∧
        T.predict (rightArm l) r = T.predict (leftArm l) r)
    (l : Fin 3) (r : Record) (hr : r ∈ T.records) :
    refinementParameter T l r = y l (pairPrefix l r) := by
  have hCases : l = 0 ∨ l = 1 ∨ l = 2 := by
    have hlt := l.isLt
    rcases (show l.val = 0 ∨ l.val = 1 ∨ l.val = 2 by omega) with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  rcases hCases with rfl | rfl | rfl
  · exact ((hY r hr).2 1 (by decide)).1
  · exact ((hY r hr).2 2 (by decide)).1
  · exact (hY r hr).1

/-- The canonical fit on the literal padded pair implies a pointwise bound
on the corresponding installed prediction or estimate. -/
theorem refinementError_le_chord {S : History → Tangent} {T : PilotPlan w P N L C}
    (Q : PilotFitSecants S T) {ε : ℝ} (cal : Calibrated S T ε)
    (hAuth : ∀ i r, T.authorized i r) (l : Fin 3) (β : P.box) (r : Record) (hr : r ∈ T.records)
    (hInside : l.val = 0 ∨ ‖β.val - (T.predict (leftArm l) r).val‖ + (N:ℝ)^(-5:ℤ) ≤
      1/(C*T.K (leftArm l))) :
    Q.lower l * refinementError T l β r ≤
      2 * refinementChord S T l β r + (Q.upper l + 1) * (N:ℝ)^(-5:ℤ) := by
  obtain ⟨y, hY, hBound⟩ := calibrated_padded_fit cal Q.lower Q.upper Q.upper_nonneg
    (fun l r _ _ => calibrated_divisors cal l r) Q.bounds
  have hParam := refinementParameter_eq_padded T hY l r hr
  unfold refinementError
  rw [hParam]
  apply hBound l r hr (hAuth _ _) β
  rw [predict_pairPrefix]
  exact hInside

/-- A common half-radius leaves room for the nearest grid point on both
later fits. The previous error is measured on the same original record. -/
theorem refinementError_le_chord_of_previous {S : History → Tangent} {T : PilotPlan w P N L C}
    (Q : PilotFitSecants S T) {ε : ℝ} (cal : Calibrated S T ε) (hAuth : ∀ i r, T.authorized i r)
    {l : Fin 3} (hl : 0 < l.val) (β : P.box) (r : Record) (hr : r ∈ T.records) {a : ℝ}
    (hMesh : (N:ℝ)^(-5:ℤ) ≤ a) (hRadius : 2*a ≤ 1/(C*T.K (leftArm l)))
    (hPrevious : refinementError T ⟨l.val-1, by omega⟩ β r ≤ a) :
    Q.lower l * refinementError T l β r ≤
      2 * refinementChord S T l β r + (Q.upper l + 1) * (N:ℝ)^(-5:ℤ) := by
  apply refinementError_le_chord Q cal hAuth l β r hr
  right
  have hPred : refinementParameter T ⟨l.val-1, by omega⟩ r = T.predict (leftArm l) r := by
    have hCases : l = 1 ∨ l = 2 := by
      have hlt := l.isLt
      rcases (show l.val = 1 ∨ l.val = 2 by omega) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hCases with rfl | rfl <;> rfl
  have hEarlier : ‖β.val - (T.predict (leftArm l) r).val‖ ≤ a := by
    rw [refinementError, hPred] at hPrevious
    rwa [norm_sub_rev]
  exact (add_le_add hEarlier hMesh).trans (by linarith)

end QG.Scalar.Measurements.Stations
