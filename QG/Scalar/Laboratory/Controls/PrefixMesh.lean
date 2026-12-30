import QG.Scalar.Laboratory.Controls.Mesh
import QG.Scalar.Laboratory.Controls.Calendar

/-! Insert the complete geometric slot prefixes of both calendars,
including the exact requested read time. -/

noncomputable section

namespace QG.Scalar.Laboratory

open QG.ScalarModel.Lab QG.Canonical.Timing

private def slotMarks (S δ : ℝ) (n : ℕ) (a : ℝ × ℝ) : List ℝ :=
  [a.1 - a.2/2, a.1 + a.2/2, a.1 - δ*window S n, a.1 + δ*window S n]

/-- Put both faces of every slot, both confidence marks and every
requested date on the same prefix mesh. -/
theorem clockMesh_for_slots {L U S δ Δ : ℝ} {n : ℕ}
    (hS : 0 < S) (hn : 0 < n) (hLU : L ≤ U) (hSlab : U - L ≤ 5*S)
    (hΔ : S*Δ ≤ δ*window S n) (hWidth : 2*S/(n : ℝ)^4 < δ*window S n)
    (slots : List (ℝ × ℝ)) (extra : List ℝ)
    (hCount : 4*slots.length + extra.length ≤ 8*n+40)
    (hFaces : ∀ a ∈ slots, L ≤ a.1-a.2/2 ∧ a.1+a.2/2 ≤ U ∧ δ*window S n ≤ a.2/2)
    (hExtra : ∀ a ∈ extra, a ∈ Set.Icc L U) :
    ∃ k : ℕ, ∃ dates : Fin (k+1) → ℝ,
      mesh dates L U S n ∧ (∀ a ∈ slots, traversed dates S δ Δ n a) ∧
      ∀ a ∈ extra, a ∈ Set.range dates := by
  classical
  let marks := ((slots.flatMap (slotMarks S δ n)) ++ extra).toFinset
  have hWin : 0 ≤ δ*window S n := le_of_lt ((show 0 ≤ 2*S/(n : ℝ)^4 by positivity).trans_lt hWidth)
  have hMarks : (↑marks : Set ℝ) ⊆ Set.Icc L U := by
    intro x hx
    have hm : x ∈ slots.flatMap (slotMarks S δ n) ++ extra :=
      List.mem_toFinset.mp (Finset.mem_coe.mp hx)
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hm
      obtain ⟨hL, hU, hw⟩ := hFaces a ha
      simp only [slotMarks, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    · exact hExtra x hm
  have hLength : (slots.flatMap (slotMarks S δ n)).length = 4 * slots.length := by
    rw [List.length_flatMap]
    simp [slotMarks]
    omega
  have hCard : marks.card ≤ 8*n+40 := (List.toFinset_card_le (l := _)).trans (by
    rwa [List.length_append, hLength])
  obtain ⟨k, dates, hMesh, hRange⟩ := clockMesh_with_dates hS hn hLU hSlab marks hMarks hCard
  have hSlot (a : ℝ × ℝ) (ha : a ∈ slots) (x : ℝ) (hx : x ∈ slotMarks S δ n a) :
      x ∈ Set.range dates :=
    hRange (Finset.mem_coe.mpr (List.mem_toFinset.mpr
      (List.mem_append_left _ (List.mem_flatMap.mpr ⟨a, ha, hx⟩))))
  refine ⟨k, dates, hMesh, fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨hBracket, hCross⟩ := clockBracket_at_slot hS hn hΔ hWidth a
    exact ⟨hSlot a ha _ (by simp [slotMarks]), hSlot a ha _ (by simp [slotMarks]),
      _, hSlot a ha _ (by simp [slotMarks]), _, hSlot a ha _ (by simp [slotMarks]),
      hBracket, hCross⟩
  · exact hRange (Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_append_right _ ha)))

theorem mainCommands_length (s : Program) (S : ℝ) (n : ℕ) :
    (commands s S n).length ≤ n + 4 := by
  unfold commands includeBlank schedule
  split_ifs <;> simp_all

theorem calibrationCommands_length {ι : Type} (z : Check) (R : Wiring ι) (side : Rails ι)
    (S : ℝ) (n : ℕ) : ((z.steps R side S n).map Prod.snd).length ≤ n + 4 := by
  rw [List.length_map]
  cases hp : z.port <;> simp only [Check.steps, hp, List.length_ofFn, List.length_append]
  all_goals try split_ifs
  all_goals simp_all

end QG.Scalar.Laboratory
