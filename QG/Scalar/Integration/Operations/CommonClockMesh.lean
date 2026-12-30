import QG.Scalar.Integration.Operations.LabSchedule
import QG.Scalar.Laboratory.Controls.PrefixMesh

/-! Traverse both laboratory presets on one physical clock mesh. -/

noncomputable section
open Filter

namespace QG.Scalar.Integration
open ScalarModel.Lab Canonical.Timing

private theorem relayWidth (s : Program) (S : ℝ) (n r : ℕ) (h : 0 ≤ link S n) :
    window S n ≤ (slot s S n r).2 / 2 := by
  unfold slot window cell
  split <;> dsimp <;> linarith

private theorem gateWidth (s : Program) (S : ℝ) (n : ℕ) (b : Bool) (h : 0 ≤ link S n) :
    window S n ≤ (gate s S n b).2 / 2 := by
  unfold gate window cell
  dsimp
  linarith

private theorem landingWidth (s : Program) (S : ℝ) (n : ℕ) (h : 0 ≤ link S n) :
    window S n ≤ (delivery s S n).2 / 2 := by
  unfold delivery window cell
  dsimp
  linarith

private theorem transverseWidth (S : ℝ) (n : ℕ) (h : 0 ≤ link S n) :
    window S n ≤ link S n / 4 / 2 := by
  unfold window cell
  linarith

private theorem mainWidth (s : Program) (S : ℝ) (n : ℕ) (h : 0 ≤ link S n) :
    ∀ a ∈ commands s S n, window S n ≤ a.2 / 2 := by
  have hlinks : ∀ a ∈ (if s.trial = .long then
      List.ofFn (fun r : Fin n => slot s S n (r.val+1))
      else if s.trial = .writer then [(guard s S - link S n, link S n / 4)] else []),
      window S n ≤ a.2 / 2 := by
    intro a ha
    split_ifs at ha
    · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp ha
      exact relayWidth s S n (r.val+1) h
    · obtain rfl := List.mem_singleton.mp ha
      exact transverseWidth S n h
    · simp at ha
  have hland : ∀ a ∈ (if s.trial = .writer ∨ s.trial = .long then [delivery s S n] else []),
      window S n ≤ a.2 / 2 := by
    intro a ha
    split_ifs at ha
    · obtain rfl := List.mem_singleton.mp ha
      exact landingWidth s S n h
    · simp at ha
  have hwrite : ∀ a ∈ (if s.writer then [gate s S n false, gate s S n true] else []),
      window S n ≤ a.2 / 2 := by
    intro a ha
    split_ifs at ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact gateWidth s S n _ h
    · simp at ha
  have hscheduled : ∀ a ∈ schedule s S n, window S n ≤ a.2 / 2 := by
    intro a ha
    simp only [schedule, List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · exact hlinks a ha
    · exact hland a ha
    · exact hwrite a ha
  intro a ha
  unfold commands includeBlank at ha
  split_ifs at ha
  · rcases List.mem_cons.mp ha with rfl | ha
    · exact landingWidth s S n h
    · exact hscheduled a ha
  · exact hscheduled a ha

private theorem checkWidth {ι : Type} (z : Check) (W : Wiring ι) (side : Rails ι)
    (S : ℝ) (n : ℕ) (h : 0 ≤ link S n) :
    ∀ a ∈ (z.steps W side S n).map Prod.snd, window S n ≤ a.2 / 2 := by
  intro a ha
  have hSecond (ha : a ∈ (if z.second = true then [gate z.site S n true] else [])) :
      window S n ≤ a.2 / 2 := by
    split_ifs at ha
    · obtain rfl := List.mem_singleton.mp ha
      exact gateWidth z.site S n true h
    · simp at ha
  cases hz : z.port with
  | standby =>
    simp only [Check.steps, hz, List.map_ofFn] at ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact relayWidth z.site S n (i.val+1) h
  | paired =>
    simp only [Check.steps, hz, List.map_append, List.map_cons, List.map_nil,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ((rfl | rfl) | ha) | ha
    · exact transverseWidth S n h
    · exact landingWidth z.site S n h
    · by_cases hw : z.site.writer = true
      · simp only [hw, ite_true, List.map_cons, List.map_nil, List.mem_singleton] at ha
        rw [ha]
        exact gateWidth z.site S n false h
      · simp [hw] at ha
    · by_cases h₂ : z.second = true
      · simp only [h₂, ite_true, List.map_cons, List.map_nil, List.mem_singleton] at ha
        rw [ha]
        exact gateWidth z.site S n true h
      · simp [h₂] at ha
  | record last | memory last =>
    cases last <;> simp only [Check.steps, hz, Bool.false_eq_true, ite_false, ite_true,
      List.map_nil, List.not_mem_nil] at ha
    all_goals
      first
      | contradiction
      | exact hSecond (by
          by_cases h₂ : z.second = true <;>
          simp [h₂] at ha ⊢
          exact ha)

/-- The normal program and the calibration preset use one slab and mesh.
The count bound includes up to eight additional requested dates. -/
theorem LabCalendar.meshForPresets (C : LabCalendar) (j : ℕ) {ι : Type}
    (W : Wiring ι) (side : Rails ι) (s : Program) (z : Check)
    (extra : List ℝ) (hCount : extra.length ≤ 8) {δ Δ : ℝ}
    (hExtra : ∀ a ∈ extra, a ∈ Set.Icc (-C.span j) (4 * C.span j))
    (hDisplacement : C.span j * Δ ≤ δ * window (C.span j) (C.links j))
    (hWidth : 2 * C.span j / (C.links j : ℝ) ^ 4 < δ * window (C.span j) (C.links j))
    (hδ : δ ≤ 1) :
    ∃ k : ℕ, ∃ dates : Fin (k+1) → ℝ,
      mesh dates (-C.span j) (4 * C.span j) (C.span j) (C.links j) ∧
      (∀ a ∈ commands s (C.span j) (C.links j),
        traversed dates (C.span j) δ Δ (C.links j) a) ∧
      (∀ a ∈ (z.steps W side (C.span j) (C.links j)).map Prod.snd,
        traversed dates (C.span j) δ Δ (C.links j) a) ∧
      ∀ a ∈ extra, a ∈ Set.range dates := by
  let main := commands s (C.span j) (C.links j)
  let check := (z.steps W side (C.span j) (C.links j)).map Prod.snd
  have hS := C.span_pos j
  have hN := C.links_ge j
  have hLink : 0 ≤ link (C.span j) (C.links j) :=
    div_nonneg hS.le (Nat.cast_nonneg _)
  have hWin : 0 ≤ window (C.span j) (C.links j) := by
    unfold window cell
    positivity
  have hWindow : δ * window (C.span j) (C.links j) ≤ window (C.span j) (C.links j) :=
    mul_le_of_le_one_left hWin hδ
  have hMain : main.length ≤ C.links j + 4 :=
    QG.Scalar.Laboratory.mainCommands_length s (C.span j) (C.links j)
  have hCheck : check.length ≤ C.links j + 4 :=
    QG.Scalar.Laboratory.calibrationCommands_length z W side (C.span j) (C.links j)
  have hSlots : ∀ a ∈ main ++ check, -C.span j ≤ a.1 - a.2/2 ∧
      a.1 + a.2/2 ≤ 4 * C.span j ∧ δ * window (C.span j) (C.links j) ≤ a.2/2 := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · have hi := QG.Scalar.Laboratory.main_commands_interior s hS hN ha
      exact ⟨hi.2.1.le, hi.2.2.le, hWindow.trans (mainWidth s _ _ hLink a ha)⟩
    · have hi := QG.Scalar.Laboratory.calibration_commands_interior z W side hS hN ha
      exact ⟨hi.2.1.le, hi.2.2.le, hWindow.trans (checkWidth z W side _ _ hLink a ha)⟩
  have hSize : 4 * (main ++ check).length + extra.length ≤ 8 * C.links j + 40 := by
    rw [List.length_append]
    omega
  obtain ⟨k, dates, hm, ht, hRead⟩ := QG.Scalar.Laboratory.clockMesh_for_slots hS (by omega : 0 < C.links j)
    (by linarith : -C.span j ≤ 4 * C.span j) (by ring_nf; rfl)
    hDisplacement hWidth (main ++ check) extra hSize hSlots hExtra
  exact ⟨k, dates, hm, fun a ha => ht a (List.mem_append_left _ ha),
    fun a ha => ht a (List.mem_append_right _ ha), hRead⟩

/-- Once the common link count diverges, the slot-width requirement
holds at every prescribed positive tolerance, including on a selected
stage sequence tending to infinity. -/
theorem LabCalendar.clockWidth_eventually (C : LabCalendar) (hLinks : Tendsto C.links atTop atTop)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop,
      2 * C.span j / (C.links j : ℝ) ^ 4 < δ * window (C.span j) (C.links j) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2000 / δ)
  filter_upwards [hLinks.eventually_ge_atTop N] with j hj
  let n : ℝ := C.links j
  let S := C.span j
  have hS : 0 < S := C.span_pos j
  have hn1 : 1 ≤ n := by
    have := C.links_ge j
    unfold n
    exact_mod_cast (by omega : 1 ≤ C.links j)
  have hn : 0 < n := zero_lt_one.trans_le hn1
  have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr hj
  have hδn : 2000 < δ * n := by
    have := (div_lt_iff₀ hδ).mp (hN.trans_le hNn)
    simpa only [mul_comm] using this
  have hCube : n ≤ n ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hn1 (by decide : 1 ≤ 3)
  have hNumerator : 2000 * S < (δ * S) * n ^ 3 := by
    have h := (mul_lt_mul_of_pos_right
      (hδn.trans_le (mul_le_mul_of_nonneg_left hCube hδ.le)) hS)
    calc
      2000 * S < (δ * n ^ 3) * S := h
      _ = (δ * S) * n ^ 3 := by ring
  change 2 * S / n ^ 4 < δ * (S / n / 10 / 100)
  calc
    2 * S / n ^ 4 = (2000 * S) / (1000 * n ^ 4) := by field_simp; ring
    _ < (δ * S) * n ^ 3 / (1000 * n ^ 4) :=
      (div_lt_div_iff_of_pos_right (by positivity)).mpr hNumerator
    _ = δ * (S / n / 10 / 100) := by field_simp; ring

end QG.Scalar.Integration
