import QG.Scalar.Laboratory.Communication.Offers.TrialReadPaired

/-! The comparison isometries and the scalar reductions of the original
main read. The gate is normalized at the actual offer. -/

noncomputable section

open Set ContinuousLinearMap
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing
open private main_origin_live from QG.Scalar.Laboratory.Communication.Offers.PressedLanding
open private held_writer_disjoint from QG.Scalar.Laboratory.Communication.Offers.HeldRelay

variable {c : Constants} {x : Realized c} {w : Field x} {n : ℕ}
  {A : OscFrame w (StageIndex n)} {D : Ordinary A}

/-- The common ordinary vacancy check for the original main read. -/
def MainReadVacant (s : Program) (b : StageIndex n → ℕ) : Prop :=
  MainRailVacant b ∧ ∀ k j, ready ((StageLayout.wiring n).memories s k j) b

/-- The origin press followed by the actual gate to the read date
and the same ordinary-to-physical gauge. -/
def mainReadPressed (D : Ordinary A) (s : Program) (G : ℝ → Unitary x.H x.H)
    (S a : ℝ) (J : Unitary x.H x.H) (i : Lab.Letter) : Iso x.H x.H :=
  J.toLinearIsometry.comp ((G (a/S)).toLinearIsometry.comp
    (QG.Scalar.Laboratory.labPressedWriter D.toColumns ((StageLayout.wiring n).origin s) (main_origin_live s) i))

theorem mainReadPressed_apply (D : Ordinary A) (s : Program) (G : ℝ → Unitary x.H x.H)
    (S a : ℝ) (J : Unitary x.H x.H) (i : Lab.Letter) (b : StageIndex n → ℕ) (u : D.rem.E) :
    mainReadPressed D s G S a J i (D.V b u) =
      J (G (a/S) (D.V (pressed ((StageLayout.wiring n).origin s) i b) u)) := by
  change J (G (a/S) (QG.Scalar.Laboratory.labPressedWriter D.toColumns _ (main_origin_live s) i (D.V b u))) = _
  rw [QG.Scalar.Laboratory.labPressedWriter_apply]

theorem mainReadPressed_orthogonal (D : Ordinary A) (s : Program)
    (G : ℝ → Unitary x.H x.H) (S a : ℝ) (J : Unitary x.H x.H) :
    OrthogonalFamily ℂ (fun _ : Lab.Letter => x.H.E) (mainReadPressed D s G S a J) := by
  intro i j hij u v
  change ⟪J (G (a/S) (QG.Scalar.Laboratory.labPressedWriter D.toColumns _ (main_origin_live s) i u)),
    J (G (a/S) (QG.Scalar.Laboratory.labPressedWriter D.toColumns _ (main_origin_live s) j v))⟫_ℂ = 0
  rw [J.inner_map_map, (G _).inner_map_map]
  exact QG.Scalar.Laboratory.labPressedWriter_orthogonal D.toColumns _ (main_origin_live s) hij u v

theorem mainRead_scalar_entry (q : ℂ) (i j : Lab.Letter) :
    ⟪ket i, (q • (1 : Op (Register Lab.Letter))) (ket j)⟫_ℂ =
      q * ⟪ket i, ket j⟫_ℂ := by
  rw [smul_apply, one_apply_eq_self, inner_smul_right]

theorem mainRead_ideal_of_reached (s : Program) (k : Use) (h : reached s = true)
    (B : Op (Register Report)) :
    ideal {s with accept := true} k B = idealWord s k B := by
  have h' : reached {s with accept := true} = true := h
  rw [ideal, ite_eq_left ⟨rfl, h'⟩]
  rfl

theorem mainRead_ideal_of_held (s : Program) (k : Use) (h : reached s = false)
    (B : Op (Register Report)) :
    ideal {s with accept := true} k B = ev (ket (0,0)) (idealWord s k B) • 1 := by
  have h' : reached {s with accept := true} = false := h
  rw [ideal, ite_eq_right (fun h => by rw [h'] at h; exact Bool.false_ne_true h.2)]
  rfl

theorem mainRead_ideal_zero (s : Program) (k : Use) (B : Op (Register Report)) :
    ev (ket (0,0)) (ideal {s with accept := true} k B) = ev (ket (0,0)) (idealWord s k B) := by
  by_cases h : reached s = true
  · rw [mainRead_ideal_of_reached s k h]
  · rw [mainRead_ideal_of_held s k (Bool.eq_false_of_not_eq_true h)]
    change ⟪ket ((0,0) : Lab.Letter), _⟫_ℂ = _
    rw [mainRead_scalar_entry, QG.Scalar.Records.ket_inner (0,0) (0,0), ite_eq_left rfl, mul_one]

theorem mainRead_idealWord_quantum (s : Program) (k : Use)
    (hq : k = .entry ∨ s.coherent = true ∧ s.writer = true) (B : Op (Register Report)) :
    idealWord s k B = Canonical.Timing.oneWord B := by
  unfold idealWord Canonical.Timing.oneWord fromWord
  rw [ite_eq_right (fun h => hq.elim h.2 (fun hh => h.1 hh.2)),
    ite_eq_left (hq.elim Or.inr (fun h => Or.inl h.1))]

theorem mainRead_idealWord_disabled (s : Program) (k : Use)
    (hw : s.writer = false) (hk : k ≠ .entry) (B : Op (Register Report)) :
    idealWord s k B = ev (ket (some (none,none))) B • 1 := by
  rw [idealWord, ite_eq_left ⟨by simp [hw], hk⟩]

theorem mainRead_idealWord_scalar_held (s : Program) (k : Use)
    (h : reached s = false) (q : ℂ) (B : Op (Register Report))
    (hq : ⟪ket ((0,0) : Lab.Letter), idealWord s k B (ket (0,0))⟫_ℂ = q) :
    ideal {s with accept := true} k B = q • 1 := by
  rw [mainRead_ideal_of_held s k h]
  change ⟪ket ((0,0) : Lab.Letter), idealWord s k B (ket (0,0))⟫_ℂ • _ = _
  rw [hq]

theorem mainRead_pressed_ready (s : Program) (I : Rails (StageIndex n))
    (hI : Disjoint (range (Function.uncurry I))
      (range (fun p : Bool × Bool × Fin 4 => (StageLayout.wiring n).memories s p.1 p.2.1 p.2.2)))
    (i : Lab.Letter) {b : StageIndex n → ℕ} (hb : MainReadVacant s b) :
    ∀ k j, ready ((StageLayout.wiring n).memories s k j) (pressed I i b) := by
  intro k j p
  have hOff : (StageLayout.wiring n).memories s k j p ∉ range (Function.uncurry I) :=
    fun h => disjoint_left.mp hI h ⟨(k,j,p), rfl⟩
  rw [QG.Scalar.Laboratory.labPressed_apply_off_rails I i b hOff]
  exact hb.2 k j p

theorem mainRead_entry_ready (s : Program) (i : Lab.Letter)
    {b : StageIndex n → ℕ} (hb : MainReadVacant s b) :
    ∀ k j, ready ((StageLayout.wiring n).memories s k j) (pressed (mainEntryInput s n) i b) := by
  apply mainRead_pressed_ready s _ _ i hb
  cases h : reached s
  · simpa only [mainEntryInput, h, Bool.false_eq_true, ite_false] using
      (held_writer_disjoint (s := s) (n := n) (n/4)).symm
  · simpa only [mainEntryInput, h, ite_true] using (StageLayout.joins (n := n) s).2.2.2.1 .entry

end QG.Scalar.Measurements.Laboratory
