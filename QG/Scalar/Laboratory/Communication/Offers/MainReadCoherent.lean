import QG.Scalar.Laboratory.Communication.Offers.MainReadGate

/-! Physical quantum read at the main entry and enabled coherent ports,
including the earlier letter held at station n/4. -/

noncomputable section

open Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing
open private held_port_disjoint from QG.Scalar.Laboratory.Communication.Offers.HeldRelay

variable {c : Constants} {x : Realized c} {w : Field x} {n : ℕ}
  {A : OscFrame w (StageIndex n)} {D : Ordinary A} {J : Unitary x.H x.H}
  {S ε : ℝ} {y : Means (StageIndex n)} {s : Program}
  {read : Channel x.H (Register Report)}

theorem mainRead_coherent
    (C : Canonical.Timing.Circle D S ε y (actions (StageLayout.wiring n) s n) (commands s S n))
    (hS : 0 < S) (hn : 4 ≤ n) (hDiv : 4 ∣ n)
    {t a : ℝ} (ht : |t - offer s S n| ≤ 0.01 * cell S n)
    {k : Use} (ha : |a - terminal s S n k| ≤ window S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (t/S) u = u)
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J) (hq : k = .entry ∨ s.coherent = true ∧ s.writer = true)
    (hQ : Terminal A ((StageLayout.wiring n).port s k) ((StageLayout.wiring n).memories s) true read)
    (i j : Lab.Letter) (b d : StageIndex n → ℕ) (hb : MainRailVacant b) (hd' : MainRailVacant d)
    (u v : D.rem.E) (B : Op (Register Report)) :
    let T := mainReadPressed D s G S a J
    ⟪T i (D.V b u), read.pull B (T j (D.V d v))⟫_ℂ =
      ⟪ket i, ideal {s with accept := true} k B (ket j)⟫_ℂ * ⟪D.V b u, D.V d v⟫_ℂ := by
  let M := (StageLayout.wiring n).port s
  let W := (StageLayout.wiring n).memories s
  let T := mainReadPressed D s G S a J
  have hLive : live (M k) := (StageLayout.joins s).2.1 k
  have hCol (l : Lab.Letter) (d : StageIndex n → ℕ) (hd : MainRailVacant d) (v : D.rem.E) :
      T l (D.V d v) = J (D.V (pressed (mainCoherentReadInput s n k) l d) v) := by
    rw [mainReadPressed_apply]
    rcases hq with rfl | ⟨hc, hw⟩
    · exact congrArg J (gatePart_pressed_entry C hS hn hDiv ht hG hInit ha hd v l).2
    · rw [(gatePart_pressed_reads_coherent C hw hc hS hn hDiv ht hG hInit hd v l ha).2]
  change ⟪T i (D.V b u), read.pull B (T j (D.V d v))⟫_ℂ = _
  by_cases hr : reached s = true
  · rw [hCol i b hb u, hCol j d hd' v, mainRead_ideal_of_reached s k hr,
      mainRead_idealWord_quantum s k hq]
    simp only [mainCoherentReadInput, hr, ite_true]
    exact trialRead_word_gauged hJ _ hLive W hQ (hb.port s k) (hd'.port s k) i j u v B
  have hHeld : reached s = false := Bool.eq_false_of_not_eq_true hr
  let H := StageLayout.station (n := n) (n/4)
  have hCol' (l : Lab.Letter) (d : StageIndex n → ℕ) (hd : MainRailVacant d) (v : D.rem.E) :
      T l (D.V d v) = J (D.V (pressed H l d) v) := by
    simpa only [mainCoherentReadInput, hHeld, Bool.false_eq_true, ite_false] using hCol l d hd v
  have hI (d : StageIndex n → ℕ) (hd : MainRailVacant d) (l : Lab.Letter) (r j : Bool) :
      pressed H l d (M k r j) = 0 := by
    have hOff : M k r j ∉ range (Function.uncurry H) :=
      fun h => disjoint_left.mp (held_port_disjoint (s := s) (n/4) k) ⟨(r,j),rfl⟩ h
    rw [QG.Scalar.Laboratory.labPressed_apply_off_rails H l d hOff]
    exact hd.port s k r j
  have hReport (d : StageIndex n → ℕ) (hd : MainRailVacant d) (l : Lab.Letter) :
      quantumRead (M k) (pressed H l d) = recorded .first (0,0) := by
    have h := QG.Scalar.Laboratory.labQuantumRead_pressed (M k) hLive (0,0) _ (hI d hd l)
    rwa [trialPressed_zero _ hLive _ (hI d hd l)] at h
  have hIdeal : ideal {s with accept := true} k B = blankWord B := by
    unfold blankWord
    apply mainRead_idealWord_scalar_held s k hHeld
    rw [mainRead_idealWord_quantum s k hq, trial_oneWord_entry]
    rfl
  rw [hIdeal, trial_blankWord_entry, mul_assoc,
    ← trialOrthogonalWriter_inner T (mainReadPressed_orthogonal D s G S a J),
    hCol' i b hb u, hCol' j d hd' v]
  exact trialRead_blank_gauged hJ _ W hQ (hI b hb i) (hI d hd' j)
    (hReport b hb i) (hReport d hd' j) u v B

end QG.Scalar.Measurements.Laboratory
