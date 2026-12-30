import QG.Scalar.Laboratory.Communication.Offers.MainReadCoherent
import QG.Scalar.Laboratory.Communication.Offers.MainReadClassical

/-! The physical main read and the dated bound in the original
Opening.flags contract. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Witness Canonical.Timing
open private trialFlag_sub_normSq from QG.Scalar.Laboratory.Communication.Offers.TrialChecked

variable {c : Constants} {x : Realized c} {w : Field x} {n : ℕ}
  {A : OscFrame w (StageIndex n)} {D : Ordinary A} {J : Unitary x.H x.H}
  {S ε : ℝ} {y : Means (StageIndex n)} {s : Program}
  {read : Channel x.H (Register Report)}

/-- The actual installed terminal has the exact main matrix entries
through all three allowed windows. The main ideal includes the held case. -/
theorem mainRead_terminal
    (C : Canonical.Timing.Circle D S ε y (actions (StageLayout.wiring n) s n) (commands s S n))
    (hS : 0 < S) (hn : 4 ≤ n) (hDiv : 4 ∣ n)
    {t a : ℝ} (ht : |t - offer s S n| ≤ 0.01 * cell S n)
    {k : Use} (ha : |a - terminal s S n k| ≤ window S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (t/S) u = u)
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J)
    (hQ : Terminal A ((StageLayout.wiring n).port s k) ((StageLayout.wiring n).memories s)
      ((s.coherent && s.writer) || k == .entry) read)
    (i j : Lab.Letter) (b d : StageIndex n → ℕ) (hb : MainReadVacant s b) (hd : MainReadVacant s d)
    (u v : D.rem.E) (B : Op (Register Report)) :
    let T := mainReadPressed D s G S a J
    ⟪T i (D.V b u), read.pull B (T j (D.V d v))⟫_ℂ =
      ⟪ket i, ideal {s with accept := true} k B (ket j)⟫_ℂ * ⟪D.V b u, D.V d v⟫_ℂ := by
  have hMode : ((s.coherent && s.writer) || k == .entry) = true ↔
      k = .entry ∨ (s.coherent = true ∧ s.writer = true) := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_comm]
  by_cases hq : k = .entry ∨ s.coherent = true ∧ s.writer = true
  · have hRead := hQ
    rw [hMode.mpr hq] at hRead
    exact mainRead_coherent C hS hn hDiv ht ha hG hInit hJ hq hRead i j b d hb.1 hd.1 u v B
  have hk : k ≠ .entry := fun h => hq (Or.inl h)
  have hRead := hQ
  rw [Bool.eq_false_of_not_eq_true (fun h => hq (hMode.mp h))] at hRead
  by_cases hw : s.writer = true
  · have hc : s.coherent = false := Bool.eq_false_of_not_eq_true (fun h => hq (Or.inr ⟨h,hw⟩))
    exact mainRead_classical C hS hn hDiv ht hk ha hG hInit hJ hw hc hRead i j b d hd u v B
  · exact mainRead_disabled C hS hn hDiv ht hk ha hG hInit hJ
      (Bool.eq_false_of_not_eq_true hw) hRead i j b d hd u v B

section Flags

variable {ι : Type} {F : OscFrame w ι}

/-- The main dated discrepancy has one squared norm for the ready flag
and one for the matched input flag, using the original signed wait. -/
def mainDatedResidual (o : Opening F) (s : Program) (T : Lab.Letter → Iso x.H x.H)
    (σ : State x.H) (dt : ℝ) : ℝ :=
  ∑ i : Lab.Letter, ∑' m : ℕ,
    (‖x.wait (dt * c.length) (o.write i (o.accept (o.supply.stock.vec m))) -
      (if s.accept then T i (σ.vec m) else 0)‖ ^ 2 +
    ‖x.wait (dt * c.length) (o.reject (o.supply.stock.vec m)) -
      (if s.accept then 0 else T (0,0) (σ.vec m))‖ ^ 2)

/-- A stock read with the accepted ideal and a dated residual bound imply
the original retained flag test for either acceptance value. -/
theorem mainOpening_flags_of_read (o : Opening F) (s : Program) (k : Use)
    (T : Lab.Letter → Iso x.H x.H) (hT : OrthogonalFamily ℂ (fun _ : Lab.Letter => x.H.E) T)
    (σ : State x.H) (read : Channel x.H (Register Report)) (dt δ : ℝ)
    (hRead : ∀ i j m B, ⟪T i (σ.vec m), read.pull B (T j (σ.vec m))⟫_ℂ =
      ⟪ket i, ideal {s with accept := true} k B (ket j)⟫_ℂ * ⟪σ.vec m, σ.vec m⟫_ℂ)
    (hδ : 2 * Real.sqrt (mainDatedResidual o s T σ dt) ≤ δ) :
    o.flags s k read dt δ := by
  let U := trialIdealSupply o.split T (fun i j hij u v => hT hij u v) s.accept (0,0) σ
  have hU (B F) :
      U.output.pull (o.split.left.pull (read.pull B) * o.split.right.pull F) =
        if s.accept then ev (ket none) F • ideal s k B
        else ev (ket (0,0)) (idealWord s k B) •
          ∑ i, ∑ j, ⟪ket (some i), F (ket (some j))⟫_ℂ • mu i j := by
    change (trialIdealSupply o.split T _ s.accept (0,0) σ).output.pull _ = _
    rw [trialIdealSupply_read o.split T _ s.accept (0,0) σ read (ideal {s with accept := true} k) hRead]
    split_ifs with hs
    · have hs' : {s with accept := true} = s := by cases s; simp_all
      rw [hs']
    · rw [mainRead_ideal_zero s k B]
  obtain ⟨V, hV⟩ := QG.Scalar.Laboratory.labFlagWait_exists o.split (x.wait (dt * c.length))
  refine QG.Scalar.Laboratory.labOpening_flags_of_dated_columns o s k read dt δ U hU V hV ?_
  convert hδ using 3
  unfold mainDatedResidual
  refine Finset.sum_congr rfl fun i _ => tsum_congr fun m => ?_
  have hIdeal : U.enter i (σ.vec m) =
      o.split.pair (if s.accept then T i (σ.vec m) else 0) (ket none) +
      o.split.pair (if s.accept then 0 else T (0,0) (σ.vec m)) (ket (some i)) := by
    change (trialIdealSupply o.split T _ s.accept (0,0) σ).enter i (σ.vec m) = _
    rw [trialIdealSupply_enter]
    by_cases hs : s.accept = true
    · simp only [hs, ite_true]
      change _ = _ + pairWith o.split (ket (some i)) 0
      rw [map_zero, add_zero]
    · simp only [ite_eq_right hs]
      change _ = pairWith o.split (ket none) 0 + _
      rw [map_zero, zero_add]
  change ‖V (o.supply.enter i (o.supply.stock.vec m)) - U.enter i (σ.vec m)‖ ^ 2 = _
  rw [o.branches, map_add, hV, hV, hIdeal]
  exact trialFlag_sub_normSq o.split i _ _ _ _

end Flags

/-- Apply the exact main matrix read on the original vacant occupations to
the comparison stock and keep the entire flag of the installed opening. -/
theorem mainOpening_flags
    (C : Canonical.Timing.Circle D S ε y (actions (StageLayout.wiring n) s n) (commands s S n))
    (hS : 0 < S) (hn : 4 ≤ n) (hDiv : 4 ∣ n)
    {t a : ℝ} (ht : |t - offer s S n| ≤ 0.01 * cell S n)
    {k : Use} (ha : |a - terminal s S n k| ≤ window S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (t/S) u = u)
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J)
    (hQ : Terminal A ((StageLayout.wiring n).port s k) ((StageLayout.wiring n).memories s)
      ((s.coherent && s.writer) || k == .entry) read)
    (o : Opening A) (σ : State x.H) (P : Op x.H)
    (hP : ∀ b u, P (D.V b u) = if MainReadVacant s b then D.V b u else 0)
    (hStock : ∀ m, P (σ.vec m) = σ.vec m) (δ : ℝ)
    (hδ : 2 * Real.sqrt (mainDatedResidual o s (mainReadPressed D s G S a J) σ (a-t)) ≤ δ) :
    o.flags s k read (a-t) δ := by
  let T := mainReadPressed D s G S a J
  refine mainOpening_flags_of_read o s k T (mainReadPressed_orthogonal D s G S a J)
    σ read (a-t) δ ?_ hδ
  intro i j m B
  exact trialVacant_read D.toColumns {b | MainReadVacant s b} P hP T read
    (ideal {s with accept := true} k)
    (mainRead_terminal C hS hn hDiv ht ha hG hInit hJ hQ) i j _ _ (hStock m) (hStock m) B

end QG.Scalar.Measurements.Laboratory
