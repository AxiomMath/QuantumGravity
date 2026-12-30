import QG.Scalar.Laboratory.Communication.Offers.MainReadFlags
import QG.Scalar.Laboratory.Controls.LabHoldingCut

/-! Ordinary holding columns and their physical vacancy under the working
gauge. The detector and copy leave the holding station untouched. -/

noncomputable section

open Set ContinuousLinearMap
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing Recognition
open private held_write_disjoint from QG.Scalar.Laboratory.Communication.Offers.HeldRelay
open private holding_vacancy_projection from QG.Scalar.Laboratory.Controls.LabHoldingCut

variable {c : Constants} {x : Realized c} {w : Field x} {n : ℕ}
  {A : OscFrame w (StageIndex n)} {D : Ordinary A} {J : Unitary x.H x.H}
  {S ε : ℝ} {y : Means (StageIndex n)} {s : Program}

/-- At the unreached main terminal the origin press becomes the holding
press on the evolved blank. Each holding occupation of that blank stays zero. -/
theorem mainRead_held_columns
    (C : Canonical.Timing.Circle D S ε y (actions (StageLayout.wiring n) s n) (commands s S n))
    (hS : 0 < S) (hn : 4 ≤ n) (hDiv : 4 ∣ n)
    {t a : ℝ} (ht : |t - offer s S n| ≤ 0.01 * cell S n)
    {k : Use} (ha : |a - terminal s S n k| ≤ window S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (t/S) u = u)
    (hw : s.writer = true) (hr : reached s = false)
    (b : StageIndex n → ℕ) (hb : MainRailVacant b) (v : D.rem.E) (l : Lab.Letter) :
    let H := StageLayout.station (n := n) (n/4)
    (∀ r ∈ range (Function.uncurry H), G (a/S) (D.V b v) ∈ zeroOccupation D.toColumns r) ∧
    G (a/S) (D.V (pressed ((StageLayout.wiring n).origin s) l b) v) =
      QG.Scalar.Laboratory.labPressedWriter D.toColumns H (StageLayout.station_live _) l (G (a/S) (D.V b v)) := by
  let H := StageLayout.station (n := n) (n/4)
  let W := QG.Scalar.Laboratory.labPressedWriter D.toColumns H (StageLayout.station_live _) l
  change (∀ r ∈ range (Function.uncurry H), G (a/S) (D.V b v) ∈ zeroOccupation D.toColumns r) ∧
    G (a/S) (D.V (pressed ((StageLayout.wiring n).origin s) l b) v) = W (G (a/S) (D.V b v))
  have hBase (r : StageIndex n) (h : r ∈ range (Function.uncurry H)) :
      D.V b v ∈ zeroOccupation D.toColumns r := by
    obtain ⟨⟨j,p⟩, rfl⟩ := h
    exact column_mem_zeroOccupation D.toColumns (hb.station _ j p) v
  have hPress : W (D.V b v) = D.V (pressed H l b) v :=
    QG.Scalar.Laboratory.labPressedWriter_apply D.toColumns H (StageLayout.station_live _) l b v
  have hFix (h : G (a/S) (D.V b v) = D.V b v ∧
      G (a/S) (D.V (pressed ((StageLayout.wiring n).origin s) l b) v) =
        D.V (pressed H l b) v) :
      (∀ r ∈ range (Function.uncurry H), G (a/S) (D.V b v) ∈ zeroOccupation D.toColumns r) ∧
      G (a/S) (D.V (pressed ((StageLayout.wiring n).origin s) l b) v) = W (G (a/S) (D.V b v)) := by
    rw [h.1, h.2, hPress]
    exact ⟨hBase, rfl⟩
  by_cases hk : k = .entry
  · subst k
    apply hFix
    simpa only [mainEntryInput, hr, Bool.false_eq_true, ite_false] using
      gatePart_pressed_entry C hS hn hDiv ht hG hInit ha hb v l
  by_cases hc : s.coherent = true
  · apply hFix
    simpa only [mainCoherentReadInput, hr, Bool.false_eq_true, ite_false] using
      gatePart_pressed_reads_coherent C hw hc hS hn hDiv ht hG hInit hb v l ha
  have hc' : s.coherent = false := Bool.eq_false_of_not_eq_true hc
  let second := k == .second
  have hK : k = (if second then .second else .first) := by cases k <;> simp_all [second]
  have hDate : |a - terminal s S n (if second then .second else .first)| ≤ window S n := by rwa [← hK]
  obtain ⟨V₁, V₂, hDet, hCopy, hDates⟩ :=
    gatePart_pressed_reads_classical C hw hc' hS hn hDiv ht hG hInit
  obtain ⟨hBlank, hLetter⟩ := hDates second a hDate b hb v l
  have hFirst := held_write_disjoint (s := s) (n := n) (n/4) false
  have hSecond := held_write_disjoint (s := s) (n := n) (n/4) true
  simp only [mainWriteStep, hc', Bool.false_eq_true, ite_false, ite_true] at hFirst hSecond
  refine ⟨fun r h => ?_, ?_⟩
  · rw [hBlank]
    have h₁ := zeroOccupation_does D (fun hi => disjoint_left.mp hFirst hi h) hDet (hBase r h)
    have h₂ := zeroOccupation_does D (fun hi => disjoint_left.mp hSecond hi h) hCopy h₁
    cases second
    · exact h₁
    · exact h₂
  · have h₁ := DFunLike.congr_fun
      (pressedWriter_does_commute D H (StageLayout.station_live _) l hDet hFirst).eq
    have h₂ := DFunLike.congr_fun
      (pressedWriter_does_commute D H (StageLayout.station_live _) l hCopy hSecond).eq
    have hMove₁ (u : x.H.E) : V₁ (W u) = W (V₁ u) := h₁ u
    have hMove₂ (u : x.H.E) : V₂ (W u) = W (V₂ u) := h₂ u
    rw [hBlank, hLetter, mainEntryInput, ite_eq_right (by rw [hr]; decide), ← hPress]
    cases second
    · exact hMove₁ _
    · change V₂ (V₁ (W (D.V b v))) = W (V₂ (V₁ (D.V b v)))
      rw [hMove₁, hMove₂]

/-- Ordinary vectors with zero occupation on every holding rail are fixed
by the corresponding physical check after the common working gauge. -/
theorem mainRead_gauged_vacancy (D : Ordinary A) (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J)
    (R : Rails (StageIndex n)) {Q : Op x.H} (hQ : A.check {b | ∀ t j, b (R t j) = 0} Q)
    (u : x.H.E) (hZero : ∀ r ∈ range (Function.uncurry R), u ∈ zeroOccupation D.toColumns r) :
    Q (J u) = J u := by
  obtain ⟨L, hL⟩ := QG.Scalar.Laboratory.labWorkingGauge_columns (D := D) hJ
  apply eqByTotal (QG.Scalar.Laboratory.labColumnTotal A.toColumns)
  rintro ⟨b,v⟩
  obtain ⟨z, rfl⟩ := L.surjective v
  change ⟪A.V b (L z), Q (J u)⟫_ℂ = ⟪A.V b (L z), J u⟫_ℂ
  by_cases hb : ∀ t j, b (R t j) = 0
  · have hSelf := (holding_vacancy_projection A R hQ).isSelfAdjoint.adjoint_eq
    rw [← adjoint_inner_left, hSelf, hQ]
    simp only [Set.mem_ofPred_eq, ite_eq_left hb]
  · push Not at hb
    obtain ⟨t,j,hbj⟩ := hb
    have he := hZero (R t j) ⟨(t,j),rfl⟩
    obtain ⟨u', hu'⟩ := (mem_zeroOccupation_iff D.toColumns (R t j) u).mp he
    have hOrth : ⟪A.V b (L z), J u⟫_ℂ = 0 := by
      have hSum := ((innerSL ℂ (D.V b z)).hasSum hu').tsum_eq
      have hTerms (p : {p : StageIndex n → ℕ // p (R t j) = 0}) :
          ⟪D.V b z, D.V p.val (u' p)⟫_ℂ = 0 :=
        D.orthogonal _ _ (fun h => hbj (by rw [h]; exact p.property)) z (u' p)
      rw [← hL, J.inner_map_map]
      simp only [innerSL_apply_apply, hTerms, tsum_zero] at hSum
      exact hSum.symm
    have hSelf := (holding_vacancy_projection A R hQ).isSelfAdjoint.adjoint_eq
    rw [← adjoint_inner_left, hSelf, hQ, hOrth]
    have hNeg : ¬∀ s j', b (R s j') = 0 := fun h => hbj (h t j)
    simp only [Set.mem_ofPred_eq, ite_eq_right hNeg, inner_zero_left]

end QG.Scalar.Measurements.Laboratory
