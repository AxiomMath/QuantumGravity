import QG.Scalar.Fields.Probes.Moments.ResponseWordSlope
import QG.Scalar.Fields.Returns.Closing.RareReturnStoneTaylor

/-! Signed word Taylor bounds from the second and mixed Stone columns. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private responseWordUnitary_append from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope
open private fieldLine_zero from QG.Scalar.Fields.Returns.Closing.RareReturnWord

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c}

/-- Each kick has a second generator column on its zero-strength suffix,
and its first column has bounded single insertions in the preceding word. -/
def ResponsePairPrice (w : Field x) (v : x.H.E) (P : ℝ)
    (letters : List (ResponseLetter x)) : Prop :=
  ∀ (front rear : List (ResponseLetter x)) (f : Amp),
    letters = front ++ Sum.inr f :: rear →
      ∃ z z', Graph (w.Φ f).operator (responseWordUnitary w 0 rear v) z ∧
        Graph (w.Φ f).operator z z' ∧ ‖z'‖ ≤ P ∧ ResponseWordInsertionBound w z P front

private theorem response_word_increment (w : Field x) (v : x.H.E)
    (letters : List (ResponseLetter x)) {P : ℝ} (hP : 0 ≤ P)
    (hvalid : ∀ a ∈ letters, responseLetterValid a)
    (hbound : ResponseWordInsertionBound w v P letters) (r : ℝ) :
    ‖responseWordUnitary w r letters v - responseWordUnitary w 0 letters v‖ ≤
      (letters.length : ℝ) * |r| * P := by
  induction letters with
  | nil => simp [responseWordUnitary]
  | cons a rear ih =>
    let V (b : ℝ) := responseLetterUnitary w b a
    let y := responseWordUnitary w 0 rear v
    let yr := responseWordUnitary w r rear v
    have hSuffix : ‖yr - y‖ ≤ (rear.length : ℝ) * |r| * P :=
      ih (fun i hi => hvalid i (List.mem_cons_of_mem _ hi)) hbound.2
    have hLetter : ‖V r y - V 0 y‖ ≤ |r| * P := by
      cases a with
      | inl U =>
        change ‖U y - U y‖ ≤ _
        simpa only [sub_self, norm_zero] using mul_nonneg (abs_nonneg r) hP
      | inr f =>
        have hf : Amplitude f := hvalid (.inr f) List.mem_cons_self
        obtain ⟨z, hz, hzN⟩ := hbound.1
        have hMove := rareReturn_stone_move (w.physical f hf) hz 0 r
        change ‖w.W (r • f) y - w.W ((0 : ℝ) • f) y‖ ≤ _
        rw [sub_zero] at hMove
        exact hMove.trans (mul_le_mul_of_nonneg_left hzN (abs_nonneg r))
    change ‖V r yr - V 0 y‖ ≤ _
    calc
      _ ≤ ‖V r yr - V r y‖ + ‖V r y - V 0 y‖ := by
        simpa only [dist_eq_norm] using dist_triangle (V r yr) (V r y) (V 0 y)
      _ ≤ (rear.length : ℝ) * |r| * P + |r| * P := by
        rw [← map_sub, (V r).norm_map]
        exact add_le_add hSuffix hLetter
      _ = _ := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        ring

/-- The zero-strength second and mixed columns control a quadratic
remainder for the entire literal word at every signed strength. -/
theorem response_pair_taylor (w : Field x) (v : x.H.E) (letters : List (ResponseLetter x))
    {P : ℝ} (hP : 0 ≤ P) (hvalid : ∀ a ∈ letters, responseLetterValid a)
    (hpair : ResponsePairPrice w v P letters) :
    ∃ d : x.H.E, ∀ r : ℝ,
      ‖responseWordUnitary w r letters v - responseWordUnitary w 0 letters v - r • d‖ ≤
        (letters.length : ℝ)^2 * r^2 * P := by
  induction letters using List.reverseRecOn generalizing v with
  | nil => exact ⟨0, fun r => by simp [responseWordUnitary]⟩
  | append_singleton front a ih =>
    let u := responseLetterUnitary w 0 a v
    let V (r : ℝ) := responseWordUnitary w r front
    let n : ℝ := front.length
    have hn : 0 ≤ n := Nat.cast_nonneg _
    have hFrontValid (i : ResponseLetter x) (hi : i ∈ front) : responseLetterValid i :=
      hvalid i (List.mem_append_left [a] hi)
    have hFront : ResponsePairPrice w u P front := by
      intro left rear f hSplit
      have hFull : front ++ [a] = left ++ Sum.inr f :: (rear ++ [a]) := by
        simpa only [List.append_assoc, List.cons_append] using
          congrArg (fun ls => ls ++ [a]) hSplit
      obtain ⟨z, z', hz, hz', hzN, hMixed⟩ := hpair left (rear ++ [a]) f hFull
      rw [responseWordUnitary_append] at hz
      exact ⟨z, z', hz, hz', hzN, hMixed⟩
    obtain ⟨d, hd⟩ := ih u hFrontValid hFront
    have hWord (r : ℝ) : responseWordUnitary w r (front ++ [a]) v =
        V r (responseLetterUnitary w r a v) :=
      responseWordUnitary_append w r front [a] v
    have hLength : ((front ++ [a]).length : ℝ) = n + 1 := by
      simp only [n, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    cases a with
    | inl U =>
      refine ⟨d, fun r => ?_⟩
      rw [hWord, hWord, hLength]
      change ‖V r u - V 0 u - r • d‖ ≤ _
      exact (hd r).trans (by gcongr; exact le_add_of_nonneg_right zero_le_one)
    | inr f =>
      have hf : Amplitude f := hvalid (.inr f) (List.mem_append_right front (by simp))
      obtain ⟨z, z', hz, hz', hzN, hMixed⟩ := hpair front [] f rfl
      have hu : u = v := fieldLine_zero w hf v
      have hPrev (r : ℝ) : ‖V r v - V 0 v - r • d‖ ≤ n^2 * r^2 * P := by
        simpa only [hu] using hd r
      refine ⟨d + Complex.I • V 0 z, fun r => ?_⟩
      rw [hWord, hWord, hLength]
      change ‖V r (w.W (r • f) v) - V 0 u - r • (d + Complex.I • V 0 z)‖ ≤ _
      rw [hu]
      let q := (r : ℂ) * Complex.I
      let e := w.W (r • f) v - v - q • z
      let p := V r v - V 0 v - r • d
      have hSmul (y : x.H.E) : r • (Complex.I • y) = q • y := by
        rw [← Complex.coe_smul, smul_smul]
      have hExpand : V r (w.W (r • f) v) - V 0 v - r • (d + Complex.I • V 0 z) =
          V r e + p + q • (V r z - V 0 z) := by
        dsimp only [e, p]
        rw [map_sub, map_sub, map_smul, smul_add, hSmul, smul_sub]
        abel
      have hq : ‖q‖ = |r| := by
        simp only [q, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
      have hSingle : ‖e‖ ≤ r^2 / 2 * P :=
        (rareReturn_stone_taylor (w.physical f hf) hz hz' r).trans
          (mul_le_mul_of_nonneg_left hzN (by positivity))
      have hCross : ‖V r z - V 0 z‖ ≤ n * |r| * P :=
        response_word_increment w z front hP hFrontValid hMixed r
      rw [hExpand]
      calc
        _ ≤ ‖e‖ + ‖p‖ + |r| * ‖V r z - V 0 z‖ := by
          simpa only [LinearIsometryEquiv.norm_map, norm_smul, hq] using
            (norm_add_le (V r e + p) (q • (V r z - V 0 z))).trans
              (add_le_add (norm_add_le (V r e) p) le_rfl)
        _ ≤ r^2 / 2 * P + n^2 * r^2 * P + |r| * (n * |r| * P) :=
          add_le_add (add_le_add hSingle (hPrev r))
            (mul_le_mul_of_nonneg_left hCross (abs_nonneg r))
        _ = (1/2 + n^2 + n) * (r^2 * P) := by rw [← sq_abs r]; ring
        _ ≤ (n + 1)^2 * (r^2 * P) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = _ := by ring

end QG.Scalar.Fields
