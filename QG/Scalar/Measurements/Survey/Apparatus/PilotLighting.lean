import QG.Scalar.Laboratory.Controls.MainPilotGrid
import QG.Scalar.Measurements.Survey.Apparatus.PilotSwitch
import QG.Scalar.Laboratory.Controls.PresetTags

/-! One bounded smooth pilot programme for every main grid. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab

private instance mainPilotSiteFintype (n : ℕ) : Fintype (MainPilotSite n) :=
  Fintype.ofEquiv (Bool ⊕ Fin (n + 1))
    { toFun := fun i => match i with
        | .inl false => .source
        | .inl true => .terminal
        | .inr j => .relay j
      invFun := fun v => match v with
        | .source => .inl false
        | .terminal => .inl true
        | .relay j => .inr j
      left_inv := by
        rintro (b | i)
        · cases b <;> rfl
        · rfl
      right_inv := by intro v; cases v <;> rfl }

variable {ι : Type} [Fintype ι] {c : Constants} {x : Realized c} {w : Field x}
  {T : Installation w ι} {s : Program} {n : ℕ}

def mainSourceSwitch (s : Program) (S : ℝ) (n : ℕ) :=
  pilotSwitch s.accept (offer s S n) (cell S n)

private def terminalPilotSwitch (s : Program) (S : ℝ) (n : ℕ) :=
  pilotSwitch true (terminal s S n .second) (cell S n)

private def siteRow (s : Program) (S : ℝ) (n : ℕ) (v : MainPilotSite n) : ℝ → Values :=
  match v with
  | .source => targetRow S (mainTag s) (mainSourceSwitch s S n)
  | .terminal => targetRow S (mainTag s + 1) (terminalPilotSwitch s S n)
  | .relay _ => targetRow S (mainTag s + 2) (fun _ => 0)

private def pilotMeans (L : MainPilotLayout T s n) (S : ℝ) : Means ι :=
  fun i t => ∑ a : MainPilotSite n × Fin 10,
    if L.address a = i then gain n * siteRow s S n a.1 (S*t) a.2 else 0

private theorem pilotMeans_address (L : MainPilotLayout T s n) (S : ℝ)
    (v : MainPilotSite n) (j : Fin 10) (t : ℝ) :
    pilotMeans L S (L.address (v,j)) t = gain n * siteRow s S n v (S*t) j := by
  simp [pilotMeans, L.address.injective.eq_iff]

private theorem row_smooth (S : ℝ) (tag : ℤ) {u : ℝ → ℝ} {k : ℕ}
    (hu : ContDiff ℝ k u) (j : Fin 10) :
    ContDiff ℝ k (fun t => targetRow S tag u (S*t) j) := by
  fin_cases j <;> simp [targetRow] <;> fun_prop

private theorem pilotMeans_smooth (L : MainPilotLayout T s n) {S : ℝ}
    (hd : 0 < cell S n) (i : ι) (k : ℕ) : ContDiff ℝ k (pilotMeans L S i) := by
  apply ContDiff.sum
  rintro ⟨v,j⟩ _
  split_ifs
  · apply contDiff_const.mul
    cases v with
    | source => exact row_smooth S _ ((pilotSwitch_valid s.accept _ hd).1 k) j
    | terminal => exact row_smooth S _ ((pilotSwitch_valid true _ hd).1 k) j
    | relay l => exact row_smooth S _ contDiff_const j
  · exact contDiff_const

/-- Keep the physical addresses and measured dials, and select the exact
bounded smooth means and terminal switch required by the main controller. -/
def MainPilotLayout.withLighting (L : MainPilotLayout T s n) (S : ℝ) : MainPilotLayout T s n :=
  { L with endSwitch := terminalPilotSwitch s S n, y := pilotMeans L S }

/-- The common constant is independent of cell count, scale and programme.
Both switches and every clock row are selected before any read date. -/
theorem mainLighting :
    ∃ C > (0 : ℝ), ∀ {ι : Type} [Fintype ι] {c : Constants} {x : Realized c}
      {w : Field x} {T : Installation w ι} {s : Program} {n : ℕ}
      (L : MainPilotLayout T s n) {S : ℝ}, 0 < S → 0 < n →
      lighting (L.withLighting S).grid s S C (mainTag s) (mainSourceSwitch s S n) := by
  obtain ⟨B, hB, hBound⟩ := pilotSwitch_scaled_slew
  obtain ⟨K, hK, hTag, _⟩ := tags_bounded
  refine ⟨max (K + 2) (2*B), (by positivity), ?_⟩
  intro ι _ c x w T s n L S hS hn
  have hd : 0 < cell S n := by unfold cell link; positivity
  refine ⟨mainTag_mod s, (add_le_add (hTag s) le_rfl).trans (le_max_left _ _),
    pilotSwitch_valid s.accept _ hd, pilotSwitch_valid true _ hd, pilotMeans_smooth L hd, ?_⟩
  intro t _
  have hSource : T.pilot s = L.pilot .source := L.source_eq
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    change pilotMeans L S i t = 0
    have hn (a : MainPilotSite n × Fin 10) : L.address a ≠ i := by
      intro he
      apply hi
      rw [← he]
      rcases a with ⟨v,j⟩
      cases v with
      | source => exact Or.inl (Or.inl ⟨j, congrFun hSource j⟩)
      | terminal => exact Or.inl (Or.inr ⟨j, rfl⟩)
      | relay r => exact Or.inr (Set.mem_iUnion.mpr ⟨r, j, rfl⟩)
    simp [pilotMeans, hn]
  · change |S * deriv (mainSourceSwitch s S n) (S*t)| + |S * deriv (terminalPilotSwitch s S n) (S*t)| ≤
      max (K+2) (2*B) * (n : ℝ)
    have h1 := hBound s.accept (offer s S n) (S*t) S n hS hn
    have h2 := hBound true (terminal s S n .second) (S*t) S n hS hn
    exact (add_le_add h1 h2).trans (by
      rw [← add_mul, ← two_mul]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
  · intro j
    refine ⟨?_, pilotMeans_address L S .terminal j t, fun i => pilotMeans_address L S (.relay i) j t⟩
    change pilotMeans L S (T.pilot s j) t = _
    rw [congrFun hSource j]
    exact pilotMeans_address L S .source j t

end QG.Scalar.Laboratory
