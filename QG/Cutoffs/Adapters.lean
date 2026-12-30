import QG.Cutoffs.Construction

/-! Read the finite estimates with the block indices and the last eligible count stage of
`sp:I:ct:action`. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Oscillator

variable {H : Hilbert} {hbar : ℝ} {n : ℕ} {hh : 0 < hbar}
    {U : H.E ≃ₗᵢ[ℂ] Osc n} {P : Expansion n}

/-- The two successive layers in a radial increment belong to the same
arity block, including at the upper endpoint. -/
theorem pairedOwner (q : Approximation.Degrees) {m j : ℕ} (hj : q.J m < 2*j+2) :
    ∃ i ≥ m, 2*j+1 ∈ q.block i ∧ 2*j+2 ∈ q.block i ∧
      q.owner (2*j+1) = i+1 ∧ q.owner (2*j+2) = i+1 := by
  let k := q.owner (2*j+2)
  have hk : m < k := lt_of_not_ge fun h => hj.not_ge ((q.owner_le _ _).mp h)
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne_zero
  have hlo : q.J i < 2*j+2 := lt_of_not_ge fun h =>
    (show i < k by omega).not_ge ((q.owner_le _ _).mpr h)
  have hhi : 2*j+2 ≤ q.J (i+1) := (q.owner_le _ _).mp hi.le
  have ht := Nat.two_mul_div_two_of_even (q.even i)
  have hodd : q.J i < 2*j+1 := by omega
  exact ⟨i,by omega,q.mem_block.mpr ⟨hodd,by omega⟩,q.mem_block.mpr ⟨hlo,hhi⟩,
    q.owner_succ hodd (by omega),hi⟩

theorem Expansion.pair (P : Expansion n) (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)
    (j : ℕ) (p : CorePoly n) :
    P.evenSum hh U (j+1) p - P.evenSum hh U j p =
      core hh U (polyQuant hbar (P.layer (2*j+1)) p) +
      core hh U (polyQuant hbar (P.layer (2*j+2)) p) := by
  simp only [evenSum, jet, P.termsAction hh U]
  rw [show 2*(j+1)+1 = 2*j+1+1+1 by omega,
    Finset.sum_range_succ, Finset.sum_range_succ, add_assoc, add_sub_cancel_left]

/-- μ is indexed by the positive visit number. The input error at each
visit is on the sum of the odd and even new layers. -/
structure PairBounds (q : Approximation.Degrees) (m : ℕ) (μ : ℕ → ℝ)
    (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (P : Expansion n) : Prop where
  positive : ∀ i ≥ m, 0 < μ (i+1)
  error : ∀ i ≥ m, ∀ j, 2*j+2 ∈ q.block i → ∀ p,
    let y := core hh U (weight hh U (radialPart hbar (j+1) (μ (i+1))) p)
    ‖core hh U (polyQuant hbar (P.layer (2*j+1)) p) +
       core hh U (polyQuant hbar (P.layer (2*j+2)) p) - y‖ ≤ dyadic (j+1+4) * ‖y‖

def RadialTests.ofBlocks {q : Approximation.Degrees} {m : ℕ} {μ : ℕ → ℝ}
    (h : PairBounds q m μ hh U P) : RadialTests hh U P where
  K := q.J m / 2
  μ i := μ (q.owner (2*(q.J m/2+i)+2))
  positive i := by
    have ht := Nat.two_mul_div_two_of_even (q.even m)
    obtain ⟨k,hk,_,_,_,he⟩ := pairedOwner q (m := m) (j := q.J m/2+i) (by omega)
    rw [he]
    exact h.positive k hk
  error i p := by
    have ht := Nat.two_mul_div_two_of_even (q.even m)
    obtain ⟨k,hk,_,hd,_,he⟩ := pairedOwner q (m := m) (j := q.J m/2+i) (by omega)
    dsimp only
    rw [P.pair,he]
    exact h.error k hk _ hd p

/-- Last eligible stage through the visit of (g,s), using zero as the
early fallback. The thresholds need only be finite. -/
def eligible (m : ℕ → ℕ) (g s : ℕ) :=
  Nat.findGreatest (fun j => m j ≤ min g s) (Approximation.countIndex g s)

theorem eligible_le (m : ℕ → ℕ) (g s : ℕ) :
    eligible m g s ≤ Approximation.countIndex g s := Nat.findGreatest_le _

theorem eligible_spec {m : ℕ → ℕ} {g s : ℕ} (h : 0 < eligible m g s) :
    m (eligible m g s) ≤ min g s :=
  Nat.findGreatest_of_ne_zero (P := fun j => m j ≤ min g s) rfl h.ne'

theorem eligible_cofinal (m : ℕ → ℕ) (j : ℕ) :
    ∃ N, ∀ g s, N ≤ g → N ≤ s → j ≤ eligible m g s := by
  refine ⟨max 1 (max j (m j)), fun g s hg hs => ?_⟩
  have hi := (Approximation.le_countIndex g s (by omega)).1
  exact Nat.le_findGreatest (P := fun k => m k ≤ min g s) (by omega) (by omega)

variable {c : Constants} {r : Regulator c} {C : Continuum c.hbar} {V : Placement r C}
    {X : FiniteValues r} {Z : Values C.H}

/-- The finite comparison may be supplied on nested lists of test
sets whose interiors cover each sample. -/
def StageTests.ofLists (m : ℕ → ℕ) (L : ∀ n, Mixed n → ℕ → Set (Sample n))
    (nested : ∀ n w, Monotone (L n w))
    (cover : ∀ n w z, ∃ k, L n w k ∈ 𝓝 z)
    (fit : ∀ n w (a : Site), let j := eligible m a.g a.s
      0 < j → m j ≤ min a.g a.s → InBox a j → ∀ z ∈ L n w j,
      ∀ d, Even d → r.series.threshold a.g a.s ≤ d → ∀ s,
        dist (V a (X a (d,s) n w z)) (Z n w z) ≤ (j : ℝ)⁻¹) :
    StageTests r C V X Z where
  stage := eligible m
  cofinal := eligible_cofinal m
  test n w z := by
    obtain ⟨k,hk⟩ := cover n w z
    refine ⟨max 1 k,?_⟩
    filter_upwards [hk] with y hy a ha hb
    obtain ⟨hp,hl⟩ := max_le_iff.mp ha
    exact fit n w a hp (eligible_spec hp) hb y (nested n w hl hy)

end QG.Cutoffs
