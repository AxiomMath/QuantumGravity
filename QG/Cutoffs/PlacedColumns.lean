import QG.Cutoffs.PlacedPairs

/-! Quantitative simultaneous count rectangles for mixed derivatives and both polarized
forms at the chosen placement. -/

noncomputable section
open Filter
open scoped InnerProductSpace
namespace QG.Cutoffs
open ScalarModel
open QG.Approximation hiding Pattern

private theorem belowRate {E : Type} [NormedAddCommGroup E] {x y : E}
    {j : ℕ} {B D : ℝ} (hj : 0 < j) (h : Coupled (j:ℝ)⁻¹ B x y) (hB : B ≤ D) :
    ‖x-y‖ < (D+1) / j := by
  rw [div_eq_mul_inv,mul_comm]
  exact h.error.trans_lt (mul_lt_mul_of_pos_left (by linarith) (by positivity))

variable {c : Constants} {P : WeightedAxes} {C : Continuum c.hbar} {Z : Values C.H}
    {F : TestLists} {m : ℕ → ℕ} (S : Selected c P Z F)
    (b : TestedSeries c P S.bands S.request m) {n : ℕ} {K : Set (Sample n)}

/-- For each compact test one constant works on both independent
counts. The regular and energy pairings use the same two columns.
The last eligible stage j tends to infinity by eligibleLimit. -/
theorem placedColumns (hz : Runs C.D Z) (w v : Pattern n) (d e : List (Fin n))
    (hK : IsCompact K) :
    ∃ B > 0, ∀ g s, ∀ᶠ i in Setting.removal g s b.series.threshold,
      let a := site i
      let j := eligibleAt S.m (counts a)
      0 < j ∧ ∀ l, allowedAt b.series.threshold a l → ∀ z ∈ K,
        let X := (testedData b).atLevel a l
        let L := derivatives c.hbar w d
        let M := derivatives c.hbar v e
        ColumnClose (b.data.regulator.law a l).dyn C.D (S.here a) w v d e z.1 z.2 (B / j) ∧
        ‖⟪combine X L z,combine X M z⟫_ℂ - ⟪combine Z L z,combine Z M z⟫_ℂ‖ < B / j := by
  let L := derivatives c.hbar w d
  let M := derivatives c.hbar v e
  obtain ⟨A,ha,hx⟩ := placedCoupling S b hz L hK
  obtain ⟨B,_,hy⟩ := placedCoupling S b hz M hK
  obtain ⟨R,_,hr⟩ := placedPair S b hz L M hK
  obtain ⟨T,_,ht⟩ := placedPair S b hz L (prepend .energy M) hK
  let D := max (max A B) (max R T)
  have hm : (A ≤ D ∧ B ≤ D) ∧ (R ≤ D ∧ T ≤ D) := by
    simp only [← max_le_iff]
    exact le_rfl
  refine ⟨D+1,by linarith [hm.1.1],fun g s => ?_⟩
  filter_upwards [hx g s,hy g s,hr g s,ht g s] with i hi hj h₁ h₂
  refine ⟨hi.1,fun l hl z h => ?_⟩
  have hu := (testedData b).runsAt hl
  exact ⟨⟨_,_,_,_,_,_,hu.mixed (oscillatorHalfStep _) w d z,hu.mixed (oscillatorHalfStep _) v e z,
    hz.mixed (continuumHalfStep C) w d z,hz.mixed (continuumHalfStep C) v e z,
    belowRate hi.1 (hi.2 l hl z h) hm.1.1,belowRate hi.1 (hj.2 l hl z h) hm.1.2,
    hu.pair L M z,hz.pair L M z,belowRate hi.1 (h₂.2 l hl z h) hm.2.2⟩,
    belowRate hi.1 (h₁.2 l hl z h) hm.2.1⟩

end QG.Cutoffs
