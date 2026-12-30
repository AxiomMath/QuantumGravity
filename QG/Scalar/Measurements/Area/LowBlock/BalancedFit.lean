import QG.Scalar.Measurements.Area.LowBlock.BalancedRow

/-! Assemble all retained rows. The moment tests above the target
degree vanish at every order, including orders beyond the radial fit. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.LowBlock

open ScalarModel ScalarModel.BH ScalarModel.Null Boson Barriers QG.Scalar.Laboratory Exterior Synthesis
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 768

open Records (degreeLines mem_degreeLines)

variable {c : Constants}

abbrev FitRow (a : ℝ) := ↥(degreeLines ⌊a⌋₊)
abbrev FitIndex (a : ℝ) := FitRow a × PairTerm (jointDegree ⌈a^8⌉₊)

theorem fitRow_degree {a : ℝ} (ha : 0 ≤ a) (j : FitRow a) : (j.val.degree : ℝ) ≤ a :=
  (Nat.cast_le.mpr ((mem_degreeLines _ _).mp j.property)).trans (Nat.floor_le ha)

private theorem collect_rows {a : ℝ} (ha : 0 ≤ a)
    {l : ModeIndex} {s : ℕ} (hs : a < (l.degree : ℝ) ∨ s ≤ ⌈a^8⌉₊)
    {z : ℝ} (hz : a < (l.degree : ℝ) → z = 0)
    (f : FitIndex a → ℝ)
    (h : ∀ j : FitRow a, (l ≠ j.val ∨ s ≤ ⌈a^8⌉₊) →
      (∑ e, f (j,e)) = if l = j.val then z else 0) :
    ∑ i, f i = z := by
  rw [Fintype.sum_prod_type]
  by_cases hl : a < (l.degree : ℝ)
  · rw [hz hl]
    apply Finset.sum_eq_zero
    intro j _
    have hne : l ≠ j.val := fun he => hl.not_ge (he.symm ▸ fitRow_degree ha j)
    rw [h j (.inl hne), ite_eq_right hne]
  · let k : FitRow a := ⟨l,(mem_degreeLines _ _).mpr (Nat.le_floor (not_lt.mp hl))⟩
    rw [Finset.sum_eq_single k]
    · rw [h k (.inr (hs.resolve_left hl)),ite_eq_left (show l = k.val from rfl)]
    · intro j _ hj
      have hne : l ≠ j.val := fun he => hj (Subtype.ext he.symm)
      rw [h j (.inl hne), ite_eq_right hne]
    · simp

/-- Restrict one complete collection of physical pairs for one real target.
The indexing and both componentwise bounds are uniform in that target. -/
theorem exists_balanced_fit (shear : Shear c) :
    ∃ A : ℝ, ∀ a ≥ A, ∀ {L R : ℝ}, a^400 ≤ R → ∀ hL : 0 < L,
      ∀ {ι : Type} [Fintype ι] {t : ι → ℝ} (b : ∀ p, BandScale shear.cut L R (t p)),
      (∀ p q, p ≠ q → ∀ x, bandBox R (t p) x → ¬bandCore (t q) x) →
      ∀ y : realFrameSpace, ‖y‖ ≤ 1 →
      (∀ l : ModeIndex, a < (l.degree : ℝ) → whiteRadialEquiv y l = 0) →
      let m := ⌈a^8⌉₊
      let M := ⌈a^16⌉₊
      Fintype.card (RestrictionIndex (jointDegree m) M) < Fintype.card ι →
      ∃ (v u : FitIndex a → ι → ℝ),
        (∀ i p, |v i p| ≤ 1) ∧
        (∀ i p, |u i p| ≤ Real.exp (((m : ℝ)+2+1/64)*R)) ∧
        (∀ i : FitIndex a,
          let A := whiteInfraredResidual (lowRadius R) M
          let r := packetSum b (v i) none i.2.2.1
          let z := packetSum b (u i) (some i.2.1) i.2.2.2
          A r = r ∧ A z = z) ∧
        (∀ i : FitIndex a, ∀ x z, scaledKernel shear hL (packetSum b (v i) none i.2.2.1)
          (whiteMomentProjection (lowRadius R) M x) (whiteMomentProjection (lowRadius R) M z) = 0) ∧
        (∀ (l : ModeIndex) (s : ℕ), (a < (l.degree : ℝ) ∨ s ≤ m) →
          (∑ i : FitIndex a, scaledShear shear hL (packetSum b (v i) none i.2.2.1)
            (packetSum b (u i) (some i.2.1) i.2.2.2)
            (whiteMomentGenerator (lowRadius R) l s)) =
          ⟪radialMoment a s, whiteRadialEquiv y l⟫_ℝ) := by
  obtain ⟨A,hA⟩ := exists_balanced_row shear
  refine ⟨max 0 A,?_⟩
  intro a ha L R hR hL ι inst t b hsep y hy hhigh m M hcard
  have ha₀ := (le_max_left 0 A).trans ha
  choose v w hv hw hfix hpp hfit using fun j : FitRow a =>
    hA a ((le_max_right 0 A).trans ha) hR hL b hsep j.val (fitRow_degree ha₀ j) y hy hcard
  refine ⟨fun i => v i.1,fun i p => v i.1 p * w i.1 p i.2,fun i => hv i.1,
    fun i p => hw i.1 p i.2,fun i => hfix i.1 i.2,fun i => hpp i.1 i.2,?_⟩
  intro l s hs
  refine collect_rows ha₀ hs (fun hl => ?_) _ (fun j hj => (hfit j l s hj).trans ?_)
  · rw [hhigh l hl, inner_zero_right]
  · by_cases he : l = j.val
    · rw [he]
    · rw [ite_eq_right he, ite_eq_right he]

end QG.Scalar.Measurements.Area.LowBlock
