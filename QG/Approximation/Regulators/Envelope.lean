import QG.Approximation.Regulators.Adjustment

/-! The refit and its envelope. Complete every old refit before the switch and make the
newest replacement last. Tests on the newest output can use its entire continuous family.
-/

noncomputable section
open Filter Set MvPolynomial
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator

variable {a b G S J i : ℕ} {hbar : ℝ} {P : Box a b → PhasePoly (G+S)}
    {Win : ∀ A : Counts, AtCounts a b A → Prop}

/-- No cutoff enters the recursion over the earlier rectangles. -/
theorem auxiliary_sum (hP : BoxPolynomial G S P) (J : ℕ)
    (hg : i ≤ G) (hs : i ≤ S)
    (h : ∀ A, A.index ≤ i → Replaceable hbar A (Win A)) :
    ∃ U, Adjustment G S J U ∧
      ∀ A : Counts, A.index ≤ i → Win A (onCount A (fun θ => P θ + U θ)) := by
  induction i with
  | zero =>
    exact ⟨_,.zero,fun A ha => (A.pos.not_ge ha).elim⟩
  | succ i ih =>
    obtain ⟨U,hu,hw⟩ := ih (by omega) (by omega) (fun A ha => h A (ha.trans (Nat.le_succ _)))
    let A := Counts.visit i
    have ha : A.index = i+1 := Counts.index_visit i
    obtain ⟨V,hv,hm,he⟩ := (h A ha.le).update (Counts.bounds (ha.le.trans hg)).1
      (Counts.bounds (ha.le.trans hs)).2 hP hu
    refine ⟨V,hv,fun B hb => ?_⟩
    rcases hb.eq_or_lt with hb|hb
    · rwa [Counts.index_injective (hb.trans ha.symm)]
    have he' : onCount B (fun θ => P θ + V θ) = onCount B (fun θ => P θ + U θ) := by
      funext θ
      have ht := congrFun (he B (hb.trans_eq ha.symm)) θ
      simp only [onCount,map_add] at ht ⊢
      rw [ht]
    rw [he']
    exact hw B (Nat.le_of_lt_succ hb)

def blendSymbol {n : ℕ} (χ : ℝ) (P M : PhasePoly n) :=
  ((1-χ:ℝ):ℂ) • P + (χ:ℂ) • M

theorem blendSymbol_eq {n : ℕ} (χ : ℝ) (P M : PhasePoly n) :
    blendSymbol χ P (P+M) = P + (χ:ℂ) • M := by
  rw [blendSymbol,Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul,smul_add]
  abel

theorem rectangle_envelope (hP : BoxPolynomial G S P) (J : ℕ)
    (hg : i+1 ≤ G) (hs : i+1 ≤ S)
    (h : ∀ A, A.index ≤ i → Replaceable hbar A (Win A))
    {New : AtCounts a b (Counts.visit i) → Prop}
    (hnew : Replaceable hbar (Counts.visit i) New)
    {χ : Box a b → ℝ} (hc : Continuous χ) :
    ∃ U, Adjustment G S J U ∧
      New (onCount (Counts.visit i) (fun θ => P θ + U θ)) ∧
      ∀ A : Counts, A.index ≤ i → ∃ M, Win A M ∧ ∀ θ,
        onCount A (fun θ => P θ + U θ) θ = blendSymbol (χ θ) (onCount A P θ) (M θ) ∧
        (χ θ = 0 → onCount A U θ = 0) := by
  obtain ⟨V,hv,hw⟩ := auxiliary_sum hP J (by omega : i ≤ G) (by omega : i ≤ S) h
  have ha := Counts.index_visit i
  obtain ⟨U,hu,hn,he⟩ := hnew.update (Counts.bounds (ha.le.trans hg)).1
    (Counts.bounds (ha.le.trans hs)).2 hP (hv.scale hc)
  refine ⟨U,hu,hn,fun A hA => ⟨_,hw A hA,fun θ => ?_⟩⟩
  have ht := congrFun (he A (by omega)) θ
  simp only [onCount,map_add,map_smul] at ht ⊢
  rw [ht,blendSymbol_eq]
  exact ⟨rfl,by intro hz; rw [hz,Complex.ofReal_zero,zero_smul]⟩

end QG.Approximation
