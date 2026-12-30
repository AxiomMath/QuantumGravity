import QG.Scalar.BlackHoles.Records.Outgoing.HousingTensorNormalization
import Mathlib.Data.Fintype.Perm

/-! The exact permutation and factorial identity for the coherent tensor wave. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Records

open ScalarModel Canonical.BH.Driven

private def goesToParts {α β γ : Type*} (e : α ⊕ β ≃ γ) (p : γ → Prop)
    (σ : Equiv.Perm γ) : Prop :=
  (∀ a, p (σ (e (.inl a)))) ∧ ∀ b, ¬p (σ (e (.inr b)))

private def restrictLeft {α β γ : Type*} (e : α ⊕ β ≃ γ) (p : γ → Prop)
    (h₁ : ∀ a, p (e (.inl a))) (h₂ : ∀ b, ¬p (e (.inr b))) : α ≃ {i // p i} :=
  Equiv.ofBijective (fun a => ⟨e (.inl a), h₁ a⟩)
    ⟨fun a b h => Sum.inl.inj (e.injective (congrArg Subtype.val h)), by
      intro i
      obtain ⟨a | b, he⟩ := e.surjective i.val
      · exact ⟨a, Subtype.ext he⟩
      · exact (h₂ b (he ▸ i.property)).elim⟩

private def partitionPermEquiv {α β γ : Type*} (e : α ⊕ β ≃ γ) (p : γ → Prop) :
    {σ : Equiv.Perm γ // goesToParts e p σ} ≃
      ((α ≃ {i // p i}) × (β ≃ {i // ¬p i})) where
  toFun σ :=
    (restrictLeft (e.trans σ.val) p σ.property.1 σ.property.2,
      restrictLeft ((Equiv.sumComm β α).trans (e.trans σ.val)) (fun i => ¬p i)
        σ.property.2 (fun a h => h (σ.property.1 a)))
  invFun f :=
    ⟨e.symm.trans ((Equiv.sumCongr f.1 f.2).trans (Equiv.sumCompl p)), by
      constructor <;> intro a
      · simpa [goesToParts] using (f.1 a).property
      · simpa [goesToParts] using (f.2 a).property⟩
  left_inv σ := by
    apply Subtype.ext
    ext x
    obtain ⟨a | b, rfl⟩ := e.surjective x
    · simp [restrictLeft]
    · simp [restrictLeft]
  right_inv f := by
    ext a
    · simp [restrictLeft]
    · simp [restrictLeft]

private theorem partitionPerm_card {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
    (e : α ⊕ β ≃ γ) (p : γ → Prop) [DecidablePred p] (h : Fintype.card α = Fintype.card {i // p i}) :
    Fintype.card {σ : Equiv.Perm γ // goesToParts e p σ} =
      (Fintype.card α).factorial * (Fintype.card β).factorial := by
  have hcard := Fintype.card_congr ((Equiv.sumCompl p).trans e.symm)
  simp only [Fintype.card_sum] at hcard
  have hb : Fintype.card β = Fintype.card {i // ¬p i} := by omega
  let ea : α ≃ {i // p i} :=
    (Fintype.equivFin α).trans (Fintype.equivFinOfCardEq h.symm).symm
  let eb : β ≃ {i // ¬p i} :=
    (Fintype.equivFin β).trans (Fintype.equivFinOfCardEq hb.symm).symm
  rw [Fintype.card_congr (partitionPermEquiv e p), Fintype.card_prod,
    Fintype.card_equiv ea, Fintype.card_equiv eb]

private theorem partitionPerm_sum {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
    (e : α ⊕ β ≃ γ) (p : γ → Prop) [DecidablePred p] (f g : γ → ℂ) :
    ∑ σ : Equiv.Perm γ,
      (∏ a, if p (σ (e (.inl a))) then f (σ (e (.inl a))) else 0) *
        (∏ b, if p (σ (e (.inr b))) then 0 else g (σ (e (.inr b)))) =
      if Fintype.card α = Fintype.card {i // p i} then
        ((Fintype.card α).factorial * (Fintype.card β).factorial : ℕ) *
          (∏ i, if p i then f i else g i) else 0 := by
  let F (i : γ) := if p i then f i else g i
  let m := ∏ i, F i
  have hterm (σ : Equiv.Perm γ) :
      (∏ a, if p (σ (e (.inl a))) then f (σ (e (.inl a))) else 0) *
        (∏ b, if p (σ (e (.inr b))) then 0 else g (σ (e (.inr b)))) =
      if goesToParts e p σ then m else 0 := by
    by_cases hs : goesToParts e p σ
    · have hl (a : α) : (if p (σ (e (.inl a))) then f (σ (e (.inl a))) else 0) = F (σ (e (.inl a))) := by
        simp [F, hs.1 a]
      have hr (b : β) : (if p (σ (e (.inr b))) then 0 else g (σ (e (.inr b)))) = F (σ (e (.inr b))) := by
        simp [F, hs.2 b]
      simp_rw [hl, hr, ite_eq_left hs, ← Fintype.prod_sum_type (f := fun u => F (σ (e u)))]
      exact (e.trans σ).prod_comp F
    · rw [ite_eq_right hs]
      by_cases hl : ∀ a, p (σ (e (.inl a)))
      · have hr : ∃ b, p (σ (e (.inr b))) := by
          by_contra! hh
          exact hs ⟨hl, hh⟩
        obtain ⟨b, hb⟩ := hr
        have hzero : (∏ b, if p (σ (e (.inr b))) then 0 else g (σ (e (.inr b)))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hb])
        rw [hzero, mul_zero]
      · obtain ⟨a, ha⟩ := not_forall.mp hl
        have hzero : (∏ a, if p (σ (e (.inl a))) then f (σ (e (.inl a))) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])
        rw [hzero, zero_mul]
  simp_rw [hterm]
  by_cases h : Fintype.card α = Fintype.card {i // p i}
  · rw [ite_eq_left h, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      ← Fintype.card_subtype, partitionPerm_card e p h]
  · rw [ite_eq_right h]
    have hn (σ : Equiv.Perm γ) : ¬goesToParts e p σ :=
      fun hs => h (Fintype.card_congr ((partitionPermEquiv e p ⟨σ, hs⟩).1))
    simp [hn]

private theorem tensorFactorial {n a : ℕ} (ha : a ≤ n) (z : ℂ) :
    (Real.sqrt (n.choose a) : ℂ) / n.factorial *
      (((a.factorial * (n - a).factorial : ℕ) : ℂ) * z /
        ((Real.sqrt a.factorial : ℂ) * (Real.sqrt (n - a).factorial : ℂ))) =
      z / Real.sqrt n.factorial := by
  let X : ℝ := a.factorial
  let Y : ℝ := (n - a).factorial
  let N : ℝ := n.factorial
  let B : ℝ := n.choose a
  have hX : 0 < X := by
    change (0 : ℝ) < (a.factorial : ℝ)
    exact_mod_cast a.factorial_pos
  have hY : 0 < Y := by
    change (0 : ℝ) < ((n - a).factorial : ℝ)
    exact_mod_cast (n - a).factorial_pos
  have hN : 0 < N := by
    change (0 : ℝ) < (n.factorial : ℝ)
    exact_mod_cast n.factorial_pos
  have hB : 0 ≤ B := by positivity
  have hBXY : B * X * Y = N := by
    dsimp only [B, X, Y, N]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha
  have hroot : Real.sqrt B * (Real.sqrt X * Real.sqrt Y) = Real.sqrt N := by
    rw [← mul_assoc, ← Real.sqrt_mul hB, ← Real.sqrt_mul (mul_nonneg hB hX.le), hBXY]
  have hrootC : (Real.sqrt B : ℂ) * ((Real.sqrt X : ℂ) * (Real.sqrt Y : ℂ)) =
      (Real.sqrt N : ℂ) := by exact_mod_cast hroot
  have hxy : (((Real.sqrt X : ℂ) * (Real.sqrt Y : ℂ)) ^ 2) = (X : ℂ) * (Y : ℂ) := by
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow, Real.sq_sqrt hX.le, Real.sq_sqrt hY.le]
  have hn : ((Real.sqrt N : ℂ) ^ 2) = (N : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hN.le]
  have hx₀ : (Real.sqrt X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hX).ne'
  have hy₀ : (Real.sqrt Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hY).ne'
  have hn₀ : (Real.sqrt N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hN).ne'
  simp only [Nat.cast_mul]
  change (Real.sqrt B : ℂ) / (N : ℂ) *
      (((X : ℂ) * (Y : ℂ)) * z / ((Real.sqrt X : ℂ) * (Real.sqrt Y : ℂ))) =
      z / Real.sqrt N
  rw [← hxy, ← hn]
  calc
    _ = ((Real.sqrt B : ℂ) * ((Real.sqrt X : ℂ) * (Real.sqrt Y : ℂ))) * z /
        (Real.sqrt N : ℂ) ^ 2 := by
      field_simp
    _ = _ := by
      rw [hrootC]
      field_simp

/-- The permutation sum of the normalized occupation splits for a marked set of slots. -/
theorem coherentOccupation_sum (n : ℕ) (p : Fin n → Prop) [DecidablePred p] (f g : Fin n → ℂ) :
    (∑ m : Fin (n + 1),
      let a := m.val
      let b := n - a
      let eq := Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt)
      let head := fun i : Fin a => Fin.cast eq (Fin.castAdd b i)
      let tail := fun i : Fin b => Fin.cast eq (Fin.natAdd a i)
      (Real.sqrt (n.choose a) : ℂ) / n.factorial *
        ∑ σ : Equiv.Perm (Fin n),
          ((∏ i, if p (σ (head i)) then f (σ (head i)) else 0) / Real.sqrt a.factorial) *
          ((∏ i, if p (σ (tail i)) then 0 else g (σ (tail i))) / Real.sqrt b.factorial)) =
      (∏ i, if p i then f i else g i) / Real.sqrt n.factorial := by
  let z := ∏ i, if p i then f i else g i
  let d := Fintype.card {i // p i}
  let a₀ : Fin (n + 1) := ⟨d, Nat.lt_succ_of_le (by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_le p)⟩
  let term (m : Fin (n + 1)) : ℂ :=
    let a := m.val
    let b := n - a
    let eq := Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt)
    let head := fun i : Fin a => Fin.cast eq (Fin.castAdd b i)
    let tail := fun i : Fin b => Fin.cast eq (Fin.natAdd a i)
    (Real.sqrt (n.choose a) : ℂ) / n.factorial *
      ∑ σ : Equiv.Perm (Fin n),
        ((∏ i, if p (σ (head i)) then f (σ (head i)) else 0) / Real.sqrt a.factorial) *
        ((∏ i, if p (σ (tail i)) then 0 else g (σ (tail i))) / Real.sqrt b.factorial)
  change ∑ m, term m = z / Real.sqrt n.factorial
  have hterm (m : Fin (n + 1)) : term m =
      if m = a₀ then z / Real.sqrt n.factorial else 0 := by
    let a := m.val
    let b := n - a
    have ha : a ≤ n := Nat.le_of_lt_succ m.isLt
    let he : a + b = n := Nat.add_sub_of_le ha
    let e : Fin a ⊕ Fin b ≃ Fin n := finSumFinEquiv.trans (finCongr he)
    change (Real.sqrt (n.choose a) : ℂ) / n.factorial *
      (∑ σ : Equiv.Perm (Fin n),
        ((∏ i, if p (σ (e (.inl i))) then f (σ (e (.inl i))) else 0) / Real.sqrt a.factorial) *
        ((∏ i, if p (σ (e (.inr i))) then 0 else g (σ (e (.inr i)))) / Real.sqrt b.factorial)) = _
    conv_lhs =>
      arg 2
      simp only [div_mul_div_comm, ← Finset.sum_div]
    have hsum := partitionPerm_sum e p f g
    rw [hsum]
    simp only [Fintype.card_fin]
    have hm : a = d ↔ m = a₀ := by
      change m.val = a₀.val ↔ m = a₀
      exact Fin.ext_iff.symm
    change (Real.sqrt (n.choose a) : ℂ) / n.factorial *
      ((if a = d then ((a.factorial * b.factorial : ℕ) : ℂ) * z else 0) /
        ((Real.sqrt a.factorial : ℂ) * Real.sqrt b.factorial)) = _
    by_cases h : m = a₀
    · rw [ite_eq_left (hm.mpr h), ite_eq_left h]
      exact tensorFactorial ha z
    · rw [ite_eq_right (fun he => h (hm.mp he)), ite_eq_right h]
      simp
  simp_rw [hterm]
  simp

/-- Complementary momentum masks reproduce the single coherent sector under the literal occupation sum. -/
theorem occupationTensorWave_coherent (V : Set Space3) (f g : Amp) (n : ℕ) :
    occupationTensorWave (exponentialSector (Vᶜ.indicator f))
      (exponentialSector (V.indicator g)) n =
    exponentialSector (Vᶜ.indicator f + V.indicator g) n := by
  funext k j
  let p (i : Fin n) := k i ∉ V
  let F (i : Fin n) := f (k i) (j i)
  let G (i : Fin n) := g (k i) (j i)
  have hf (i : Fin n) : Vᶜ.indicator f (k i) (j i) = if p i then F i else 0 := by
    by_cases hi : k i ∈ V <;> simp [p, F, Set.indicator, hi]
  have hg (i : Fin n) : V.indicator g (k i) (j i) = if p i then 0 else G i := by
    by_cases hi : k i ∈ V <;> simp [p, G, Set.indicator, hi]
  have hfg (i : Fin n) : (Vᶜ.indicator f + V.indicator g) (k i) (j i) =
      if p i then F i else G i := by
    rw [Pi.add_apply, Pi.add_apply, hf, hg]
    split <;> simp
  simp only [occupationTensorWave, exponentialSector, Function.comp_apply, hf, hg, hfg]
  simpa only using coherentOccupation_sum n p F G

/-- The physical product on complementary frequency spaces has the actual canonical tensor wave. -/
theorem housingFrequencySplit_wave {c : Constants} (x : Realized c) (R : ℝ)
    (a : (housingHighFock x R).E) (b : (housingLowFock x R).E) (n : ℕ) :
    x.F.wave n ((housingFrequencySplit x R).pair a b) =ᵐ[volume]
      tensorWave (a : x.H.E) (b : x.H.E) n :=
  housingFrequencySplit_wave_of_normalization x R
    (fun f g m => occupationTensorWave_coherent (housingFrequencyBand (c := c) R)
      (f : Amp) (g : Amp) m) a b n

end QG.Scalar.Records
