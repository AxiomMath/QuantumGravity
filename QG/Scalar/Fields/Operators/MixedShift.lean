import QG.Canonical.InstalledSupply
import QG.Boson.Products

/-! The corrected low modes and the separated high packet modes form one skew frame. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.InstalledSupply

private theorem pairAmp_zero_of_separated {f g : Amp}
    (h : ∀ᵐ k ∂volume, f k = 0 ∨ g k = 0) : pairAmp f g = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [h] with k hk
  rcases hk with hf | hg
  · simp [hf]
  · simp [hg]

private theorem pairAmp_zero_swap {f g : Amp} (h : pairAmp f g = 0) : pairAmp g f = 0 := by
  rw [← pair_conj, h, map_zero]

private theorem cut_span_zero {c : Constants} {x : Realized c} {α : Type} {χ : ℝ → ℝ}
    (hχ : ∀ t, lowEdge x ≤ t → χ t = 0) {q₀ p₀ : α → Amp} {g : Amp}
    (hg : g ∈ Submodule.span ℝ (Set.range (cutAmp c χ ∘ q₀) ∪ Set.range (cutAmp c χ ∘ p₀))) :
    ∀ k, lowEdge x ≤ c.length * ‖k‖ → g k = 0 := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      intro k hk <;> simp [Function.comp_apply, cutAmp, weightedAmp, hχ _ hk]
  | zero => exact fun _ _ => rfl
  | add a b _ _ ha hb =>
    intro k hk
    change a k + b k = 0
    rw [ha k hk, hb k hk, add_zero]
  | smul t a _ ha =>
    intro k hk
    change t • a k = 0
    rw [ha k hk, smul_zero]

private theorem corrected_vanish {c : Constants} {x : Realized c} {α : Type} {χ : ℝ → ℝ}
    (hχ : ∀ t, lowEdge x ≤ t → χ t = 0) {q p q₀ p₀ : α → Amp}
    (hs : sameSpan q p (cutAmp c χ ∘ q₀) (cutAmp c χ ∘ p₀)) :
    ∀ f ∈ Set.range q ∪ Set.range p, ∀ᵐ k ∂volume, lowEdge x ≤ c.length * ‖k‖ → f k = 0 := by
  intro f hf
  obtain ⟨g, hg, he⟩ := (hs f).1 ⟨f, Submodule.subset_span hf, EventuallyEq.rfl⟩
  exact he.mono fun k hk hlo => hk.trans (cut_span_zero hχ hg k hlo)

private theorem pairAmp_modes (f g : Amp) :
    pairAmp (modeQ f) (modeQ g) = (1 / 2 : ℂ) * pairAmp f g ∧
    pairAmp (modeP f) (modeP g) = (1 / 2 : ℂ) * pairAmp f g ∧
    pairAmp (modeQ f) (modeP g) = (Complex.I / 2) * pairAmp f g := by
  let r : ℂ := (Real.sqrt 2 : ℝ)
  have hr : r ^ 2 = 2 := by
    dsimp only [r]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hc : conj r = r := Complex.conj_ofReal _
  have hq : conj (Complex.I / r) = -Complex.I / r := by
    rw [map_div₀, Complex.conj_I, hc]
  have hp : conj (-r⁻¹) = -r⁻¹ := by rw [map_neg, map_inv₀, hc]
  have hqq : conj (Complex.I / r) * (Complex.I / r) = 1 / 2 := by
    rw [hq, div_mul_div_comm, neg_mul, Complex.I_mul_I, neg_neg, ← pow_two, hr]
  have hpp : conj (-r⁻¹) * -r⁻¹ = 1 / 2 := by
    rw [hp, neg_mul_neg, ← mul_inv_rev, ← pow_two, hr, one_div]
  have hqp : conj (Complex.I / r) * -r⁻¹ = Complex.I / 2 := by
    rw [hq, neg_div, neg_mul_neg, div_eq_mul_inv, mul_assoc, ← mul_inv_rev, ← pow_two, hr,
      ← div_eq_mul_inv]
  constructor
  · change pairAmp ((Complex.I / r) • f) ((Complex.I / r) • g) = _
    rw [pair_smul_left, pair_smul_right, ← mul_assoc, hqq]
  constructor
  · change pairAmp ((-r⁻¹) • f) ((-r⁻¹) • g) = _
    rw [pair_smul_left, pair_smul_right, ← mul_assoc, hpp]
  · change pairAmp ((Complex.I / r) • f) ((-r⁻¹) • g) = _
    rw [pair_smul_left, pair_smul_right, ← mul_assoc, hqp]

private theorem packet_pair {β : Type} (f : β → Amp)
    (hn : ∀ i, pairAmp (f i) (f i) = 1)
    (hd : ∀ i j, i ≠ j → Disjoint (tsupport (f i)) (tsupport (f j)))
    (i j : β) : pairAmp (f i) (f j) = if i = j then 1 else 0 := by
  classical
  split_ifs with h
  · subst j
    exact hn i
  · apply pairAmp_zero_of_separated
    refine ae_of_all _ fun k => ?_
    by_cases hk : k ∈ tsupport (f i)
    · exact Or.inr (image_eq_zero_of_notMem_tsupport
        (fun hj => Set.disjoint_left.mp (hd i j h) hk hj))
    · exact Or.inl (image_eq_zero_of_notMem_tsupport hk)

private theorem packet_shift {β : Type} (f : β → Amp) (hf : ∀ i, Annular (f i))
    (hn : ∀ i, pairAmp (f i) (f i) = 1)
    (hd : ∀ i j, i ≠ j → Disjoint (tsupport (f i)) (tsupport (f j))) :
    Shift (modeQ ∘ f) (modeP ∘ f) := by
  classical
  refine ⟨fun i => ⟨amplitude_smul _ (hf i).1, amplitude_smul _ (hf i).1⟩, fun i j => ?_⟩
  simp only [Function.comp_apply]
  obtain ⟨hqq, hpp, hqp⟩ := pairAmp_modes (f i) (f j)
  rw [hqq, hpp, hqp, packet_pair f hn hd]
  split_ifs <;> norm_num [Complex.div_im]

/-- The corrected low modes and the separated normalized high packets share a single `Shift`. -/
theorem mixed_shift {c : Constants} (x : Realized c) {α β : Type} {χ : ℝ → ℝ}
    (hχ : ∀ t, lowEdge x ≤ t → χ t = 0) {q p q₀ p₀ : α → Amp}
    (hl : Shift q p) (hs : sameSpan q p (cutAmp c χ ∘ q₀) (cutAmp c χ ∘ p₀))
    (f : β → Amp) (hf : ∀ i, Annular (f i)) (hn : ∀ i, pairAmp (f i) (f i) = 1)
    (hh : ∀ i k, k ∈ tsupport (f i) → lowEdge x ≤ c.length * ‖k‖)
    (hd : ∀ i j, i ≠ j → Disjoint (tsupport (f i)) (tsupport (f j))) :
    Shift (Sum.elim q (modeQ ∘ f)) (Sum.elim p (modeP ∘ f)) := by
  have hpure := packet_shift f hf hn hd
  have hpair {g : Amp} (hg : g ∈ Set.range q ∪ Set.range p) (i : β) :
      pairAmp g (f i) = 0 := by
    apply pairAmp_zero_of_separated
    refine (corrected_vanish hχ hs g hg).mono fun k hk => ?_
    by_cases h : lowEdge x ≤ c.length * ‖k‖
    · exact Or.inl (hk h)
    · exact Or.inr (image_eq_zero_of_notMem_tsupport fun hki => h (hh i k hki))
  have hQ {g : Amp} (hg : g ∈ Set.range q ∪ Set.range p) (i : β) :
      pairAmp g (modeQ (f i)) = 0 := by
    rw [modeQ, pair_smul_right, hpair hg i, mul_zero]
  have hP {g : Amp} (hg : g ∈ Set.range q ∪ Set.range p) (i : β) :
      pairAmp g (modeP (f i)) = 0 := by
    rw [modeP, pair_smul_right, hpair hg i, mul_zero]
  have hq (i : α) : q i ∈ Set.range q ∪ Set.range p := Or.inl (Set.mem_range_self i)
  have hp (i : α) : p i ∈ Set.range q ∪ Set.range p := Or.inr (Set.mem_range_self i)
  refine ⟨?_, ?_⟩
  · rintro (i | i)
    · exact hl.1 i
    · exact hpure.1 i
  · rintro (i | i) (j | j)
    · simpa only [Sum.elim_inl, Sum.inl.injEq] using hl.2 i j
    · simp [hQ (hq i) j, hP (hp i) j, hP (hq i) j]
    · simp [pairAmp_zero_swap (hQ (hq j) i), pairAmp_zero_swap (hP (hp j) i),
        pairAmp_zero_swap (hQ (hp j) i)]
    · simpa only [Sum.elim_inr, Sum.inr.injEq] using hpure.2 i j

/-- The installed low working, spare and clock modes together with the forty high packets. -/
theorem installedSupply_mixed_shift {c : Constants} {x : Realized c} {w : Field x}
    {ι : Type} [Fintype ι] {A : OscFrame w ι} {j m : ℕ} {ε : ℝ}
    {U : Canonical.Timing.StockBand A j ε} {F : Canonical.Spares.Frame U.D m}
    {order : ℕ} (P : Frame U F order) :
    Shift (Sum.elim (Sum.elim P.q (modeQ ∘ P.clock)) (modeQ ∘ packetAmp c U.E j))
      (Sum.elim (Sum.elim P.p (modeP ∘ P.clock)) (modeP ∘ packetAmp c U.E j)) :=
  mixed_shift x P.cutoff.2.2.2 P.skew P.corrected (packetAmp c U.E j)
    (fun i => (P.packets i).1) (fun i => (P.packets i).2.1)
    (fun i k hk => ((P.packets i).2.2 k hk).1) P.distinctPackets

end QG.Scalar.Fields
