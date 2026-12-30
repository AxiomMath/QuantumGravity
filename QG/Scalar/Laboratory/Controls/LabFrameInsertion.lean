import QG.Scalar.Laboratory.Controls.HighPackets
import QG.Scalar.Laboratory.Controls.ScoreScale
import QG.Scalar.Scattering.Radial.Injections
import QG.Scalar.Scattering.PhaseSpace.Spectator
import QG.Boson.Coordinates
import Mathlib.GroupTheory.Perm.Finite

/-! Symmetric insertion of the forty marked scalar legs. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Lab QG.Canonical.InstalledSupply

variable {c : Constants} {j m : ℕ}

private def insertionFactor (m : ℕ) : ℝ :=
  Real.sqrt (((40 + m).factorial : ℝ) / m.factorial)

private def orderedPacketInsertion (c : Constants) (E : Envelopes) (j : ℕ)
    (u : Sector m) : Sector (40 + m) :=
  addSlot (productLabel (packetAmp c E j)) u

/-- Normalized symmetrization of the forty prescribed high legs followed by the low sector. -/
def packetInsertionSector (c : Constants) (E : Envelopes) (j : ℕ)
    (u : Sector m) : Sector (40 + m) :=
  (insertionFactor m : ℂ) • symmetrize (orderedPacketInsertion c E j u)

private theorem labelRadius_le (hj : 2 ≤ j) : (j : ℝ) ^ (-3 : ℤ) ≤ 1 / 8 := by
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  rw [zpow_neg, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  convert pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hj' 3 using 1 <;> norm_num

private theorem labelRadius_high (hj : 2 ≤ j) {r : ℝ} {i : Fin 40}
    (hr : |r - bandSlot j i| < (j : ℝ) ^ (-3 : ℤ)) : 1 < r := by
  have hcarrier := one_le_carrier j
  have hslot : 100 ≤ bandSlot j i := by
    unfold bandSlot
    have hi : 100 ≤ 100 + (i.val : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
    exact (mul_le_mul_of_nonneg_right hi (zero_le_one.trans hcarrier)).trans'
      (le_mul_of_one_le_right (by norm_num) hcarrier)
  linarith [(abs_lt.mp (hr.trans_le (labelRadius_le hj))).1]

private theorem labelRadius_unique (hj : 2 ≤ j) {r : ℝ} {i l : Fin 40}
    (hi : |r - bandSlot j i| < (j : ℝ) ^ (-3 : ℤ))
    (hl : |r - bandSlot j l| < (j : ℝ) ^ (-3 : ℤ)) : i = l := by
  have hp {a b : Fin 40} (hab : a < b) : 1 ≤ bandSlot j b - bandSlot j a := by
    have hab' : (a.val : ℝ) + 1 ≤ b.val := by
      exact_mod_cast (show a.val + 1 ≤ b.val from hab)
    have hcarrier := one_le_carrier j
    unfold bandSlot
    nlinarith only [hcarrier, mul_le_mul_of_nonneg_right hab' (zero_le_one.trans hcarrier)]
  by_contra h
  have hi' := abs_lt.mp (hi.trans_le (labelRadius_le hj))
  have hl' := abs_lt.mp (hl.trans_le (labelRadius_le hj))
  rcases lt_or_gt_of_ne h with h | h
  · linarith only [hp h, hi'.1, hi'.2, hl'.1, hl'.2]
  · linarith only [hp h, hi'.1, hi'.2, hl'.1, hl'.2]

private theorem packetAmp_marked (E : Envelopes)
    (hPacket : ∀ i, ∀ p ∈ tsupport (packetAmp c E j i),
      |c.length * ‖p‖ - bandSlot j i| < (j : ℝ) ^ (-3 : ℤ))
    {i : Fin 40} {p : Space3} {s : Component} (h : packetAmp c E j i p s ≠ 0) :
    |c.length * ‖p‖ - bandSlot j i| < (j : ℝ) ^ (-3 : ℤ) ∧ s = sc := by
  have hp : p ∈ Function.support (packetAmp c E j i) := by
    intro hz
    exact h (congrFun hz s)
  refine ⟨hPacket i p (subset_closure hp), ?_⟩
  by_contra hs
  exact h (by simp [packetAmp, hs])

private def fixesHigh (σ : Equiv.Perm (Fin (40 + m))) : Prop :=
  ∀ i : Fin 40, σ (Fin.castAdd m i) = Fin.castAdd m i

private def tailPerm (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (40 + m)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr (Equiv.refl (Fin 40)) σ)

private theorem tailPerm_high (σ : Equiv.Perm (Fin m)) : fixesHigh (tailPerm σ) := by
  intro i
  simp [tailPerm, Equiv.permCongr_apply]

private theorem tailPerm_low (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    tailPerm σ (Fin.natAdd 40 i) = Fin.natAdd 40 (σ i) := by
  simp [tailPerm, Equiv.permCongr_apply]

private theorem tailPerm_injective : Function.Injective (tailPerm (m := m)) := by
  intro σ τ h
  apply Equiv.ext
  intro i
  exact (Fin.natAdd_injective (m := m) 40) (by rw [← tailPerm_low, h, tailPerm_low])

private theorem exists_tailPerm {σ : Equiv.Perm (Fin (40 + m))} (hσ : fixesHigh σ) :
    ∃ τ, tailPerm τ = σ := by
  let e : Fin 40 ⊕ Fin m ≃ Fin (40 + m) := finSumFinEquiv
  let ρ := e.symm.permCongr σ
  have hi (i : Fin 40) : ρ (.inl i) = .inl i := by
    simp only [ρ, Equiv.permCongr_apply, Equiv.symm_symm]
    exact e.symm_apply_eq.mpr (hσ i)
  obtain ⟨⟨v, τ⟩, hρ⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
    (σ := ρ) (by
      rintro _ ⟨i, rfl⟩
      exact ⟨i, (hi i).symm⟩)
  have hv : v = 1 := by
    apply Equiv.ext
    intro i
    apply Sum.inl_injective (β := Fin m)
    simpa [Equiv.Perm.sumCongrHom_apply] using
      (congrArg (fun s : Equiv.Perm (Fin 40 ⊕ Fin m) => s (.inl i)) hρ).trans (hi i)
  refine ⟨τ, ?_⟩
  apply e.symm.permCongr.injective
  change e.symm.permCongr (e.permCongr (Equiv.sumCongr (Equiv.refl (Fin 40)) τ)) = ρ
  rw [← hρ, hv]
  exact e.permCongr.symm_apply_apply _

private theorem card_fixesHigh :
    (Finset.univ.filter (fixesHigh (m := m))).card = m.factorial := by
  let T : Equiv.Perm (Fin m) → {σ : Equiv.Perm (Fin (40 + m)) // fixesHigh σ} :=
    fun σ => ⟨tailPerm σ, tailPerm_high σ⟩
  have hT : Function.Bijective T := by
    constructor
    · intro σ τ h
      exact tailPerm_injective (congrArg Subtype.val h)
    · rintro ⟨σ, hσ⟩
      obtain ⟨τ, rfl⟩ := exists_tailPerm hσ
      exact ⟨τ, rfl⟩
  simpa [Fintype.card_subtype, Fintype.card_perm] using
    (Fintype.card_congr (Equiv.ofBijective T hT)).symm

private theorem packetInsertion_term_fixesHigh (E : Envelopes) (hj : 2 ≤ j)
    (hPacket : ∀ i, ∀ p ∈ tsupport (packetAmp c E j i),
      |c.length * ‖p‖ - bandSlot j i| < (j : ℝ) ^ (-3 : ℤ))
    {u : Sector m} {p : Forty} {k : Shell m} {a : Spins m}
    (hp : highSupport c j p) (hk : ∀ i, c.length * ‖k i‖ < 1)
    {σ : Equiv.Perm (Fin (40 + m))}
    (h : orderedPacketInsertion c E j u (Fin.append p k ∘ σ)
      (Fin.append (fun _ => sc) a ∘ σ) ≠ 0) : fixesHigh σ := by
  intro i
  have hFactor : packetAmp c E j i
      ((Fin.append p k ∘ σ) (Fin.castAdd m i))
      ((Fin.append (fun _ => sc) a ∘ σ) (Fin.castAdd m i)) ≠ 0 := by
    intro hz
    apply h
    unfold orderedPacketInsertion addSlot productLabel
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, zero_mul]
  have hi := (packetAmp_marked E hPacket hFactor).1
  rw [Function.comp_apply] at hi
  generalize hy : σ (Fin.castAdd m i) = t at hi ⊢
  cases t using Fin.addCases with
  | left l =>
    simp only [Fin.append_left] at hi
    rw [labelRadius_unique hj hi (hp l)]
  | right l =>
    simp only [Fin.append_right] at hi
    exact (not_lt_of_ge (labelRadius_high hj hi).le (hk l)).elim

private theorem packetInsertion_tail_term (E : Envelopes) {u : Sector m}
    (hu : SymmetricSector u) (p : Forty) :
    ∀ᵐ k : Shell m ∂volume, ∀ a : Spins m, ∀ σ : Equiv.Perm (Fin (40 + m)),
      fixesHigh σ →
      orderedPacketInsertion c E j u (Fin.append p k ∘ σ)
        (Fin.append (fun _ => sc) a ∘ σ) =
      (∏ i, packetAmp c E j i (p i) sc) * u k a := by
  filter_upwards [ae_all_iff.mpr hu.2.1] with k hk a σ hσ
  obtain ⟨τ, rfl⟩ := exists_tailPerm hσ
  have hLow (α : Type) (p' : Fin 40 → α) (k' : Fin m → α) :
      (fun i => (Fin.append p' k' ∘ tailPerm τ) (Fin.natAdd 40 i)) = k' ∘ τ := by
    funext i
    simp only [Function.comp_apply, tailPerm_low, Fin.append_right]
  have hHigh := tailPerm_high τ
  unfold fixesHigh at hHigh
  unfold orderedPacketInsertion addSlot
  rw [hLow Space3 p k, hLow Component (fun _ => sc) a, hk τ a]
  simp only [productLabel, Function.comp_apply, hHigh, Fin.append_left]

/-- On the marked first forty coordinates and any low tuple below the strict selector
edge, the original square-root extraction factor exactly cancels the insertion factor. -/
theorem packetInsertionSector_marked (E : Envelopes) (hj : 2 ≤ j)
    (hPacket : ∀ i, ∀ p ∈ tsupport (packetAmp c E j i),
      |c.length * ‖p‖ - bandSlot j i| < (j : ℝ) ^ (-3 : ℤ))
    {u : Sector m} (hu : SymmetricSector u) (p : Forty) (hp : highSupport c j p) :
    ∀ᵐ k : Shell m ∂volume, (∀ i, c.length * ‖k i‖ < 1) →
      ∀ a : Spins m,
        (Real.sqrt (((40 + m).factorial : ℝ) / m.factorial) : ℂ) *
          packetInsertionSector c E j u (Fin.append p k) (Fin.append (fun _ => sc) a) =
        (∏ i, packetAmp c E j i (p i) sc) * u k a := by
  filter_upwards [packetInsertion_tail_term (c := c) (j := j) E hu p] with k hk hLow a
  let r := (∏ i, packetAmp c E j i (p i) sc) * u k a
  have hTerm (σ : Equiv.Perm (Fin (40 + m))) :
      orderedPacketInsertion c E j u (Fin.append p k ∘ σ)
        (Fin.append (fun _ => sc) a ∘ σ) = if fixesHigh σ then r else 0 := by
    split_ifs with hσ
    · exact hk a σ hσ
    · by_contra h
      exact hσ (packetInsertion_term_fixesHigh E hj hPacket hp hLow h)
  have hN : (↑((40 + m).factorial) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (40 + m)
  have hM : (↑m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hSq : (insertionFactor m : ℂ) ^ 2 = (↑((40 + m).factorial) : ℂ) / ↑m.factorial := by
    rw [← Complex.ofReal_pow, insertionFactor, Real.sq_sqrt (by positivity), Complex.ofReal_div,
      Complex.ofReal_natCast, Complex.ofReal_natCast]
  change (insertionFactor m : ℂ) * _ = r
  simp only [packetInsertionSector, Pi.smul_apply, smul_eq_mul, symmetrize, hTerm]
  rw [← Finset.sum_filter, Finset.sum_const, card_fixesHigh, nsmul_eq_mul, ← mul_assoc,
    ← pow_two, hSq]
  field_simp

private theorem low_not_head (i : Fin m) :
    Fin.natAdd 40 i ∉ Set.range (Fin.castAddEmb m : Fin 40 ↪ Fin (40 + m)) := by
  rintro ⟨l, hl⟩
  have h : l.val = 40 + i.val := congrArg Fin.val hl
  omega

private theorem selector_sum_append (p : Forty) (k : Shell m) :
    (∑ i, if i ∉ Set.range (Fin.castAddEmb m : Fin 40 ↪ Fin (40 + m)) then
      c.length * ‖Fin.append p k i‖ else 0) = ∑ i, c.length * ‖k i‖ := by
  rw [Fin.sum_univ_add]
  simp only [low_not_head, not_false_eq_true, ite_true, Fin.append_right]
  simp

/-- On an ordered high mark the original selector has exactly the low edge,
low total, occupation count and full physical momentum conditions. -/
theorem multiplier_append_iff_of_highSupport (hj : 2 ≤ j) {p : Forty} (hp : highSupport c j p)
    (k : Shell m) (a : Spins m) :
    multiplier c j (Fin.append p k) (Fin.append (fun _ => sc) a) ↔
      (∀ i, c.length * ‖k i‖ < 1) ∧ (∑ i, c.length * ‖k i‖) ≤ 1 ∧
      m ≤ j ^ 2 ∧ ‖(freeTotal c.hbar (Fin.append p k)).2‖ ≤ c.mass := by
  let head : Fin 40 ↪ Fin (40 + m) := Fin.castAddEmb m
  constructor
  · rintro ⟨b, hb, _, hLow, hSum, hCount, hMom⟩
    have he : b = head := by
      apply Function.Embedding.ext
      intro i
      have hm : head i ∈ Set.range b := by
        by_contra h
        have hbnd := hLow (head i) h
        change c.length * ‖Fin.append p k (Fin.castAdd m i)‖ < 1 at hbnd
        rw [Fin.append_left] at hbnd
        exact (not_lt_of_ge (labelRadius_high hj (hp i)).le) hbnd
      obtain ⟨l, hl⟩ := hm
      have hBand := hb l
      change |c.length * ‖Fin.append p k (b l)‖ - bandSlot j l| < _ at hBand
      rw [hl] at hBand
      change |c.length * ‖Fin.append p k (Fin.castAdd m i)‖ - bandSlot j l| < _ at hBand
      rw [Fin.append_left] at hBand
      have hli := labelRadius_unique hj hBand (hp i)
      rwa [hli] at hl
    subst b
    refine ⟨fun i => ?_, ?_, by omega, hMom⟩
    · simpa only [Fin.append_right] using hLow (Fin.natAdd 40 i) (low_not_head i)
    · simpa only [head, selector_sum_append] using hSum
  · rintro ⟨hLow, hSum, hCount, hMom⟩
    refine ⟨head, ?_, ?_, ?_, ?_, by omega, hMom⟩
    · intro i
      simpa only [Function.comp_apply, head, Fin.coe_castAddEmb, Fin.append_left] using hp i
    · intro i
      exact Fin.append_left _ _ i
    · refine Fin.addCases (fun i hi => (hi ⟨i, rfl⟩).elim) (fun i _ => ?_)
      simpa only [Fin.append_right] using hLow i
    · simpa only [head, selector_sum_append] using hSum

private theorem multiplier_of_perm {n : ℕ} {p : Shell n} {a : Spins n}
    (σ : Equiv.Perm (Fin n)) (h : multiplier c j (p ∘ σ) (a ∘ σ)) :
    multiplier c j p a := by
  obtain ⟨b, hb, hs, hl, hsum, hc, hm⟩ := h
  let e := b.trans σ.toEmbedding
  have hRange (i : Fin n) : σ i ∈ Set.range e ↔ i ∈ Set.range b := by
    constructor
    · rintro ⟨l, hl⟩
      exact ⟨l, σ.injective hl⟩
    · rintro ⟨l, rfl⟩
      exact ⟨l, rfl⟩
  refine ⟨e, hb, hs, ?_, ?_, hc, ?_⟩
  · intro i hi
    have hn : σ.symm i ∉ Set.range b := by
      intro h
      exact hi (by simpa only [Equiv.apply_symm_apply] using (hRange _).2 h)
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hl _ hn
  · rw [← Equiv.sum_comp σ (fun i => if i ∉ Set.range e then c.length * ‖p i‖ else 0)]
    simpa only [hRange, Function.comp_apply] using hsum
  · have he : (freeTotal c.hbar (p ∘ σ)).2 = (freeTotal c.hbar p).2 := by
      simp only [QG.Boson.freeTotal_space, Function.comp_apply]
      exact Equiv.sum_comp σ (fun i => c.hbar • p i)
    rwa [he] at hm

private def appendShellEquiv (r s : ℕ) : (Shell r × Shell s) ≃ᵐ Shell (r + s) where
  toEquiv := Fin.appendEquiv r s
  measurable_toFun := (Scattering.fin_append_volume_preserving (V := Space3) r s).measurable
  measurable_invFun := by
    change Measurable (fun k : Shell (r + s) =>
      (fun i => k (Fin.castAdd s i), fun i => k (Fin.natAdd r i)))
    exact (Measurable.of_eval fun i => measurable_pi_apply (Fin.castAdd s i)).prodMk
      (Measurable.of_eval fun i => measurable_pi_apply (Fin.natAdd r i))

private theorem appendShell_preserving (r s : ℕ) : MeasurePreserving (appendShellEquiv r s) :=
  Scattering.fin_append_volume_preserving r s

private theorem addSlot_ordered {r s : ℕ} {f : Sector r} {g : Sector s}
    (hf : ScalarModel.Ordered f) (hg : ScalarModel.Ordered g) : ScalarModel.Ordered (addSlot f g) := by
  let e := appendShellEquiv r s
  have hpres : MeasurePreserving e.symm := (appendShell_preserving r s).symm e
  constructor
  · intro a
    let f₁ (p : Shell r) := f p (a ∘ Fin.castAdd s)
    let g₁ (k : Shell s) := g k (a ∘ Fin.natAdd r)
    have hf₁ : MemLp f₁ 2 volume := hf.1 _
    have hg₁ : MemLp g₁ 2 volume := hg.1 _
    have hp : MemLp (fun z : Shell r × Shell s => f₁ z.1 * g₁ z.2) 2 volume := by
      apply (memLp_two_iff_integrable_sq_norm (hf₁.aestronglyMeasurable.comp_fst.mul
        hg₁.aestronglyMeasurable.comp_snd)).2
      change Integrable (fun z : Shell r × Shell s => ‖f₁ z.1 * g₁ z.2‖ ^ 2)
        ((volume : Measure (Shell r)).prod volume)
      simp only [norm_mul, mul_pow]
      exact (hf₁.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).mul_prod
        (hg₁.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
    exact hp.comp_measurePreserving hpres
  · have hl := (Measure.quasiMeasurePreserving_fst.comp hpres.quasiMeasurePreserving).ae hf.2
    have hr := (Measure.quasiMeasurePreserving_snd.comp hpres.quasiMeasurePreserving).ae hg.2
    filter_upwards [hl, hr] with k hk hl a i
    cases i using Fin.addCases with
    | left i =>
      have hno : Fin.castAdd s i ∉ Set.range (Fin.natAdd r : Fin s → Fin (r + s)) := by
        rintro ⟨l, h⟩
        have hval : r + l.val = i.val := congrArg Fin.val h
        omega
      have h := QG.Boson.screen_smul (g (k ∘ Fin.natAdd r) (a ∘ Fin.natAdd r))
        (hk (a ∘ Fin.castAdd s) i)
      convert h using 1 <;> try rfl
      funext b
      change f (k ∘ Fin.castAdd s) (Function.update a (Fin.castAdd s i) b ∘ Fin.castAdd s) *
          g (k ∘ Fin.natAdd r) (Function.update a (Fin.castAdd s i) b ∘ Fin.natAdd r) = _
      rw [Function.update_comp_eq_of_injective _ (Fin.castAdd_injective r s),
        Function.update_comp_eq_of_notMem_range _ _ hno]
      exact mul_comm _ _
    | right i =>
      have hno : Fin.natAdd r i ∉ Set.range (Fin.castAdd s : Fin r → Fin (r + s)) := by
        rintro ⟨l, h⟩
        have hval : l.val = r + i.val := congrArg Fin.val h
        omega
      have h := QG.Boson.screen_smul (f (k ∘ Fin.castAdd s) (a ∘ Fin.castAdd s))
        (hl (a ∘ Fin.natAdd r) i)
      convert h using 1 <;> try rfl
      funext b
      change f (k ∘ Fin.castAdd s) (Function.update a (Fin.natAdd r i) b ∘ Fin.castAdd s) *
          g (k ∘ Fin.natAdd r) (Function.update a (Fin.natAdd r i) b ∘ Fin.natAdd r) = _
      rw [Function.update_comp_eq_of_injective _ (Fin.natAdd_injective s r),
        Function.update_comp_eq_of_notMem_range _ _ hno]
      rfl

/-- The forty-packet insertion obeys sector square integrability, Bose symmetry and the
individual screen laws on the original Fock representation. -/
theorem packetInsertionSector_valid (E : Envelopes)
    (hAmp : ∀ i, Amplitude (packetAmp c E j i)) {u : Sector m} (hu : SymmetricSector u) :
    SymmetricSector (packetInsertionSector c E j u) := by
  have hOrdered : ScalarModel.Ordered (orderedPacketInsertion c E j u) :=
    addSlot_ordered ⟨QG.Boson.product_mem hAmp, QG.Boson.product_screen hAmp⟩ ⟨hu.1, hu.2.2⟩
  have hs := Scattering.ordered_symmetrize hOrdered
  let z : ℂ := insertionFactor m
  refine ⟨fun a => ?_, fun π => ?_, ?_⟩
  · exact (hs.1 a).const_smul z
  · filter_upwards [hs.2.1 π] with k hk a
    simp only [packetInsertionSector, Pi.smul_apply, hk]
  · filter_upwards [hs.2.2] with k hk a l
    exact QG.Boson.screen_smul z (hk a l)

/-- Support needed from an input sector for exact insertion without losing any of the
original selector's restrictions. The last condition tests the full physical momentum. -/
def PacketInsertionLowSupport (c : Constants) (E : Envelopes) (j : ℕ) (u : Sector m) : Prop :=
  ∀ᵐ k : Shell m ∂volume, ∀ a, u k a ≠ 0 →
    (∀ i, c.length * ‖k i‖ < 1) ∧ (∑ i, c.length * ‖k i‖) ≤ 1 ∧ m ≤ j ^ 2 ∧
    ∀ p : Forty, (∏ i, packetAmp c E j i (p i) sc) ≠ 0 →
      ‖(freeTotal c.hbar (Fin.append p k)).2‖ ≤ c.mass

private theorem orderedPacketInsertion_supported (E : Envelopes) (hj : 2 ≤ j)
    (hPacket : ∀ i, ∀ p ∈ tsupport (packetAmp c E j i),
      |c.length * ‖p‖ - bandSlot j i| < (j : ℝ) ^ (-3 : ℤ))
    {u : Sector m} (hu : PacketInsertionLowSupport c E j u) :
    ∀ᵐ q : Shell (40 + m) ∂volume, ∀ a,
      orderedPacketInsertion c E j u q a ≠ 0 → multiplier c j q a := by
  let e := appendShellEquiv 40 m
  have hAppend : ∀ᵐ z : Forty × Shell m ∂volume, ∀ a : Spins (40 + m),
      orderedPacketInsertion c E j u (e z) a ≠ 0 → multiplier c j (e z) a := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hu] with z hz a h
    have hProd : (∏ i, packetAmp c E j i (z.1 i) (a (Fin.castAdd m i))) *
        u z.2 (a ∘ Fin.natAdd 40) ≠ 0 := by
      simpa only [e, appendShellEquiv, Fin.appendEquiv, MeasurableEquiv.coe_mk,
        Equiv.coe_fn_mk, orderedPacketInsertion, addSlot, productLabel, Fin.append_left,
        Fin.append_right, Function.comp_def] using h
    have hLeg (i : Fin 40) := packetAmp_marked E hPacket
      (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hProd).1 i (Finset.mem_univ i))
    have hHigh : highSupport c j z.1 := fun i => (hLeg i).1
    have hScalar (i : Fin 40) : a (Fin.castAdd m i) = sc := (hLeg i).2
    have ha : Fin.append (fun _ : Fin 40 => sc) (a ∘ Fin.natAdd 40) = a := by
      funext i
      cases i using Fin.addCases with
      | left i => simpa only [Fin.append_left] using (hScalar i).symm
      | right i => simp only [Fin.append_right, Function.comp_apply]
    have hScalarProd : (∏ i, packetAmp c E j i (z.1 i) sc) ≠ 0 := by
      simpa only [hScalar] using (mul_ne_zero_iff.mp hProd).1
    obtain ⟨hLow, hSum, hCount, hMomentum⟩ := hz _ ((mul_ne_zero_iff.mp hProd).2)
    rw [← ha]
    exact (multiplier_append_iff_of_highSupport hj hHigh _ _).2
      ⟨hLow, hSum, hCount, hMomentum _ hScalarProd⟩
  simpa only [MeasurableEquiv.apply_symm_apply] using
    ((appendShell_preserving 40 m).symm e).quasiMeasurePreserving.ae hAppend

/-- The symmetrized insertion retains the literal selector, including the joint momentum
cut, in every permutation of the labelled shell. -/
theorem packetInsertionSector_supported (E : Envelopes) (hj : 2 ≤ j)
    (hPacket : ∀ i, ∀ p ∈ tsupport (packetAmp c E j i),
      |c.length * ‖p‖ - bandSlot j i| < (j : ℝ) ^ (-3 : ℤ))
    {u : Sector m} (hu : PacketInsertionLowSupport c E j u) :
    ∀ᵐ q : Shell (40 + m) ∂volume, ∀ a,
      packetInsertionSector c E j u q a ≠ 0 → multiplier c j q a := by
  have hOrdered := orderedPacketInsertion_supported E hj hPacket hu
  filter_upwards [ae_all_iff.mpr fun σ : Equiv.Perm (Fin (40 + m)) =>
    (QG.Boson.shell_perm_preserving σ).quasiMeasurePreserving.ae hOrdered] with q hq a hn
  by_contra hm
  have hz (σ : Equiv.Perm (Fin (40 + m))) :
      orderedPacketInsertion c E j u (q ∘ σ) (a ∘ σ) = 0 := by
    by_contra h
    exact hm (multiplier_of_perm σ (hq σ _ h))
  exact hn (by simp [packetInsertionSector, symmetrize, hz])

variable {x : Realized c}

private def packetInsertionWaves (E : Envelopes) (j : ℕ) (u : x.H.E) (n : ℕ) : Sector n :=
  if h : 40 ≤ n ∧ n ≤ j ^ 2 + 40 then
    (Nat.add_sub_of_le h.1) ▸
      packetInsertionSector c E j (x.F.wave (n - 40) u)
  else 0

private theorem packetInsertionWaves_add (E : Envelopes) (u : x.H.E) (hm : m ≤ j ^ 2) :
    packetInsertionWaves E j u (40 + m) = packetInsertionSector c E j (x.F.wave m u) := by
  have h : 40 ≤ 40 + m ∧ 40 + m ≤ j ^ 2 + 40 := by omega
  rw [packetInsertionWaves, dite_eq_left h]
  let W (l : ℕ) : Sector (40 + l) := packetInsertionSector c E j (x.F.wave l u)
  have transport (l : ℕ) (hl : l = m) (he : 40 + l = 40 + m) : he ▸ W l = W m := by
    subst l
    rfl
  exact transport _ (Nat.add_sub_cancel_left 40 m) _

private theorem packetInsertionWaves_add_zero (E : Envelopes) (u : x.H.E) (hm : j ^ 2 < m) :
    packetInsertionWaves E j u (40 + m) = 0 := by
  have h : ¬ (40 ≤ 40 + m ∧ 40 + m ≤ j ^ 2 + 40) := by omega
  rw [packetInsertionWaves, dite_eq_right h]

private theorem packetInsertionWaves_valid (E : Envelopes) (u : x.H.E)
    (hAmp : ∀ i, Amplitude (packetAmp c E j i)) (n : ℕ) :
    SymmetricSector (packetInsertionWaves E j u n) := by
  by_cases hn : 40 ≤ n ∧ n ≤ j ^ 2 + 40
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn.1
    rw [packetInsertionWaves_add E u (by omega)]
    exact packetInsertionSector_valid E hAmp (x.F.valid m u)
  · rw [packetInsertionWaves, dite_eq_right hn]
    exact ⟨fun _ => MemLp.zero', fun _ => ae_of_all _ fun _ _ => rfl,
      ae_of_all _ fun k _ i => QG.Boson.screen_zero (k i)⟩

private theorem packetInsertionWaves_supported (E : Envelopes) (u : x.H.E) (hj : 2 ≤ j)
    (hPacket : ∀ i, ∀ p ∈ tsupport (packetAmp c E j i),
      |c.length * ‖p‖ - bandSlot j i| < (j : ℝ) ^ (-3 : ℤ))
    (hLow : ∀ m, PacketInsertionLowSupport c E j (x.F.wave m u)) (n : ℕ) :
    ∀ᵐ k : Shell n ∂volume, ∀ a, packetInsertionWaves E j u n k a ≠ 0 → multiplier c j k a := by
  by_cases hn : 40 ≤ n ∧ n ≤ j ^ 2 + 40
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn.1
    rw [packetInsertionWaves_add E u (by omega)]
    exact packetInsertionSector_supported E hj hPacket (hLow m)
  · rw [packetInsertionWaves, dite_eq_right hn]
    exact ae_of_all _ fun _ _ h => (h rfl).elim

/-- The actual Fock carrier contains the forty-packet insertion of a supplied low column
whose nonzero sectors obey the physical support bounds. It is fixed by the original
selector, and its marked extraction is exactly the low column times the forty packets. -/
theorem exists_selectedPacketInsertion (D : Labels x j) (E : Envelopes) (u : x.H.E)
    (hj : 2 ≤ j) (hAmp : ∀ i, Amplitude (packetAmp c E j i))
    (hPacket : ∀ i, ∀ p ∈ tsupport (packetAmp c E j i),
      |c.length * ‖p‖ - bandSlot j i| < (j : ℝ) ^ (-3 : ℤ))
    (hLow : ∀ m, PacketInsertionLowSupport c E j (x.F.wave m u)) :
    ∃ v : x.H.E, D.U v = v ∧
      ∀ m, ∀ᵐ p : Forty ∂volume, splitHigh x j (D.U v) p m =ᵐ[volume]
        (∏ i, packetAmp c E j i (p i) sc) • x.F.wave m u := by
  have hsum : Summable (fun n => (sectorInner (packetInsertionWaves E j u n)
      (packetInsertionWaves E j u n)).re) := by
    apply summable_of_ne_finset_zero (s := Finset.range (j ^ 2 + 41))
    intro n hn
    have hb : ¬ (40 ≤ n ∧ n ≤ j ^ 2 + 40) := by simp only [Finset.mem_range] at hn; omega
    rw [packetInsertionWaves, dite_eq_right hb]
    simp [sectorInner]
  obtain ⟨v, hv⟩ := x.F.full (packetInsertionWaves E j u) (packetInsertionWaves_valid E u hAmp) hsum
  let F : QG.Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have hSelect : D.U v = v := by
    apply F.ext
    intro n
    filter_upwards [D.selects n v, hv n, packetInsertionWaves_supported E u hj hPacket hLow n]
      with k hS hw hs
    change x.F.wave n (D.U v) k = x.F.wave n v k
    funext a
    rw [hS a]
    by_cases hm : multiplier c j k a
    · rw [ite_eq_left hm]
    · have hz : packetInsertionWaves E j u n k a = 0 := by
        by_contra hz
        exact hm (hs a hz)
      rw [ite_eq_right hm, hw, hz]
  refine ⟨v, hSelect, fun m => ?_⟩
  rw [hSelect]
  have hRead : ∀ᵐ p : Forty ∂volume, ∀ᵐ k : Shell m ∂volume,
      x.F.wave (40 + m) v (Fin.append p k) = packetInsertionWaves E j u (40 + m) (Fin.append p k) :=
    Measure.ae_ae_of_ae_prod ((appendShell_preserving 40 m).quasiMeasurePreserving.ae (hv (40 + m)))
  have hMarkedSupport : ∀ᵐ p : Forty ∂volume, ∀ᵐ k : Shell m ∂volume, ∀ a,
      packetInsertionWaves E j u (40 + m) (Fin.append p k) a ≠ 0 →
      multiplier c j (Fin.append p k) a :=
    Measure.ae_ae_of_ae_prod ((appendShell_preserving 40 m).quasiMeasurePreserving.ae
      (packetInsertionWaves_supported E u hj hPacket hLow (40 + m)))
  filter_upwards [hRead, hMarkedSupport] with p hpRead hpSupport
  by_cases hp : highSupport c j p
  · filter_upwards [hpRead, hpSupport, hLow m,
      packetInsertionSector_marked E hj hPacket (x.F.valid m u) p hp] with k hw hs hu hm
    funext a
    simp only [splitHigh, hp, ite_true, Pi.smul_apply, smul_eq_mul, hw]
    by_cases hCount : m ≤ j ^ 2
    · rw [packetInsertionWaves_add E u hCount]
      by_cases hEdge : ∀ i, c.length * ‖k i‖ < 1
      · exact hm hEdge a
      · have hz : x.F.wave m u k a = 0 := by
          by_contra hz
          exact hEdge (hu a hz).1
        rw [hz, mul_zero]
        by_contra hz'
        have hNZ : packetInsertionSector c E j (x.F.wave m u) (Fin.append p k)
            (Fin.append (fun _ => sc) a) ≠ 0 := by
          intro hz
          exact hz' (by rw [hz, mul_zero])
        have hM := hs (Fin.append (fun _ => sc) a) (by
          rwa [packetInsertionWaves_add E u hCount])
        exact hEdge ((multiplier_append_iff_of_highSupport hj hp k a).1 hM).1
    · rw [packetInsertionWaves_add_zero E u (lt_of_not_ge hCount), Pi.zero_apply, Pi.zero_apply, mul_zero]
      have hz : x.F.wave m u k a = 0 := by
        by_contra hz
        exact hCount (hu a hz).2.2.1
      rw [hz, mul_zero]
  · have hz : (∏ i, packetAmp c E j i (p i) sc) = 0 := by
      by_contra hn
      exact hp fun i => (packetAmp_marked E hPacket
        (Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ i))).1
    exact ae_of_all _ fun k => funext fun a => by simp [splitHigh, hp, hz]

end QG.Scalar.Laboratory
