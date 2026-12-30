import QG.Scalar.Scattering.SoftLimits.Packets.SharedLeg

/-! Conserving cut identities for finite time-ordered products on hard supports. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel

variable {V E : Type*} [Fintype V] [LinearOrder V] [Fintype E] {r s : ℕ}

def diagramExternalCut (owner : PairIndex r s → V) (S : Finset V) :
    Finset (PairIndex r s) :=
  Finset.univ.filter fun l => owner l ∈ S

omit [Fintype V] in
private theorem sum_at_cut {I B : Type*} [Fintype I] [AddCommMonoid B] (owner : I → V)
    (S : Finset V) (k : I → B) :
    (∑ v ∈ S, ∑ i ∈ Finset.univ.filter (fun i => owner i = v), k i) =
      ∑ i, if owner i ∈ S then k i else 0 := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : owner i ∈ S
  · rw [ite_eq_left hi, Finset.sum_eq_single_of_mem (owner i) hi]
    · simp
    · intro v _ hv
      rw [ite_eq_right (Ne.symm hv)]
  · rw [ite_eq_right hi, Finset.sum_eq_zero]
    intro v hv
    exact ite_eq_right fun (he : owner i = v) => hi (he.symm ▸ hv)

omit [Fintype V] in
private theorem external_momentum_cut (owner : PairIndex r s → V) (src dst : E → V)
    (k : PairIndex r s → Four) (ℓ : E → Four)
    (hconserve : ∀ v,
      (∑ i ∈ Finset.univ.filter (fun i => owner i = v), k i) +
      (∑ e ∈ Finset.univ.filter (fun e => dst e = v), ℓ e) =
      ∑ e ∈ Finset.univ.filter (fun e => src e = v), ℓ e)
    (S : Finset V) :
    (∑ i ∈ diagramExternalCut owner S, k i) =
      ∑ e, ((if src e ∈ S then ℓ e else 0) - (if dst e ∈ S then ℓ e else 0)) := by
  have hs := Finset.sum_congr (s₁ := S) rfl (fun v _ => hconserve v)
  rw [Finset.sum_add_distrib, sum_at_cut, sum_at_cut, sum_at_cut] at hs
  unfold diagramExternalCut
  rw [Finset.sum_filter, Finset.sum_sub_distrib]
  exact eq_sub_of_add_eq hs

private theorem externalCut_mem_internal
    (owner : PairIndex r s → V) (S : Finset V)
    (hS : 2 ≤ (diagramExternalCut owner S).card) (hSc : 2 ≤ (diagramExternalCut owner Sᶜ).card) :
    diagramExternalCut owner S ∈ internal (PairIndex r s) := by
  have hcompl : diagramExternalCut owner Sᶜ = (diagramExternalCut owner S)ᶜ := by
    ext a
    simp [diagramExternalCut]
  rw [hcompl, Finset.card_compl] at hSc
  simp only [internal, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
  exact ⟨hS, by omega⟩

private theorem hard_external_cut_not_null
    {P : Set (Shell r)} {Q : Set (Shell s)} (h : Hard P Q)
    {p : Shell r} {q : Shell s} (hp : p ∈ P) (hq : q ∈ Q)
    (hsum : ∑ a, signedLegs p q a = 0)
    {B : Finset (PairIndex r s)} (hB : B ∈ internal (PairIndex r s)) :
    minkowski (∑ i ∈ B, signedLegs p q i) (∑ i ∈ B, signedLegs p q i) ≠ 0 := by
  obtain ⟨_, _, δ, hδ, _, _, hguard⟩ := h
  intro he
  have hn := hguard p hp q hq hsum B hB
  rw [squareMass, he, abs_zero] at hn
  exact hδ.not_ge hn

omit [Fintype V] in
private theorem externalCut_large_of_no_incoming
    (owner : PairIndex r s → V) (src dst : E → V) (horder : ∀ e, src e < dst e)
    (hin : ∀ v, 2 ≤
      (Finset.univ.filter (fun i : Fin r => owner (.inl i) = v)).card +
      (Finset.univ.filter (fun e => dst e = v)).card)
    (S : Finset V) (hS : S.Nonempty) (hclosed : ∀ e, dst e ∈ S → src e ∈ S) :
    2 ≤ (diagramExternalCut owner S).card := by
  let m := S.min' hS
  have hm : m ∈ S := Finset.min'_mem _ _
  have hno : (Finset.univ.filter (fun e => dst e = m)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    have he' := (Finset.mem_filter.mp he).2
    have hsrc : src e ∈ S := hclosed e (he'.symm ▸ hm)
    have hle : m ≤ src e := Finset.min'_le _ _ hsrc
    exact (horder e).not_ge (he'.symm ▸ hle)
  have hmin := hin m
  rw [hno, Finset.card_empty, add_zero] at hmin
  refine hmin.trans (Finset.card_le_card_of_injOn (fun i => Sum.inl i) ?_ ?_)
  · intro i hi
    have he := (Finset.mem_filter.mp hi).2
    simp [diagramExternalCut, he, hm]
  · intro i _ j _ he
    exact Sum.inl.inj he

omit [Fintype V] in
private theorem externalCut_large_of_no_outgoing
    (owner : PairIndex r s → V) (src dst : E → V) (horder : ∀ e, src e < dst e)
    (hout : ∀ v, 2 ≤
      (Finset.univ.filter (fun i : Fin s => owner (.inr i) = v)).card +
      (Finset.univ.filter (fun e => src e = v)).card)
    (S : Finset V) (hS : S.Nonempty) (hclosed : ∀ e, src e ∈ S → dst e ∈ S) :
    2 ≤ (diagramExternalCut owner S).card := by
  let m := S.max' hS
  have hm : m ∈ S := Finset.max'_mem _ _
  have hno : (Finset.univ.filter (fun e => src e = m)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    have he' := (Finset.mem_filter.mp he).2
    have hdst : dst e ∈ S := hclosed e (he'.symm ▸ hm)
    have hle : dst e ≤ m := Finset.le_max' _ _ hdst
    exact (horder e).not_ge (he'.symm ▸ hle)
  have hmax := hout m
  rw [hno, Finset.card_empty, add_zero] at hmax
  refine hmax.trans (Finset.card_le_card_of_injOn (fun i => Sum.inr i) ?_ ?_)
  · intro i hi
    have he := (Finset.mem_filter.mp hi).2
    simp [diagramExternalCut, he, hm]
  · intro i _ j _ he
    exact Sum.inr.inj he

/-- On the frozen hard supports, an internally disconnected ordered product
cannot satisfy all its vertex conservation laws. The first vertex in each
closed component already has two incoming external legs. -/
theorem hard_ordered_product_not_disconnected
    {P : Set (Shell r)} {Q : Set (Shell s)} (h : Hard P Q)
    {p : Shell r} {q : Shell s} (hp : p ∈ P) (hq : q ∈ Q)
    (hsum : ∑ a, signedLegs p q a = 0)
    (owner : PairIndex r s → V) (src dst : E → V) (ℓ : E → Four)
    (horder : ∀ e, src e < dst e)
    (hin : ∀ v, 2 ≤
      (Finset.univ.filter (fun i : Fin r => owner (.inl i) = v)).card +
      (Finset.univ.filter (fun e => dst e = v)).card)
    (hconserve : ∀ v,
      (∑ i ∈ Finset.univ.filter (fun i => owner i = v), signedLegs p q i) +
      (∑ e ∈ Finset.univ.filter (fun e => dst e = v), ℓ e) =
      ∑ e ∈ Finset.univ.filter (fun e => src e = v), ℓ e)
    (S : Finset V) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    ¬ ∀ e, src e ∈ S ↔ dst e ∈ S := by
  intro hclosed
  have hclosed' (e : E) : src e ∈ Sᶜ ↔ dst e ∈ Sᶜ := by
    simpa only [Finset.mem_compl] using not_congr (hclosed e)
  have hB := externalCut_mem_internal owner S
    (externalCut_large_of_no_incoming owner src dst horder hin S hS (fun e => (hclosed e).mpr))
    (externalCut_large_of_no_incoming owner src dst horder hin Sᶜ hSc (fun e => (hclosed' e).mpr))
  have hzero : (∑ i ∈ diagramExternalCut owner S, signedLegs p q i) = 0 := by
    rw [external_momentum_cut owner src dst (signedLegs p q) ℓ hconserve]
    exact Finset.sum_eq_zero fun e _ => by simp [hclosed e]
  exact (hard_external_cut_not_null h hp hq hsum hB) (by simp [hzero, minkowski])

/-- A single crossing internal line on a hard external cut cannot carry
a null four-momentum. The conserved cut sum equals that line up to sign. -/
theorem hard_ordered_product_not_null_bridge
    {P : Set (Shell r)} {Q : Set (Shell s)} (h : Hard P Q)
    {p : Shell r} {q : Shell s} (hp : p ∈ P) (hq : q ∈ Q)
    (hsum : ∑ a, signedLegs p q a = 0)
    (owner : PairIndex r s → V) (src dst : E → V) (ℓ : E → Four)
    (hconserve : ∀ v,
      (∑ i ∈ Finset.univ.filter (fun i => owner i = v), signedLegs p q i) +
      (∑ e ∈ Finset.univ.filter (fun e => dst e = v), ℓ e) =
      ∑ e ∈ Finset.univ.filter (fun e => src e = v), ℓ e)
    (S : Finset V) (hS : 2 ≤ (diagramExternalCut owner S).card)
    (hSc : 2 ≤ (diagramExternalCut owner Sᶜ).card) (e : E)
    (hother : ∀ e' ≠ e, src e' ∈ S ↔ dst e' ∈ S)
    (hℓ : minkowski (ℓ e) (ℓ e) = 0) : False := by
  apply hard_external_cut_not_null h hp hq hsum (externalCut_mem_internal owner S hS hSc)
  rw [external_momentum_cut owner src dst (signedLegs p q) ℓ hconserve, Finset.sum_eq_single_of_mem e (Finset.mem_univ e)]
  · by_cases hs : src e ∈ S <;> by_cases hd : dst e ∈ S
    · simp [hs, hd, minkowski]
    · simpa only [hs, hd, ite_true, ite_false, sub_zero] using hℓ
    · simp only [hs, hd, ite_false, ite_true, zero_sub]
      simpa [minkowski] using hℓ
    · simp [hs, hd, minkowski]
  · intro e' _ he'
    simp [hother e' he']

def crossingLines (src dst : E → V) (S : Finset V) : Finset E :=
  Finset.univ.filter fun e => ¬ (src e ∈ S ↔ dst e ∈ S)

/-- Every nontrivial cut of a conserving ordered product on hard supports
has at least two internal lines. This includes cuts across disconnected
components and cuts that cross only one null line. -/
theorem hard_ordered_product_cut_min_crossings
    {P : Set (Shell r)} {Q : Set (Shell s)} (h : Hard P Q)
    {p : Shell r} {q : Shell s} (hp : p ∈ P) (hq : q ∈ Q)
    (hsum : ∑ a, signedLegs p q a = 0)
    (owner : PairIndex r s → V) (src dst : E → V) (ℓ : E → Four)
    (horder : ∀ e, src e < dst e)
    (hin : ∀ v, 2 ≤
      (Finset.univ.filter (fun i : Fin r => owner (.inl i) = v)).card +
      (Finset.univ.filter (fun e => dst e = v)).card)
    (hout : ∀ v, 2 ≤
      (Finset.univ.filter (fun i : Fin s => owner (.inr i) = v)).card +
      (Finset.univ.filter (fun e => src e = v)).card)
    (hconserve : ∀ v,
      (∑ i ∈ Finset.univ.filter (fun i => owner i = v), signedLegs p q i) +
      (∑ e ∈ Finset.univ.filter (fun e => dst e = v), ℓ e) =
      ∑ e ∈ Finset.univ.filter (fun e => src e = v), ℓ e)
    (hnull : ∀ e, minkowski (ℓ e) (ℓ e) = 0)
    (S : Finset V) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    2 ≤ (crossingLines src dst S).card := by
  by_contra hless
  let C := crossingLines src dst S
  have hC (e : E) : e ∈ C ↔ ¬ (src e ∈ S ↔ dst e ∈ S) := by
    simp [C, crossingLines]
  have hc : C.card = 0 ∨ C.card = 1 := by
    change ¬ 2 ≤ C.card at hless
    omega
  rcases hc with hc | hc
  · have hz : C = ∅ := Finset.card_eq_zero.mp hc
    apply hard_ordered_product_not_disconnected h hp hq hsum owner src dst ℓ horder hin hconserve S hS hSc
    intro e
    by_contra hneg
    have hm := (hC e).2 hneg
    rw [hz] at hm
    exact Finset.notMem_empty _ hm
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hc
  have hcross := (hC e).1 (he.symm ▸ Finset.mem_singleton_self e)
  have hother (e' : E) (he' : e' ≠ e) : src e' ∈ S ↔ dst e' ∈ S := by
    by_contra hneg
    exact he' (Finset.mem_singleton.mp (he ▸ (hC e').2 hneg))
  have hcards : 2 ≤ (diagramExternalCut owner S).card ∧ 2 ≤ (diagramExternalCut owner Sᶜ).card := by
    by_cases hs : src e ∈ S
    · have hd : dst e ∉ S := by simpa only [hs, true_iff] using hcross
      have hinc (e' : E) (hd' : dst e' ∈ S) : src e' ∈ S := by
        by_cases he' : e' = e
        · exact (hd (he' ▸ hd')).elim
        · exact (hother e' he').mpr hd'
      refine ⟨externalCut_large_of_no_incoming owner src dst horder hin S hS hinc,
        externalCut_large_of_no_outgoing owner src dst horder hout Sᶜ hSc ?_⟩
      simpa only [Finset.mem_compl] using fun e' => mt (hinc e')
    · have hd : dst e ∈ S := by simpa only [hs, false_iff, not_not] using hcross
      have houtS (e' : E) (hs' : src e' ∈ S) : dst e' ∈ S := by
        by_cases he' : e' = e
        · exact (hs (he' ▸ hs')).elim
        · exact (hother e' he').mp hs'
      refine ⟨externalCut_large_of_no_outgoing owner src dst horder hout S hS houtS,
        externalCut_large_of_no_incoming owner src dst horder hin Sᶜ hSc ?_⟩
      simpa only [Finset.mem_compl] using fun e' => mt (houtS e')
  exact hard_ordered_product_not_null_bridge h hp hq hsum owner src dst ℓ hconserve S
    hcards.1 hcards.2 e hother (hnull e)

private def incidentLines (src dst : E → V) (v : V) : Finset E :=
  Finset.univ.filter fun e => src e = v ∨ dst e = v

omit [Fintype V] in
private theorem crossingLines_singleton (src dst : E → V) (horder : ∀ e, src e < dst e)
    (v : V) : crossingLines src dst {v} = incidentLines src dst v := by
  ext e
  simp only [crossingLines, incidentLines, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  by_cases hs : src e = v <;> by_cases hd : dst e = v <;> simp_all
  exact (horder e).ne (hs.trans hd.symm)

private theorem sum_incidentLines_card (src dst : E → V) (horder : ∀ e, src e < dst e) :
    (∑ v, (incidentLines src dst v).card) = 2 * Fintype.card E := by
  simp only [incidentLines, Finset.card_filter]
  rw [Finset.sum_comm]
  have hcard (e : E) : (∑ v, if src e = v ∨ dst e = v then (1 : ℕ) else 0) = 2 := by
    rw [← Finset.card_filter]
    have he : Finset.univ.filter (fun v => src e = v ∨ dst e = v) = {src e, dst e} := by
      ext v
      simp [eq_comm]
    rw [he, Finset.card_pair (horder e).ne]
  simp only [hcard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, mul_comm]

/-- Every conserving product with two or more vertices on hard supports
has at least as many internal lines as vertices. -/
theorem hard_ordered_product_cycle_count
    {P : Set (Shell r)} {Q : Set (Shell s)} (h : Hard P Q)
    {p : Shell r} {q : Shell s} (hp : p ∈ P) (hq : q ∈ Q)
    (hsum : ∑ a, signedLegs p q a = 0)
    (owner : PairIndex r s → V) (src dst : E → V) (ℓ : E → Four)
    (horder : ∀ e, src e < dst e)
    (hin : ∀ v, 2 ≤
      (Finset.univ.filter (fun i : Fin r => owner (.inl i) = v)).card +
      (Finset.univ.filter (fun e => dst e = v)).card)
    (hout : ∀ v, 2 ≤
      (Finset.univ.filter (fun i : Fin s => owner (.inr i) = v)).card +
      (Finset.univ.filter (fun e => src e = v)).card)
    (hconserve : ∀ v,
      (∑ i ∈ Finset.univ.filter (fun i => owner i = v), signedLegs p q i) +
      (∑ e ∈ Finset.univ.filter (fun e => dst e = v), ℓ e) =
      ∑ e ∈ Finset.univ.filter (fun e => src e = v), ℓ e)
    (hnull : ∀ e, minkowski (ℓ e) (ℓ e) = 0) (hV : 2 ≤ Fintype.card V) :
    Fintype.card V ≤ Fintype.card E := by
  have hlocal (v : V) : 2 ≤ (incidentLines src dst v).card := by
    have hSc : ({v} : Finset V)ᶜ.Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl, Finset.card_singleton]
      omega
    rw [← crossingLines_singleton src dst horder]
    exact hard_ordered_product_cut_min_crossings h hp hq hsum owner src dst ℓ horder hin hout
      hconserve hnull {v} (Finset.singleton_nonempty v) hSc
  have hsum₂ : (∑ _ : V, (2 : ℕ)) ≤ ∑ v, (incidentLines src dst v).card :=
    Finset.sum_le_sum fun v _ => hlocal v
  rw [sum_incidentLines_card src dst horder] at hsum₂
  simpa [mul_comm] using hsum₂

omit [Fintype V] in
/-- The valence counts the external legs and both ends of internal lines. -/
def diagramValence (owner : PairIndex r s → V) (src dst : E → V) (v : V) : ℕ :=
  (Finset.univ.filter fun i => owner i = v).card + (incidentLines src dst v).card

/-- The sum of fixed-vertex powers is the external degree minus two,
plus twice the number of independent cycles for a connected diagram. -/
theorem diagram_exponent_identity (owner : PairIndex r s → V) (src dst : E → V)
    (horder : ∀ e, src e < dst e) :
    (∑ v, ((diagramValence owner src dst v : ℤ) - 2)) =
      (r : ℤ) + s + 2 * ((Fintype.card E : ℤ) - Fintype.card V) := by
  have hcount : (∑ v, (Finset.univ.filter (fun i => owner i = v)).card) = r+s := by
    have he := sum_at_cut owner Finset.univ (fun _ => (1 : ℕ))
    simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, Finset.mem_univ, ite_true,
      Finset.card_univ, Fintype.card_sum, Fintype.card_fin] using he
  have hval : (∑ v, diagramValence owner src dst v) = r + s + 2 * Fintype.card E := by
    simp only [diagramValence, Finset.sum_add_distrib, hcount, sum_incidentLines_card src dst horder]
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, hval]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  ring

/-- If the internal line count reaches the vertex count, the product of
the exact fixed-vertex powers reaches the error order. -/
theorem diagram_exponent_ge_external (owner : PairIndex r s → V) (src dst : E → V)
    (horder : ∀ e, src e < dst e) (hcycle : Fintype.card V ≤ Fintype.card E) :
    (r : ℤ) + s ≤ ∑ v, ((diagramValence owner src dst v : ℤ) - 2) := by
  rw [diagram_exponent_identity owner src dst horder]
  have hh : (Fintype.card V : ℤ) ≤ Fintype.card E := by exact_mod_cast hcycle
  omega

end QG.Scalar.Scattering
