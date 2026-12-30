import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerContactEnergy
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAppend
import QG.Boson.Vacuum

/-! The outgoing crossing columns retain the ordinary word and the
entire spectator. The reserved port frequencies separate the word
from the partner packet and make the append map isometric. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Recognition
open scoped Classical InnerProductSpace ComplexConjugate Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic

open private partnerBodyColumn from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerBodySum
open private gridCoherentTotal from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerContactEnergy
open private center_mem_partnerPort encoded_mem_usedWords from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAppend

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
variable {s : IdleLaw.Setting} {d : Mesh s} {g : Gates F d}
variable {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
variable (Y : Walk x H g) (P : PartnerPorts.Data x H F d D)

private def partnerCoefficients (a : D.Index) : IdleLaw.Word →₀ ℂ :=
  (P.angle a.1).sum fun τ z =>
    if a.2.1 then
      (z * (Real.sqrt 6 : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin 3),
        Finsupp.single (P.layout.encode a.2 τ σ) (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ)
    else Finsupp.single (P.layout.encode a.2 τ 1) z

private theorem partnerCoefficients_support (a : D.Index) :
    (partnerCoefficients P a).support ⊆ P.usedWords := by
  intro w hw
  by_contra! hn
  apply (Finsupp.mem_support_iff.mp hw)
  unfold partnerCoefficients Finsupp.sum
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro τ hτ
  have hne (σ : Equiv.Perm (Fin 3)) : P.layout.encode a.2 τ σ ≠ w := by
    intro he
    exact hn (he ▸ encoded_mem_usedWords P a τ hτ σ)
  by_cases ha : a.2.1 = true
  · simp [ha, Finsupp.smul_apply, Finsupp.finsetSum_apply, hne]
  · simp [ha, hne]

private theorem partnerAppend_combination (a : D.Index) (ν : IdleLaw.Word) (v : Y.slot.rem.E) :
    PartnerWalk.append Y P a ν v =
      Finsupp.linearCombination ℂ (fun w => PartnerWalk.slotWord Y (ν + w) v)
        (partnerCoefficients P a) := by
  unfold PartnerWalk.append partnerCoefficients Finsupp.sum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro τ _
  by_cases ha : a.2.1 = true
  · simp only [ite_eq_left ha, map_smul, map_sum, Finsupp.linearCombination_single, smul_smul]
  · simp only [ite_eq_right ha, Finsupp.linearCombination_single]

private theorem ordinary_eq_zero {ν : IdleLaw.Word} (hν : PartnerWalk.disjointLines P ν)
    {i : Bin} (hi : i.2 ∈ P.lines) : ν i = 0 := by
  by_contra! h
  exact Set.disjoint_left.mp (hν i (Finsupp.mem_support_iff.mpr h) i.2 hi)
    (center_mem_partnerPort (d := d) i.2) (center_mem_partnerPort (d := d) i.2)

private theorem partner_eq_zero {w : IdleLaw.Word} (hw : w ∈ P.usedWords)
    {i : Bin} (hi : i.2 ∉ P.lines) : w i = 0 := by
  by_contra! h
  exact hi (P.usedLines w hw i (Finsupp.mem_support_iff.mpr h))

private theorem ordinary_partner_address {ν η p q : IdleLaw.Word}
    (hν : PartnerWalk.disjointLines P ν) (hη : PartnerWalk.disjointLines P η)
    (hp : p ∈ P.usedWords) (hq : q ∈ P.usedWords) :
    ν + p = η + q ↔ ν = η ∧ p = q := by
  constructor
  · intro h
    have he i := DFunLike.congr_fun h i
    simp only [Finsupp.add_apply] at he
    constructor
    · ext i
      by_cases hi : i.2 ∈ P.lines
      · rw [ordinary_eq_zero P hν hi, ordinary_eq_zero P hη hi]
      · simpa only [partner_eq_zero P hp hi, partner_eq_zero P hq hi, add_zero] using he i
    · ext i
      by_cases hi : i.2 ∈ P.lines
      · simpa only [ordinary_eq_zero P hν hi, ordinary_eq_zero P hη hi, zero_add] using he i
      · rw [partner_eq_zero P hp hi, partner_eq_zero P hq hi]
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem partner_address_positive (ν : PartnerWalk.Occupation)
    {p : IdleLaw.Word} (hp : p ∈ P.usedWords) (i : Bin) (hi : i ∈ (ν.val + p).support) : 0 < i.2 := by
  rcases Finset.mem_union.mp (Finsupp.support_add hi) with hi | hi
  · exact ν.property i hi
  · exact partnerUsedWords_positive P p hp i hi

private theorem slotWord_inner {ν η : IdleLaw.Word}
    (hν : ∀ i ∈ ν.support, 0 < i.2) (hη : ∀ i ∈ η.support, 0 < i.2)
    (v u : Y.slot.rem.E) :
    ⟪PartnerWalk.slotWord Y ν v, PartnerWalk.slotWord Y η u⟫_ℂ =
      if ν = η then ⟪v,u⟫_ℂ else 0 := by
  simp only [PartnerWalk.slotWord, dite_eq_left hν, dite_eq_left hη]
  by_cases he : ν = η
  · subst η
    rw [ite_eq_left rfl, LinearIsometry.inner_map_map]
  · rw [ite_eq_right he]
    exact Y.slot.orthogonal _ _ (fun h => he (congrArg Subtype.val h)) _ _

private theorem partnerAppend_empty (v₀ : Y.slot.rem.E)
    (hv₀ : Y.slot.V PartnerWalk.vacuumWord v₀ = x.F.o) (a : D.Index) :
    PartnerWalk.append Y P a 0 v₀ = P.packet 0 a := by
  apply eqByTotal (gridCoherentTotal x)
  rintro ⟨f,hf⟩
  have hz : PartnerWalk.disjointLines P PartnerWalk.vacuumWord.val := by
    simp [PartnerWalk.disjointLines, PartnerWalk.vacuumWord]
  change ⟪x.F.expVec f, PartnerWalk.append Y P a PartnerWalk.vacuumWord.val v₀⟫_ℂ =
    ⟪x.F.expVec f, P.packet 0 a⟫_ℂ
  rw [partnerAppend_normalized Y P a PartnerWalk.vacuumWord hz v₀ f hf, hv₀,
    QG.Boson.inner_empty x.F _ _ (fun _ => QG.Boson.vacuum_positive x.F),
    QG.Boson.vacuum_empty]
  have he := x.F.exponential f hf 0
  rw [Measure.volume_pi_eq_dirac (0 : Shell 0), ae_dirac_eq] at he
  rw [show x.F.wave 0 (x.F.expVec f) 0 default = _ from congrFun he default]
  simp [exponentialSector]

/-- The outgoing crossing Gram factors into the ordinary occupation,
the partner angular label and the original spectator Gram. -/
theorem partnerAppend_inner (v₀ : Y.slot.rem.E)
    (hv₀ : Y.slot.V PartnerWalk.vacuumWord v₀ = x.F.o)
    (ν η : PartnerWalk.Occupation) (hν : PartnerWalk.disjointLines P ν.val)
    (hη : PartnerWalk.disjointLines P η.val) (a b : D.Index) (v u : Y.slot.rem.E) :
    ⟪PartnerWalk.append Y P a ν.val v, PartnerWalk.append Y P b η.val u⟫_ℂ =
      if ν = η ∧ a = b then ⟪v,u⟫_ℂ else 0 := by
  let ca := partnerCoefficients P a
  let cb := partnerCoefficients P b
  have h₀ : ⟪v₀,v₀⟫_ℂ = 1 := by
    rw [← (Y.slot.V PartnerWalk.vacuumWord).inner_map_map, hv₀, QG.Boson.vacuum_unit]
  have hterm (p) (hp : p ∈ ca.support) (q) (hq : q ∈ cb.support) :
      ⟪PartnerWalk.slotWord Y (ν.val + p) v, PartnerWalk.slotWord Y (η.val + q) u⟫_ℂ =
        if ν = η then
          ⟪PartnerWalk.slotWord Y p v₀, PartnerWalk.slotWord Y q v₀⟫_ℂ * ⟪v,u⟫_ℂ else 0 := by
    have hp' := partnerCoefficients_support P a hp
    have hq' := partnerCoefficients_support P b hq
    simp only [slotWord_inner Y (partner_address_positive P ν hp') (partner_address_positive P η hq'),
      ordinary_partner_address P hν hη hp' hq',
      slotWord_inner Y (partnerUsedWords_positive P p hp') (partnerUsedWords_positive P q hq'), h₀]
    simp only [Subtype.val_inj]
    by_cases he : ν = η <;> by_cases hn : p = q <;> simp [he, hn]
  have hfactor :
      ⟪PartnerWalk.append Y P a ν.val v, PartnerWalk.append Y P b η.val u⟫_ℂ =
      if ν = η then (⟪PartnerWalk.append Y P a 0 v₀, PartnerWalk.append Y P b 0 v₀⟫_ℂ) *
        ⟪v,u⟫_ℂ else 0 := by
    simp only [partnerAppend_combination, Finsupp.linearCombination_apply, Finsupp.sum, inner_sum,
      sum_inner, inner_smul_left, inner_smul_right, zero_add]
    by_cases he : ν = η
    · rw [ite_eq_left he, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q hq
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      rw [hterm p hp q hq, ite_eq_left he]
      ring
    · rw [ite_eq_right he]
      apply Finset.sum_eq_zero
      intro q hq
      rw [Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro p hp
      simp [hterm p hp q hq, he]
  rw [hfactor, partnerAppend_empty Y P v₀ hv₀, partnerAppend_empty Y P v₀ hv₀, (P.carries 0).1]
  by_cases he : ν = η <;> by_cases hn : a = b <;> simp [he, hn]

theorem physicalWalk_vacuum_slot (hs : 0 < spacing s)
    (decay : ∀ m > 0, Filter.Tendsto (fun n : ℕ => ‖visitVacuumMatrix d g m ^ n‖) Filter.atTop (nhds 0)) :
    ∃ v : (physicalWalk x H d hs g decay).slot.rem.E,
      (physicalWalk x H d hs g decay).slot.V PartnerWalk.vacuumWord v = x.F.o := by
  change x.F.o ∈ Set.range ((visitPhysicalSlot x H d hs).V visitVacuumWord)
  rw [visitSlotSpace_vacuum]
  apply Submodule.le_topologicalClosure _
  apply Submodule.subset_span
  refine ⟨0, QG.Boson.zero_amplitude, fun i _ => by simp [pairAmp], ?_⟩
  exact (visitSectors_expVec x 0 QG.Boson.zero_amplitude).symm

/-- Appending the whole partner packet on one separated word defines a
linear isometry of the original spectator. -/
def partnerAppendIso (v₀ : Y.slot.rem.E)
    (hv₀ : Y.slot.V PartnerWalk.vacuumWord v₀ = x.F.o)
    (a : D.Index) (ν : PartnerWalk.Occupation) (hν : PartnerWalk.disjointLines P ν.val) :
    Iso Y.slot.rem x.H where
  toFun := PartnerWalk.append Y P a ν.val
  map_add' v u := by
    simp only [partnerAppend_combination, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : ∀ i ∈ (ν.val + w).support, 0 < i.2
    · simp only [PartnerWalk.slotWord, dite_eq_left h, map_add, smul_add]
    · simp only [PartnerWalk.slotWord, dite_eq_right h, smul_zero, add_zero]
  map_smul' z v := by
    simp only [RingHom.id_apply, partnerAppend_combination, Finsupp.linearCombination_apply, Finsupp.sum,
      Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : ∀ i ∈ (ν.val + w).support, 0 < i.2
    · simp only [PartnerWalk.slotWord, dite_eq_left h, map_smul]
      exact smul_comm _ _ _
    · simp only [PartnerWalk.slotWord, dite_eq_right h, smul_zero]
  norm_map' v := by
    change ‖PartnerWalk.append Y P a ν.val v‖ = ‖v‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), partnerAppend_inner Y P v₀ hv₀ ν ν hν hν a a,
      ite_eq_left ⟨rfl,rfl⟩]
    exact (norm_eq_sqrt_re_inner (𝕜 := ℂ) v).symm

/-- Admissible outgoing edges at a fixed source level. This index
includes the carried partner before the edge. -/
structure PartnerOutputIndex (P : PartnerPorts.Data x H F d D) (m : ℕ) where
  edge : PartnerWalk.Edge d
  carried : Option D.Index
  legal : PartnerWalk.legal s m carried
  descends : edge.level ≤ m
  separated : PartnerWalk.crossing s m edge.level → PartnerWalk.disjointLines P edge.word.val

namespace PartnerOutputIndex

variable {P} {m : ℕ} (i : PartnerOutputIndex P m)

private def releasedLabel : Option D.Index :=
  if PartnerWalk.crossing s m i.edge.level then none else i.carried

private theorem releasedLegal (hs : 0 < spacing s) :
    PartnerWalk.legal s i.edge.level i.releasedLabel := by
  have hm : IdleLaw.mass s i.edge.level ≤ IdleLaw.mass s m := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.descends) hs.le
  unfold releasedLabel
  by_cases h : PartnerWalk.crossing s m i.edge.level
  · rw [ite_eq_left h]
    exact h.2
  · rw [ite_eq_right h]
    cases ha : i.carried with
    | none =>
      have hsrc := i.legal
      rw [ha] at hsrc
      exact hm.trans hsrc
    | some a =>
      have hsrc := i.legal
      rw [ha] at hsrc
      exact lt_of_not_ge (fun hn => h ⟨hsrc,hn⟩)

private def body (hs : 0 < spacing s) : PartnerBodyIndex d D :=
  ⟨i.edge.level, i.edge.row, ⟨i.releasedLabel,i.releasedLegal hs⟩⟩

private def field (v₀ : Y.slot.rem.E)
    (hv₀ : Y.slot.V PartnerWalk.vacuumWord v₀ = x.F.o) : Iso Y.slot.rem x.H := by
  by_cases h : PartnerWalk.crossing s m i.edge.level
  · cases ha : i.carried with
    | none =>
      have hsrc := i.legal
      rw [ha] at hsrc
      exact False.elim ((not_le.mpr h.1) hsrc)
    | some a => exact partnerAppendIso Y P v₀ hv₀ a i.edge.word (i.separated h)
  · exact Y.slot.V i.edge.word

private theorem field_noncrossing (v₀ : Y.slot.rem.E)
    (hv₀ : Y.slot.V PartnerWalk.vacuumWord v₀ = x.F.o)
    (h : ¬PartnerWalk.crossing s m i.edge.level) :
    i.field Y v₀ hv₀ = Y.slot.V i.edge.word := by
  rw [field, dite_eq_right h]

private theorem field_crossing (v₀ : Y.slot.rem.E)
    (hv₀ : Y.slot.V PartnerWalk.vacuumWord v₀ = x.F.o)
    (h : PartnerWalk.crossing s m i.edge.level) (a : D.Index) (ha : i.carried = some a) :
    i.field Y v₀ hv₀ = partnerAppendIso Y P v₀ hv₀ a i.edge.word (i.separated h) := by
  rcases i with ⟨e, o, ho, hl, hs⟩
  change o = some a at ha
  subst o
  rw [field, dite_eq_left h]

/-- The outgoing isometry on the augmented body and the physical
field, for both crossing and noncrossing edges. -/
def column (hs : 0 < spacing s) (v₀ : Y.slot.rem.E)
    (hv₀ : Y.slot.V PartnerWalk.vacuumWord v₀ = x.F.o) :
    Iso Y.slot.rem (partnerBodyHilbert x d D) :=
  (partnerBodyColumn x d D (i.body hs)).comp (i.field Y v₀ hv₀)

theorem column_apply (hs : 0 < spacing s) (v₀ : Y.slot.rem.E)
    (hv₀ : Y.slot.V PartnerWalk.vacuumWord v₀ = x.F.o) (v : Y.slot.rem.E) :
    i.column Y hs v₀ hv₀ v = PartnerWalk.output Y P (partnerBody x d D) m i.carried i.edge v := by
  by_cases h : PartnerWalk.crossing s m i.edge.level
  · obtain ⟨a,ha⟩ : ∃ a, i.carried = some a := by
      cases ha : i.carried with
      | none =>
        have hsrc := i.legal
        rw [ha] at hsrc
        exact False.elim ((not_le.mpr h.1) hsrc)
      | some a => exact ⟨a,rfl⟩
    have hb : i.body hs = ⟨i.edge.level,i.edge.row,⟨none,h.2⟩⟩ := by
      refine Sigma.ext ?_ ?_
      · rfl
      apply heq_of_eq
      refine Prod.ext ?_ ?_
      · rfl
      exact Subtype.ext (ite_eq_left h)
    simp only [column, hb, field_crossing Y i v₀ hv₀ h a ha,
      PartnerWalk.output, ite_eq_left h, ha, partnerBody, dite_eq_left (show PartnerWalk.legal s
        i.edge.level (none : Option D.Index) from h.2)]
    rfl
  · have hleg := i.releasedLegal hs
    rw [releasedLabel, ite_eq_right h] at hleg
    have hb : i.body hs = ⟨i.edge.level,i.edge.row,⟨i.carried,hleg⟩⟩ := by
      refine Sigma.ext ?_ ?_
      · rfl
      apply heq_of_eq
      refine Prod.ext ?_ ?_
      · rfl
      exact Subtype.ext (ite_eq_right h)
    simp only [column, hb, field_noncrossing Y i v₀ hv₀ h,
      PartnerWalk.output, ite_eq_right h, partnerBody, dite_eq_left hleg]
    rfl

private theorem bodyColumn_inner_of_ne (i j : PartnerBodyIndex d D) (h : i ≠ j) (v u : x.H.E) :
    ⟪partnerBodyColumn x d D i v, partnerBodyColumn x d D j u⟫_ℂ = 0 := by
  change ⟪lp.single (E := fun _ : PartnerBodyIndex d D => x.H.E) 2 i v, lp.single 2 j u⟫_ℂ = 0
  rw [lp.inner_single_left, lp.single_apply_ne _ _ _ h, inner_zero_right]

theorem columns_orthogonal (hs : 0 < spacing s) (v₀ : Y.slot.rem.E)
    (hv₀ : Y.slot.V PartnerWalk.vacuumWord v₀ = x.F.o) :
    OrthogonalFamily ℂ (fun _ : PartnerOutputIndex P m => Y.slot.rem.E)
      (fun i => i.column Y hs v₀ hv₀) := by
  intro i j h v u
  by_cases he : i.body hs = j.body hs
  · have hl : i.edge.level = j.edge.level := congrArg (fun z : PartnerBodyIndex d D => z.1) he
    have ha : i.releasedLabel = j.releasedLabel :=
      congrArg (fun z : PartnerBodyIndex d D => z.2.2.val) he
    have hr : i.edge.row.val = j.edge.row.val :=
      congrArg (fun z : PartnerBodyIndex d D => z.2.1.val) he
    have hne : ¬(i.edge.word = j.edge.word ∧ i.carried = j.carried) := by
      rintro ⟨hw,hk⟩
      apply h
      rcases i with ⟨⟨a,r,w⟩,p,hp,ha,hs⟩
      rcases j with ⟨⟨b,k,u⟩,q,hq,hb,ht⟩
      change a = b at hl
      subst b
      have hr' : r = k := Fin.ext hr
      subst k
      change w = u at hw
      subst u
      change p = q at hk
      subst q
      rfl
    change ⟪partnerBodyColumn x d D (i.body hs) (i.field Y v₀ hv₀ v),
      partnerBodyColumn x d D (j.body hs) (j.field Y v₀ hv₀ u)⟫_ℂ = 0
    rw [he, LinearIsometry.inner_map_map]
    by_cases hc : PartnerWalk.crossing s m i.edge.level
    · have hd : PartnerWalk.crossing s m j.edge.level := hl ▸ hc
      obtain ⟨a,ha'⟩ : ∃ a, i.carried = some a := by
        cases hia : i.carried with
        | none =>
          have hsrc := i.legal
          rw [hia] at hsrc
          exact False.elim ((not_le.mpr hc.1) hsrc)
        | some a => exact ⟨a,rfl⟩
      obtain ⟨b,hb'⟩ : ∃ b, j.carried = some b := by
        cases hjb : j.carried with
        | none =>
          have hsrc := j.legal
          rw [hjb] at hsrc
          exact False.elim ((not_le.mpr hd.1) hsrc)
        | some b => exact ⟨b,rfl⟩
      rw [field_crossing Y i v₀ hv₀ hc a ha', field_crossing Y j v₀ hv₀ hd b hb']
      change ⟪PartnerWalk.append Y P a i.edge.word.val v, PartnerWalk.append Y P b j.edge.word.val u⟫_ℂ = 0
      rw [partnerAppend_inner Y P v₀ hv₀ _ _ (i.separated hc) (j.separated hd), ite_eq_right]
      exact fun ⟨hw,hab⟩ => hne ⟨hw,ha'.trans (congrArg some hab) |>.trans hb'.symm⟩
    · have hd : ¬PartnerWalk.crossing s m j.edge.level := hl ▸ hc
      rw [field_noncrossing Y i v₀ hv₀ hc, field_noncrossing Y j v₀ hv₀ hd]
      have hsame : i.carried = j.carried := by
        simpa only [releasedLabel, ite_eq_right hc, ite_eq_right hd] using ha
      exact Y.slot.orthogonal _ _ (fun hw => hne ⟨hw,hsame⟩) _ _
  · exact bodyColumn_inner_of_ne _ _ he _ _

end PartnerOutputIndex

end QG.Scalar.Microscopic
