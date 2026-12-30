import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerFrameAction
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerExit

/-! Join the vacuum axes and the admissible nonempty outgoing axes at
one source level, including its carried partner. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical ComplexConjugate InnerProductSpace Matrix

namespace QG.Scalar.Microscopic

open private partnerSlotColumn_orthogonal from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerContact

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
variable {s : IdleLaw.Setting} {d : Mesh s} {g : Gates F d}
variable {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
variable (Y : Walk x H g) {P : PartnerPorts.Data x H F d D} {m : ℕ}
variable {ι : Type} (e : ι ↪ PartnerOutputIndex P m) (hs : 0 < spacing s)

def partnerLevelVacuum (j : PartnerLevelRows d D m) : PartnerSlotIndex d D :=
  (⟨m,j⟩, PartnerWalk.vacuumWord)

private theorem partnerLevelVacuum_injective :
    Function.Injective (partnerLevelVacuum (d := d) (D := D) (m := m)) := by
  intro a b h
  cases h
  rfl

/-- A labelled finite family of all incoming vacuum rows and the
specified nonempty outgoing axes in the same augmented energy sector. -/
def partnerLevelFrame : PartnerLevelRows d D m ⊕ ι → PartnerSlotIndex d D →₀ ℂ
  | .inl j => Finsupp.single (partnerLevelVacuum j) 1
  | .inr j => (e j).coordinates hs

theorem partnerLevelFrame_vacuum (v : Y.slot.rem.E) (j : PartnerLevelRows d D m) :
    Finsupp.linearCombination ℂ (fun k => partnerSlotColumn Y k v)
      (partnerLevelFrame e hs (.inl j)) = partnerSlotColumn Y (partnerLevelVacuum j) v := by
  rw [partnerLevelFrame, Finsupp.linearCombination_single, one_smul]

theorem partnerLevelFrame_output (v₀ : Y.slot.rem.E)
    (hv₀ : Y.slot.V PartnerWalk.vacuumWord v₀ = x.F.o) (v : Y.slot.rem.E) (j : ι) :
    Finsupp.linearCombination ℂ (fun k => partnerSlotColumn Y k v)
      (partnerLevelFrame e hs (.inr j)) =
      PartnerWalk.output Y P (partnerBody x d D) m (e j).carried (e j).edge v := by
  rw [partnerLevelFrame, (e j).coordinates_column Y hs v₀ hv₀,
    (e j).column_apply Y hs v₀ hv₀]

theorem partnerLevelFrame_real (hreal : ∀ a w, conj (P.angle a w) = P.angle a w)
    (i : PartnerLevelRows d D m ⊕ ι) (j : PartnerSlotIndex d D) :
    conj (partnerLevelFrame e hs i j) = partnerLevelFrame e hs i j := by
  cases i with
  | inl i =>
    by_cases h : partnerLevelVacuum i = j <;> simp [partnerLevelFrame, h]
  | inr i =>
    exact (e i).coordinates_real hs hreal j

theorem partnerLevelFrame_price
    (hcharge : ∀ j, ∃ k : Fin (dimension d m), g.C (e j).edge.address (m,k.val,0) ≠ 0)
    (i : PartnerLevelRows d D m ⊕ ι) (j : PartnerSlotIndex d D)
    (hj : j ∈ (partnerLevelFrame e hs i).support) :
    (partnerSlotAddress j).price = PartnerWalk.levelPrice d m := by
  have hn := Finsupp.mem_support_iff.mp hj
  cases i with
  | inl i =>
    have he := (Finsupp.single_apply_ne_zero.mp hn).1
    subst j
    simp [partnerLevelVacuum, partnerSlotAddress, PartnerWalk.Address.price,
      PartnerWalk.vacuumWord, index, IdleLaw.mass]
  | inr i =>
    obtain ⟨k, hk⟩ := hcharge i
    exact (e i).coordinates_charge hs k hk j hn

private theorem levelFrame_vacuum_inner
    (hnon : ∀ j, (e j).edge.word.val ≠ 0) (v u : Y.slot.rem.E)
    (i : PartnerLevelRows d D m) (j : ι) :
    ⟪partnerSlotColumn Y (partnerLevelVacuum i) v,
      Finsupp.linearCombination ℂ (fun k => partnerSlotColumn Y k u)
        (partnerLevelFrame e hs (.inr j))⟫_ℂ = 0 := by
  rw [partnerLevelFrame, Finsupp.linearCombination_apply]
  simp only [Finsupp.sum, inner_sum, inner_smul_right]
  apply Finset.sum_eq_zero
  intro a ha
  have hne : partnerLevelVacuum i ≠ a := by
    rintro rfl
    exact (Finsupp.mem_support_iff.mp ha) ((e j).coordinates_zeroWord hs (hnon j) _ rfl)
  rw [partnerSlotColumn_orthogonal Y hne v u, mul_zero]

include hs in
theorem partnerLevelFrame_output_vacuum_inner
    (hnon : ∀ j, (e j).edge.word.val ≠ 0) (v₀ : Y.slot.rem.E)
    (hv₀ : Y.slot.V PartnerWalk.vacuumWord v₀ = x.F.o)
    (v u : Y.slot.rem.E) (i : PartnerLevelRows d D m) (j : ι) :
    ⟪partnerSlotColumn Y (partnerLevelVacuum i) v,
      PartnerWalk.output Y P (partnerBody x d D) m (e j).carried (e j).edge u⟫_ℂ = 0 := by
  rw [← partnerLevelFrame_output Y e hs v₀ hv₀]
  exact levelFrame_vacuum_inner Y e hs hnon v u i j

theorem partnerLevelFrame_gram [Fintype ι]
    (hnon : ∀ j, (e j).edge.word.val ≠ 0) (v₀ : Y.slot.rem.E)
    (hv₀ : Y.slot.V PartnerWalk.vacuumWord v₀ = x.F.o) :
    (partnerFrameMatrix (partnerLevelFrame e hs))ᴴ * partnerFrameMatrix (partnerLevelFrame e hs) =
      1 := by
  have hv : ⟪v₀,v₀⟫_ℂ = 1 := by
    rw [← (Y.slot.V PartnerWalk.vacuumWord).inner_map_map, hv₀, QG.Boson.vacuum_unit]
  apply partnerFrameMatrix_isometry Y (partnerLevelFrame e hs) v₀ hv
  rintro (i | i) (j | j)
  · rw [partnerLevelFrame_vacuum, partnerLevelFrame_vacuum]
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl, LinearIsometry.inner_map_map, hv]
    · rw [ite_eq_right (fun h' => h (Sum.inl.inj h'))]
      exact partnerSlotColumn_orthogonal Y
        (fun he => h (partnerLevelVacuum_injective he)) v₀ v₀
  · rw [partnerLevelFrame_vacuum, ite_eq_right Sum.inl_ne_inr]
    exact levelFrame_vacuum_inner Y e hs hnon v₀ v₀ i j
  · rw [partnerLevelFrame_vacuum, ite_eq_right Sum.inr_ne_inl, ← inner_conj_symm]
    exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mpr
      (levelFrame_vacuum_inner Y e hs hnon v₀ v₀ j i)
  · rw [partnerLevelFrame, partnerLevelFrame, (e i).coordinates_column Y hs v₀ hv₀,
      (e j).coordinates_column Y hs v₀ hv₀]
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl, LinearIsometry.inner_map_map, hv]
    · rw [ite_eq_right (fun h' => h (Sum.inr.inj h'))]
      exact PartnerOutputIndex.columns_orthogonal Y hs v₀ hv₀
        (fun he => h (e.injective he)) v₀ v₀

/-- Distinct source levels have disjoint charged blocks. -/
theorem partnerLevelPrice_strictMono (hs : 0 < spacing s) : StrictMono (PartnerWalk.levelPrice d) := by
  intro m n h
  have hm : IdleLaw.mass s m < IdleLaw.mass s n :=
    mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) hs
  unfold PartnerWalk.levelPrice
  apply add_lt_add_of_lt_of_le hm
  by_cases ht : threshold s < IdleLaw.mass s m
  · rw [ite_eq_left ht, ite_eq_left (ht.trans hm)]
  · rw [ite_eq_right ht]
    split
    · exact d.allowed.2.2.2.2.2.2.2.2.1.le
    · rfl

end QG.Scalar.Microscopic
