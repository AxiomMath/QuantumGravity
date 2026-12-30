import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorPrefixStep

/-! Group the exact augmented step by ordinary words and retain
the same prefix tree as the selected stationary instrument. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Topology Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic.StationaryExterior

open StationaryFirstZeroTrace (Word target wordColumn slotWord vacuumWord UpperLevel Retained upperTree)
open private U Body from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorTerminalTail
open private Z upperStep from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorFirstZero
open private wordColumn_zero_of_not_ordinary from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroTrace
open private raw Y delivery carried prefixOutput FinWord from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorPrefixStep

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} {d : Mesh s} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
  {P : PartnerPorts.Data x H F d D}
variable (G : StationaryContactData d) (A : Allocation d) (K : StationaryPartnerDesign P)
  (E : ExteriorFallbackMargins d)
  (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
  (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
    ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))

private abbrev Aug := (Body (x := x) (d := d) (D := D)).E
private abbrev Remainder := (Y (F := F) (x := x) (H := H) G A E decay).slot.rem.E

private def partnerLoad (m : ℕ) (a : Option D.Index) (z : Fin (dimension d m) → ℂ)
    (v : x.H.E) : Aug (x := x) (d := d) (D := D) :=
  ∑ j, z j • partnerBody x d D m j a v

private def wordLoad {m : ℕ} (a : Option D.Index)
    (w : Remainder (x := x) (H := H) G A E decay)
    (p : StationaryFirstZeroTrace.Word A m) (z : Fin (dimension d (target A p)) → ℂ) : Aug (x := x) (d := d) (D := D) :=
  ∑ j, z j • prefixOutput G A (P := P) E decay a w ⟨p,j⟩

private theorem sum_matrix_rows {ι κ V : Type} [Fintype ι] [Fintype κ]
    [AddCommMonoid V] [Module ℂ V] (M : Matrix κ ι ℂ) (z : ι → ℂ) (v : κ → V) :
    (∑ j, z j • ∑ i, M i j • v i) = ∑ i, (M *ᵥ z) i • v i := by
  simp only [Matrix.mulVec, dotProduct, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by rw [mul_comm (z j)]

include G in
private theorem carried_legal {m n : ℕ} (hn : n ≤ m) (a : Option D.Index)
    (ha : PartnerWalk.legal s m a) : PartnerWalk.legal s n (carried (s := s) m n a) := by
  have hb : mass s n ≤ mass s m := by
    unfold IdleLaw.mass
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) G.spacing_pos.le
  cases a with
  | none =>
      have hm : mass s m ≤ threshold s := ha
      rw [carried, ite_eq_right (fun hc => hc.1.not_ge hm)]
      exact hb.trans hm
  | some a =>
      by_cases hc : mass s n ≤ threshold s
      · rw [carried, ite_eq_left (show PartnerWalk.crossing s m n from ⟨ha,hc⟩)]
        exact hc
      · rw [carried, ite_eq_right (fun h => hc h.2)]
        exact lt_of_not_ge hc

include K in
/-- Nonseparated ordinary words are absent from the reached
matrix even when the word itself belongs to the combinatorial menu. -/
theorem wordColumn_zero_of_partner_overlap {m : ℕ} (hm : main d m ∨ lowRange d m)
    (p : StationaryFirstZeroTrace.Word A m) (hp : ¬ PartnerWalk.disjointLines P p.val) :
    wordColumn A (raw (F := F) G A E) m p = 0 := by
  ext i j
  by_contra h
  change (raw (F := F) G A E).C (target A p,i.val,p.val) (m,j.val,0) ≠ 0 at h
  have hu : m ∈ stationaryUsed d := Or.inr (hm.elim Or.inl (fun h => Or.inr (Or.inl h)))
  rw [stationaryGatesWithExterior_vacuum_unchanged G A E
    (fun he => exteriorFallback_not_used he hu)] at h
  have hpos := (stationaryTransition_of_coefficient j i h).1
  apply hp
  intro b hb l hl
  have hlo := (stationaryUsed_ordinary_ports P G.total_pos K.lengthPositive
    K.ordinaryPorts K.partnerLower hu hpos hb).2.2
  have hhi := stationaryPartnerBands_above_cutoff P K.partnerLower l hl
  exact Set.disjoint_left.mpr fun ω hω hP =>
    (show ω < PartnerCode.cutoff s from hlo hω).not_gt
      (show PartnerCode.cutoff s < ω from hhi hP)

private theorem strict_retained_basis {initial : ℕ} (m : UpperLevel (d := d) initial)
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (j : Fin (dimension d m.val)) (a : Option D.Index) (ha : PartnerWalk.legal s m.val a)
    (w : Remainder (x := x) (H := H) G A E decay) :
    (1 - Z (H := H)) (upperStep G A K E hmargin decay
      (partnerBody x d D m.val j a ((Y G A E decay).slot.V PartnerWalk.vacuumWord w))) =
      ∑ p : Retained A m.val, ∑ i : Fin (dimension d (target A p.val)),
        wordColumn A (raw (F := F) G A E) m.val p.val i j •
          prefixOutput G A (P := P) E decay a w ⟨p.val,i⟩ := by
  rw [strict_step_column G A K E hmargin decay m.property.2.1 j a ha w, Fintype.sum_sigma]
  rw [← Finset.subtype_univ (fun p : StationaryFirstZeroTrace.Word A m.val => p.val ≠ 0 ∧
    (main d (target A p) ∨ lowRange d (target A p)) ∧
    ¬ (target A p = 0 ∨ boundary d (target A p)))]
  rw [Finset.sum_subtype_eq_sum_filter (f := fun p : StationaryFirstZeroTrace.Word A m.val =>
    ∑ i : Fin (dimension d (target A p)), wordColumn A (raw (F := F) G A E) m.val p i j •
      prefixOutput G A (P := P) E decay a w ⟨p,i⟩), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.val = 0
  · simp [hp]
  by_cases ht : target A p = 0 ∨ boundary d (target A p)
  · simp [ht]
  by_cases ho : main d (target A p) ∨ lowRange d (target A p)
  · simp [hp,ht,ho]
  · have hz := wordColumn_zero_of_not_ordinary A (F := F) G E hsep m p ht ho
    change wordColumn A (raw (F := F) G A E) m.val p = 0 at hz
    simp [hp,ht,ho,hz]

/-- The strict augmented update on a coherent body vector is indexed
by the retained words of the stationary Haar tree. -/
theorem strict_retained_load {initial : ℕ} (m : UpperLevel (d := d) initial)
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (a : Option D.Index) (ha : PartnerWalk.legal s m.val a) (z : Fin (dimension d m.val) → ℂ)
    (w : Remainder (x := x) (H := H) G A E decay) :
    (1 - Z (H := H)) (upperStep G A K E hmargin decay
      (partnerLoad m.val a z ((Y G A E decay).slot.V PartnerWalk.vacuumWord w))) =
      ∑ p : Retained A m.val, wordLoad G A (P := P) E decay a w p.val
        (wordColumn A (raw (F := F) G A E) m.val p.val *ᵥ z) := by
  simp only [partnerLoad, map_sum, map_smul,
    strict_retained_basis G A K E hmargin decay m hsep _ a ha w, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  unfold wordLoad
  simpa only [Finset.smul_sum] using
    (sum_matrix_rows (wordColumn A (raw (F := F) G A E) m.val p.val) z
      (fun i => prefixOutput G A (P := P) E decay a w ⟨p.val,i⟩))

/-- The first-zero read on a coherent body vector uses exactly the
ordinary vacuum matrix and the same unshifted partner label. -/
theorem firstZero_load {initial : ℕ} (m : UpperLevel (d := d) initial)
    (a : Option D.Index) (ha : PartnerWalk.legal s m.val a) (z : Fin (dimension d m.val) → ℂ)
    (w : Remainder (x := x) (H := H) G A E decay) :
    Z (H := H) (upperStep G A K E hmargin decay
      (partnerLoad m.val a z ((Y G A E decay).slot.V PartnerWalk.vacuumWord w))) =
      wordLoad G A (P := P) E decay a w (vacuumWord A m.val)
        (wordColumn A (raw (F := F) G A E) m.val (vacuumWord A m.val) *ᵥ z) := by
  simp only [partnerLoad, map_sum, map_smul,
    firstZero_step_column G A K E hmargin decay m.property.2.1 m.property.2.2 _ a ha w]
  exact sum_matrix_rows _ _ _

end QG.Scalar.Microscopic.StationaryExterior
