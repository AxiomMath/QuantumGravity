import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorFirstZero
import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryPartnerRecord

/-! The physical augmented visit on the same finite ordinary word
instrument used by the stationary Haar tests. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Topology Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic.StationaryExterior

open StationaryFirstZeroTrace (Word target wordColumn slotWord vacuumWord)
open private wordAddress wordAddress_injective gate_zero_off_wordAddress from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroTrace
open private edgeAddress_injective from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerRawVacuumColumn
open private U C Body from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorTerminalTail
open private Z upperStep upperProjection_apply_coord from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorFirstZero
open private slotProjection from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPastFock

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} {d : Mesh s} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
  {P : PartnerPorts.Data x H F d D}
variable (G : StationaryContactData d) (A : Allocation d) (K : StationaryPartnerDesign P)
  (E : ExteriorFallbackMargins d)
  (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
  (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
    ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))

private abbrev raw := stationaryGatesWithExterior (F := F) G A E
private abbrev Y := walk (x := x) (H := H) G A E decay
private abbrev Aug := (Body (x := x) (d := d) (D := D)).E
private abbrev FinWord (m : ℕ) := Σ a : StationaryFirstZeroTrace.Word A m, Fin (dimension d (target A a))

private def wordEdge {m : ℕ} (p : FinWord A m) : PartnerWalk.Edge d :=
  ⟨target A p.1,p.2,slotWord A p.1⟩

private theorem wordEdge_injective (m : ℕ) : Function.Injective (wordEdge A (m := m)) := by
  intro p q h
  exact wordAddress_injective A m (congrArg PartnerWalk.Edge.address h)

private theorem raw_off_wordEdge {m : ℕ} (hm : main d m ∨ lowRange d m)
    (j : Fin (dimension d m)) (b : PartnerWalk.Edge d) (hb : b ∉ range (wordEdge A (m := m))) :
    (raw (F := F) G A E).C b.address (m,j.val,0) = 0 := by
  apply gate_zero_off_wordAddress A (raw G A E) m hm rfl j b.address
  rintro ⟨a,ha⟩
  exact hb ⟨a, edgeAddress_injective ha⟩

private def delivery {ι : Type} (m n : ℕ) (a : Option ι) : Option ι :=
  if PartnerWalk.crossing s m n then a else none

private def carried {ι : Type} (m n : ℕ) (a : Option ι) : Option ι :=
  if PartnerWalk.crossing s m n then none else a

private theorem step_output {m : ℕ} (a : Option D.Index) (ha : PartnerWalk.legal s m a)
    (e : PartnerWalk.Edge d) (w : (Y (F := F) (x := x) (H := H) G A E decay).slot.rem.E) :
    partnerBodyFree x d D (visitFree d x)
      (PartnerWalk.output (Y G A E decay) P (partnerBody x d D) m a e w) =
        partnerBody x d D e.level e.row (carried (s := s) m e.level a)
          (partnerPassedWord P G.spacing_pos (stationaryGatesWithExterior_decay G A E decay)
            (delivery (s := s) m e.level a) e.word w) := by
  unfold PartnerWalk.output carried delivery
  by_cases hc : PartnerWalk.crossing s m e.level
  · cases a with
    | none => exact (hc.1.not_ge ha).elim
    | some j =>
      rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc, partnerBodyFree_column]
      rfl
  · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc, partnerBodyFree_column]
    rfl

/-- The exact augmented comparison visit has the same input matrix
and finite ordinary addresses as the Haar model. Delivery changes
only the recorded field and the carried partner label. -/
theorem prefix_step_column {m : ℕ} (hm : main d m ∨ lowRange d m)
    (j : Fin (dimension d m)) (a : Option D.Index) (ha : PartnerWalk.legal s m a)
    (w : (Y (F := F) (x := x) (H := H) G A E decay).slot.rem.E) :
    U G A K E hmargin decay
      (partnerBody x d D m j a ((Y G A E decay).slot.V PartnerWalk.vacuumWord w)) =
      ∑ p : FinWord A m, wordColumn A (raw (F := F) G A E) m p.1 p.2 j •
        partnerBody x d D (target A p.1) p.2 (carried (s := s) m (target A p.1) a)
          (partnerPassedWord P G.spacing_pos (stationaryGatesWithExterior_decay G A E decay)
            (delivery (s := s) m (target A p.1) a) (slotWord A p.1) w) := by
  let Y := Y (F := F) (x := x) (H := H) G A E decay
  let f (b : PartnerWalk.Edge d) :=
    (raw (F := F) G A E).C b.address (m,j.val,0) •
      PartnerWalk.output Y P (partnerBody x d D) m a b w
  have hu : m ∈ stationaryUsed d := Or.inr (hm.elim Or.inl (fun h => Or.inr (Or.inl h)))
  have hsum := vacuumColumn G A K E hmargin decay (Or.inl hu) j a ha w
  have hsupport : ∀ b ∉ range (wordEdge A (m := m)), f b = 0 := fun b hb => by
    dsimp only [f]
    rw [raw_off_wordEdge G A E hm j b hb, zero_smul]
  have h : HasSum (fun p : FinWord A m => f (wordEdge A p))
      (C G A K E hmargin decay
        (PartnerWalk.atAddress Y (partnerBody x d D) (PartnerWalk.emptyAddress m j a) w)) :=
    ((wordEdge_injective A m).hasSum_iff hsupport).mpr hsum
  have hvac := h.tsum_eq
  rw [tsum_fintype] at hvac
  change partnerBodyFree x d D (visitFree d x)
    (C G A K E hmargin decay
      (PartnerWalk.atAddress Y (partnerBody x d D) (PartnerWalk.emptyAddress m j a) w)) = _
  rw [← hvac, map_sum]
  apply Finset.sum_congr rfl
  intro p _
  change partnerBodyFree x d D (visitFree d x) (f (wordEdge A p)) = _
  dsimp only [f]
  rw [map_smul, step_output G A E decay a ha (wordEdge A p) w]
  rfl

/-- The literal upper mask on any physical body column. -/
theorem upperProjection_body (m : ℕ) (j : Fin (dimension d m)) (a : Option D.Index) (v : x.H.E) :
    upperProjection (partnerBody x d D m j a v) =
      if m = 0 ∨ boundary d m then 0 else partnerBody x d D m j a v := by
  by_cases ha : PartnerWalk.legal s m a
  · rw [partnerBody, dite_eq_left ha]
    let j₀ : PartnerBodyIndex d D := ⟨m,j,⟨a,ha⟩⟩
    change upperProjection (lp.single 2 j₀ v) = if m = 0 ∨ boundary d m then 0 else lp.single 2 j₀ v
    apply lp.ext
    funext i
    rw [upperProjection_apply_coord]
    by_cases hij : i = j₀
    · subst i
      by_cases ht : m = 0 ∨ boundary d m <;> simp [j₀,ht]
    · rw [lp.single_apply_ne _ _ _ hij]
      by_cases ht : m = 0 ∨ boundary d m
      · simp only [ite_eq_left ht, ite_self, lp.coeFn_zero, Pi.zero_apply]
      · simp only [ite_eq_right ht, ite_self, lp.single_apply_ne _ _ _ hij]
  · rw [partnerBody_invalid x d D m j a ha, zero_apply, map_zero]
    split <;> rfl

private theorem zeroSlot_body (m : ℕ) (j : Fin (dimension d m)) (a : Option D.Index) (v : x.H.E) :
    Z (H := H) (partnerBody x d D m j a v) =
      partnerBody x d D m j a (slotProjection x H d (· ≠ 1) v) := by
  by_cases ha : PartnerWalk.legal s m a
  · let j₀ : PartnerBodyIndex d D := ⟨m,j,⟨a,ha⟩⟩
    rw [partnerBody, dite_eq_left ha]
    apply lp.ext
    funext i
    change slotProjection x H d (· ≠ 1) (lp.single (E := fun _ : PartnerBodyIndex d D => x.H.E) 2 j₀ v i) =
      lp.single (E := fun _ : PartnerBodyIndex d D => x.H.E) 2 j₀ (slotProjection x H d (· ≠ 1) v) i
    by_cases hij : i = j₀
    · subst i
      simp only [lp.single_apply_self]
    · rw [lp.single_apply_ne _ _ _ hij, lp.single_apply_ne _ _ _ hij, map_zero]
  · rw [partnerBody_invalid x d D m j a ha, zero_apply, zero_apply, map_zero]

private def prefixOutput {m : ℕ} (a : Option D.Index)
    (w : (Y (F := F) (x := x) (H := H) G A E decay).slot.rem.E) (p : FinWord A m) :
    Aug (x := x) (d := d) (D := D) :=
  partnerBody x d D (target A p.1) p.2 (carried (s := s) m (target A p.1) a)
    (partnerPassedWord P G.spacing_pos (stationaryGatesWithExterior_decay G A E decay)
      (delivery (s := s) m (target A p.1) a) (slotWord A p.1) w)

private theorem delivered_zero_word {m : ℕ} (a : Option D.Index) (p : FinWord A m)
    (hp : (slotWord A p.1) = PartnerWalk.vacuumWord) :
    delivery (s := s) m (target A p.1) a = none := by
  have hv : p.1.val = 0 := congrArg Subtype.val hp
  have ht : target A p.1 = m := by simp [target, hv, index]
  have hc : ¬ PartnerWalk.crossing s m m := fun h => h.1.not_ge h.2
  simp [delivery, ht, hc]

private theorem zeroSlot_prefixOutput {m : ℕ} (a : Option D.Index)
    (w : (Y (F := F) (x := x) (H := H) G A E decay).slot.rem.E) (p : FinWord A m) :
    Z (H := H) (prefixOutput G A (P := P) E decay a w p) =
      if p.1.val = 0 then prefixOutput G A (P := P) E decay a w p else 0 := by
  unfold prefixOutput
  rw [zeroSlot_body]
  rw [partnerPassedWord_zeroSlot P G.spacing_pos (stationaryGatesWithExterior_decay G A E decay)
    (delivery (s := s) m (target A p.1) a) (slotWord A p.1) w]
  have he : slotWord A p.1 = PartnerWalk.vacuumWord ↔ p.1.val = 0 :=
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  by_cases hp : p.1.val = 0
  · rw [ite_eq_left hp, ite_eq_left ⟨he.mpr hp, delivered_zero_word A a p (he.mpr hp)⟩]
  · rw [ite_eq_right hp, ite_eq_right (fun h => hp (he.mp h.1)), map_zero]

/-- One strict augmented step consists of the exact original nonzero
word matrices restricted to off-terminal destinations. -/
theorem strict_step_column {m : ℕ} (hm : main d m ∨ lowRange d m)
    (j : Fin (dimension d m)) (a : Option D.Index) (ha : PartnerWalk.legal s m a)
    (w : (Y (F := F) (x := x) (H := H) G A E decay).slot.rem.E) :
    (1 - Z (H := H)) (upperStep G A K E hmargin decay
      (partnerBody x d D m j a ((Y G A E decay).slot.V PartnerWalk.vacuumWord w))) =
      ∑ p : FinWord A m,
        if p.1.val ≠ 0 ∧ ¬ (target A p.1 = 0 ∨ boundary d (target A p.1)) then
          wordColumn A (raw (F := F) G A E) m p.1 p.2 j • prefixOutput G A (P := P) E decay a w p
        else 0 := by
  change (1 - Z (H := H)) (upperProjection (U G A K E hmargin decay _)) = _
  rw [prefix_step_column G A K E hmargin decay hm j a ha w, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro p _
  change (1 - Z (H := H)) (upperProjection
    (wordColumn A (raw (F := F) G A E) m p.1 p.2 j • prefixOutput G A (P := P) E decay a w p)) = _
  rw [map_smul, map_smul]
  have hcut : upperProjection (prefixOutput G A (P := P) E decay a w p) =
      if target A p.1 = 0 ∨ boundary d (target A p.1) then 0 else prefixOutput G A (P := P) E decay a w p :=
    upperProjection_body _ _ _ _
  rw [hcut]
  by_cases ht : target A p.1 = 0 ∨ boundary d (target A p.1)
  · simp [ht]
  · rw [ite_eq_right ht]
    change _ • (prefixOutput G A (P := P) E decay a w p - Z (H := H) (prefixOutput G A (P := P) E decay a w p)) = _
    rw [zeroSlot_prefixOutput]
    by_cases hp : p.1.val = 0 <;> simp [ht,hp]

/-- Observing a zero word at a fixed upper level reads exactly the
ordinary vacuum matrix, with the spectator shifted once and its
partner label unchanged. -/
theorem firstZero_step_column {m : ℕ} (hm : main d m ∨ lowRange d m)
    (hupper : ¬ (m = 0 ∨ boundary d m))
    (j : Fin (dimension d m)) (a : Option D.Index) (ha : PartnerWalk.legal s m a)
    (w : (Y (F := F) (x := x) (H := H) G A E decay).slot.rem.E) :
    Z (H := H) (upperStep G A K E hmargin decay
      (partnerBody x d D m j a ((Y G A E decay).slot.V PartnerWalk.vacuumWord w))) =
      ∑ l : Fin (dimension d (target A (vacuumWord A m))),
        wordColumn A (raw (F := F) G A E) m (vacuumWord A m) l j •
        prefixOutput G A (P := P) E decay a w ⟨vacuumWord A m,l⟩ := by
  change Z (H := H) (upperProjection (U G A K E hmargin decay _)) = _
  rw [prefix_step_column G A K E hmargin decay hm j a ha w, map_sum, map_sum]
  rw [Fintype.sum_sigma]
  refine (Finset.sum_eq_single_of_mem (vacuumWord A m) (Finset.mem_univ _) ?_).trans ?_
  · intro p _ hp'
    apply Finset.sum_eq_zero
    intro l _
    change Z (H := H) (upperProjection
      (wordColumn A (raw (F := F) G A E) m p l j • prefixOutput G A (P := P) E decay a w ⟨p,l⟩)) = _
    rw [map_smul, map_smul]
    have hcut : upperProjection (prefixOutput G A (P := P) E decay a w ⟨p,l⟩) =
        if target A p = 0 ∨ boundary d (target A p) then 0 else prefixOutput G A (P := P) E decay a w ⟨p,l⟩ :=
      upperProjection_body _ _ _ _
    rw [hcut]
    split
    · rw [map_zero, smul_zero]
    · rw [zeroSlot_prefixOutput, ite_eq_right, smul_zero]
      exact fun h => hp' (Subtype.ext h)
  · apply Finset.sum_congr rfl
    intro l _
    let p : FinWord A m := ⟨vacuumWord A m,l⟩
    change Z (H := H) (upperProjection
      (wordColumn A (raw (F := F) G A E) m p.1 p.2 j • prefixOutput G A (P := P) E decay a w p)) = _
    rw [map_smul, map_smul]
    have hcut : upperProjection (prefixOutput G A (P := P) E decay a w p) =
        if target A p.1 = 0 ∨ boundary d (target A p.1) then 0 else prefixOutput G A (P := P) E decay a w p :=
      upperProjection_body _ _ _ _
    have he : target A p.1 = m := by simp [p,target,vacuumWord,index]
    rw [hcut, ite_eq_right (by simpa only [he] using hupper), zeroSlot_prefixOutput,
      ite_eq_left (show p.1.val = 0 from rfl)]

end QG.Scalar.Microscopic.StationaryExterior
