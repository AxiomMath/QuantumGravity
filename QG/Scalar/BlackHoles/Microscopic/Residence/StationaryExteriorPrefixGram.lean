import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorPrefixTree

/-! The augmented strict-prefix fields carry the ordinary prefix Gram.
Different partner labels remain orthogonal, whether seated in the
body or emitted in the unique crossing slot. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Topology InnerProductSpace ComplexConjugate Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic.StationaryExterior

set_option maxHeartbeats 800000

open StationaryFirstZeroTrace (Word target wordColumn slotWord vacuumWord UpperLevel Retained upperTree slotWord_injective)
open private prefixCoefficient from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroTrace
open private raw Y delivery carried prefixOutput delivered_zero_word from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorPrefixStep
open private Aug partnerLoad wordLoad from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorPrefixLoad
open private State advance prefixState loadState zeroPrefixColumn
  from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorPrefixTree
open private partnerBodyColumn from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerBodySum

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} {d : Mesh s} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
  {P : PartnerPorts.Data x H F d D}
variable (G : StationaryContactData d) (A : Allocation d) (K : StationaryPartnerDesign P)
  (E : ExteriorFallbackMargins d)
  (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
  (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
    ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))

private theorem advance_inner {m l : ℕ} (b : Retained A m) (e : Retained A l)
    (u : State (D := D) (x := x) (H := H) G A E decay m)
    (v : State (D := D) (x := x) (H := H) G A E decay l)
    (hb : PartnerWalk.disjointLines P b.val.val) (he : PartnerWalk.disjointLines P e.val.val) :
    ⟪(advance G A (P := P) E decay b u).remainder,
      (advance G A (P := P) E decay e v).remainder⟫_ℂ =
      if slotWord A b.val = slotWord A e.val ∧
        delivery (s := s) m (target A b.val) u.label = delivery (s := s) l (target A e.val) v.label
      then ⟪u.remainder,v.remainder⟫_ℂ else 0 :=
  partnerNextRemainder_inner P G.spacing_pos (stationaryGatesWithExterior_decay G A E decay)
    _ _ _ _ hb he u.remainder v.remainder u.past v.past

variable {initial : ℕ} (root : UpperLevel (d := d) initial)

private def separatedPrefix :
    (n : ℕ) → (upperTree A root).Node n → Prop
  | 0, _ => True
  | n + 1, p => separatedPrefix n p.1 ∧ PartnerWalk.disjointLines P p.2.val.val

include K in
private theorem prefixCoefficient_eq_zero_of_overlap
    (z : Fin (dimension d root.val) → ℂ) (n : ℕ) (p : (upperTree A root).Node n)
    (hp : ¬ separatedPrefix A (P := P) root n p) :
    prefixCoefficient A root (F := F) G E z n p = 0 := by
  induction n with
  | zero => exact (hp trivial).elim
  | succ n ih =>
      rcases p with ⟨p,b⟩
      let m := (upperTree A root).level n p
      change wordColumn A (raw (F := F) G A E) m.val b.val *ᵥ
        prefixCoefficient A root (F := F) G E z n p = 0
      by_cases hb : PartnerWalk.disjointLines P b.val.val
      · rw [ih p (fun h => hp ⟨h,hb⟩), Matrix.mulVec_zero]
      · rw [wordColumn_zero_of_partner_overlap G A K E m.property.2.1 b.val hb, Matrix.zero_mulVec]

private theorem separatedPrefix_inner_ne
    (u v : State (D := D) (x := x) (H := H) G A E decay root.val)
    (n : ℕ) (p q : (upperTree A root).Node n) (h : p ≠ q)
    (hp : separatedPrefix A (P := P) root n p) (hq : separatedPrefix A (P := P) root n q) :
    ⟪(prefixState G A (P := P) E decay root u n p).remainder,
      (prefixState G A (P := P) E decay root v n q).remainder⟫_ℂ = 0 := by
  induction n with
  | zero => exact (h ((upperTree A root).root_unique.elim p q)).elim
  | succ n ih =>
    rcases p with ⟨p,b⟩
    rcases q with ⟨q,e⟩
    let r := prefixState G A (P := P) E decay root u n p
    let w := prefixState G A (P := P) E decay root v n q
    change ⟪(advance G A (P := P) E decay b r).remainder,
      (advance G A (P := P) E decay e w).remainder⟫_ℂ = 0
    rw [advance_inner G A E decay b e r w hp.2 hq.2]
    split
    next he =>
      have hpq : p ≠ q := by
        intro hpq
        subst q
        have hbe : b = e := Subtype.ext (slotWord_injective A _ he.1)
        subst e
        exact h rfl
      exact ih p q hpq hp.1 hq.1
    next => rfl

private theorem same_label_prefix_gram
    (u v : State (D := D) (x := x) (H := H) G A E decay root.val) (huv : u.label = v.label)
    (n : ℕ) (p : (upperTree A root).Node n)
    (hp : separatedPrefix A (P := P) root n p) :
    let r := prefixState G A (P := P) E decay root u n p
    let w := prefixState G A (P := P) E decay root v n p
    r.label = w.label ∧ ⟪r.remainder,w.remainder⟫_ℂ = ⟪u.remainder,v.remainder⟫_ℂ := by
  induction n with
  | zero => exact ⟨huv,rfl⟩
  | succ n ih =>
    rcases p with ⟨p,b⟩
    let r := prefixState G A (P := P) E decay root u n p
    let w := prefixState G A (P := P) E decay root v n p
    have h := ih p hp.1
    change (advance G A (P := P) E decay b r).label =
      (advance G A (P := P) E decay b w).label ∧
      ⟪(advance G A (P := P) E decay b r).remainder,
        (advance G A (P := P) E decay b w).remainder⟫_ℂ = _
    constructor
    · exact congrArg (carried (s := s) _ _) h.1
    · rw [advance_inner G A E decay b b r w hp.2 hp.2,
        ite_eq_left ⟨rfl, congrArg (delivery (s := s) _ _) h.1⟩]
      exact h.2

private theorem diff_label_prefix_gram
    (u v : State (D := D) (x := x) (H := H) G A E decay root.val) (huv : u.label ≠ v.label)
    (n : ℕ) (p : (upperTree A root).Node n)
    (hp : separatedPrefix A (P := P) root n p) :
    let r := prefixState G A (P := P) E decay root u n p
    let w := prefixState G A (P := P) E decay root v n p
    r.label ≠ w.label ∨ ⟪r.remainder,w.remainder⟫_ℂ = 0 := by
  induction n with
  | zero => exact Or.inl huv
  | succ n ih =>
    rcases p with ⟨p,b⟩
    let m := (upperTree A root).level n p
    let r := prefixState G A (P := P) E decay root u n p
    let w := prefixState G A (P := P) E decay root v n p
    change (advance G A (P := P) E decay b r).label ≠
      (advance G A (P := P) E decay b w).label ∨
      ⟪(advance G A (P := P) E decay b r).remainder,
        (advance G A (P := P) E decay b w).remainder⟫_ℂ = 0
    rcases ih p hp.1 with hl | hg
    · by_cases hcross : PartnerWalk.crossing s m.val (target A b.val)
      · right
        rw [advance_inner G A E decay b b r w hp.2 hp.2]
        change (if slotWord A b.val = slotWord A b.val ∧
          delivery (s := s) m.val (target A b.val) r.label =
            delivery (s := s) m.val (target A b.val) w.label then
          ⟪r.remainder,w.remainder⟫_ℂ else 0) = 0
        simp only [delivery, ite_eq_left hcross, true_and, eq_self]
        exact ite_eq_right hl
      · left
        change carried (s := s) m.val (target A b.val) r.label ≠ carried (s := s) m.val (target A b.val) w.label
        simpa only [carried, ite_eq_right hcross] using hl
    · right
      rw [advance_inner G A E decay b b r w hp.2 hp.2, hg]
      split <;> rfl

private theorem partnerLoad_orthogonal {m l : ℕ} {a b : Option D.Index}
    (z : Fin (dimension d m) → ℂ) (t : Fin (dimension d l) → ℂ)
    (u v : x.H.E) (h : a ≠ b ∨ ⟪u,v⟫_ℂ = 0) :
    ⟪partnerLoad m a z u, partnerLoad l b t v⟫_ℂ = 0 := by
  simp only [partnerLoad, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
  by_cases he : (m,i.val,a) = (l,j.val,b)
  · obtain ⟨rfl,he⟩ := Prod.mk.inj he
    obtain ⟨hij,rfl⟩ := Prod.mk.inj he
    obtain rfl := Fin.ext hij
    have hu := h.resolve_left (fun hn => hn rfl)
    by_cases ha : PartnerWalk.legal s m a
    · rw [partnerBody, dite_eq_left ha]
      have hh := (partnerBodyColumn x d D ⟨m,i,⟨a,ha⟩⟩).inner_map_map u v
      rw [show ⟪(partnerBodyColumn x d D ⟨m,i,⟨a,ha⟩⟩).toContinuousLinearMap u,
          (partnerBodyColumn x d D ⟨m,i,⟨a,ha⟩⟩).toContinuousLinearMap v⟫_ℂ = 0 from hh.trans hu,
        mul_zero, mul_zero]
    · rw [partnerBody_invalid x d D m i a ha, zero_apply, zero_apply, inner_zero_left, mul_zero, mul_zero]
  · rw [partnerBody_separate x d D m l i j a b he, mul_zero, mul_zero]

private theorem partnerLoad_inner_same (m : ℕ) (a : Option D.Index)
    (ha : PartnerWalk.legal s m a) (z t : Fin (dimension d m) → ℂ) (u v : x.H.E) :
    ⟪partnerLoad m a z u, partnerLoad m a t v⟫_ℂ =
      (∑ i, conj (z i) * t i) * ⟪u,v⟫_ℂ := by
  simp only [partnerLoad, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single j]
  · rw [partnerBody, dite_eq_left ha]
    have h := (partnerBodyColumn x d D ⟨m,j,⟨a,ha⟩⟩).inner_map_map u v
    rw [show ⟪(partnerBodyColumn x d D ⟨m,j,⟨a,ha⟩⟩).toContinuousLinearMap u,
        (partnerBodyColumn x d D ⟨m,j,⟨a,ha⟩⟩).toContinuousLinearMap v⟫_ℂ = ⟪u,v⟫_ℂ from h]
    ring
  · intro i _ hij
    rw [partnerBody_separate x d D m m i j a a
      (fun he => hij (Fin.ext (congrArg (fun b : ℕ × ℕ × Option D.Index => b.2.1) he))) u v,
      mul_zero, mul_zero]
  · simp

private theorem zeroPrefixColumn_eq_load
    (u : State (D := D) (x := x) (H := H) G A E decay root.val)
    (z : Fin (dimension d root.val) → ℂ) (n : ℕ) (p : (upperTree A root).Node n) :
    let m := (upperTree A root).level n p
    let v := prefixState G A (P := P) E decay root u n p
    let y := prefixCoefficient A root (F := F) G E z n p
    let b := vacuumWord A m.val
    zeroPrefixColumn G A (P := P) E decay root u z n p =
      partnerLoad (target A b) v.label (wordColumn A (raw (F := F) G A E) m.val b *ᵥ y)
        (visitFree d x ((Y G A E decay).slot.V PartnerWalk.vacuumWord v.remainder)) := by
  let m := (upperTree A root).level n p
  let v := prefixState G A (P := P) E decay root u n p
  let y := prefixCoefficient A root (F := F) G E z n p
  let b := vacuumWord A m.val
  change wordLoad G A (P := P) E decay v.label v.remainder b _ = partnerLoad (target A b) v.label _ _
  have he : target A b = m.val := by simp [b,target,vacuumWord,index]
  have hc : ¬ PartnerWalk.crossing s m.val (target A b) := by
    rw [he]
    exact fun h => h.1.not_ge h.2
  have hw : slotWord A b = PartnerWalk.vacuumWord := Subtype.ext rfl
  unfold wordLoad partnerLoad
  apply Finset.sum_congr rfl
  intro j _
  unfold prefixOutput
  change _ • partnerBody x d D (target A b) j (carried (s := s) m.val (target A b) v.label)
    (partnerPassedWord P G.spacing_pos (stationaryGatesWithExterior_decay G A E decay)
      (delivery (s := s) m.val (target A b) v.label) (slotWord A b) v.remainder) = _
  rw [carried, delivery, ite_eq_right hc, ite_eq_right hc, hw]
  rfl

include K in
private theorem zeroPrefixColumn_eq_zero_of_overlap
    (u : State (D := D) (x := x) (H := H) G A E decay root.val)
    (z : Fin (dimension d root.val) → ℂ) (n : ℕ) (p : (upperTree A root).Node n)
    (hp : ¬ separatedPrefix A (P := P) root n p) :
    zeroPrefixColumn G A (P := P) E decay root u z n p = 0 := by
  rw [zeroPrefixColumn_eq_load G A E decay root u z n p,
    prefixCoefficient_eq_zero_of_overlap G A K E root z n p hp, Matrix.mulVec_zero]
  simp [partnerLoad]

include K in
private theorem zeroPrefixColumn_inner_ne
    (u v : State (D := D) (x := x) (H := H) G A E decay root.val)
    (z t : Fin (dimension d root.val) → ℂ) (n : ℕ) (p q : (upperTree A root).Node n)
    (hpq : p ≠ q ∨ u.label ≠ v.label) :
    ⟪zeroPrefixColumn G A (P := P) E decay root u z n p,
      zeroPrefixColumn G A (P := P) E decay root v t n q⟫_ℂ = 0 := by
  by_cases hp : separatedPrefix A (P := P) root n p
  · by_cases hq : separatedPrefix A (P := P) root n q
    · rw [zeroPrefixColumn_eq_load G A E decay root u z n p, zeroPrefixColumn_eq_load G A E decay root v t n q]
      apply partnerLoad_orthogonal
      rcases hpq with hpq | huv
      · right
        rw [(visitFree d x).inner_map_map, ((Y G A E decay).slot.V PartnerWalk.vacuumWord).inner_map_map]
        exact separatedPrefix_inner_ne G A E decay root u v n p q hpq hp hq
      · by_cases he : p = q
        · subst q
          apply (diff_label_prefix_gram G A E decay root u v huv n p hp).imp id
          intro h
          rw [(visitFree d x).inner_map_map, ((Y G A E decay).slot.V PartnerWalk.vacuumWord).inner_map_map]
          exact h
        · right
          rw [(visitFree d x).inner_map_map, ((Y G A E decay).slot.V PartnerWalk.vacuumWord).inner_map_map]
          exact separatedPrefix_inner_ne G A E decay root u v n p q he hp hq
    · rw [zeroPrefixColumn_eq_zero_of_overlap G A K E decay root v t n q hq, inner_zero_right]
  · rw [zeroPrefixColumn_eq_zero_of_overlap G A K E decay root u z n p hp, inner_zero_left]

private abbrev zeroPrefixCoefficient (z : Fin (dimension d root.val) → ℂ)
    (n : ℕ) (p : (upperTree A root).Node n) :=
  let m := ((upperTree A root).level n p).val
  wordColumn A (raw (F := F) G A E) m (vacuumWord A m) *ᵥ
    prefixCoefficient A root (F := F) G E z n p

include K in
private theorem zeroPrefixColumn_inner_same
    (u v : State (D := D) (x := x) (H := H) G A E decay root.val) (huv : u.label = v.label)
    (z t : Fin (dimension d root.val) → ℂ) (n : ℕ) (p : (upperTree A root).Node n) :
    ⟪zeroPrefixColumn G A (P := P) E decay root u z n p,
      zeroPrefixColumn G A (P := P) E decay root v t n p⟫_ℂ =
      (∑ i, conj (zeroPrefixCoefficient G A (F := F) E root z n p i) *
        zeroPrefixCoefficient G A (F := F) E root t n p i) * ⟪u.remainder,v.remainder⟫_ℂ := by
  by_cases hp : separatedPrefix A (P := P) root n p
  · rw [zeroPrefixColumn_eq_load G A E decay root u z n p,
      zeroPrefixColumn_eq_load G A E decay root v t n p]
    let m := (upperTree A root).level n p
    let r := prefixState G A (P := P) E decay root u n p
    let w := prefixState G A (P := P) E decay root v n p
    have h := same_label_prefix_gram G A E decay root u v huv n p hp
    change r.label = w.label ∧ ⟪r.remainder,w.remainder⟫_ℂ = _ at h
    have hm : target A (vacuumWord A m.val) = m.val := by simp [target,vacuumWord,index]
    have hl : PartnerWalk.legal s (target A (vacuumWord A m.val)) r.label := hm.symm ▸ r.legal
    rw [← h.1, partnerLoad_inner_same _ _ hl, (visitFree d x).inner_map_map,
      ((Y G A E decay).slot.V PartnerWalk.vacuumWord).inner_map_map, h.2]
  · rw [zeroPrefixColumn_eq_zero_of_overlap G A K E decay root u z n p hp, inner_zero_left]
    simp [zeroPrefixCoefficient, prefixCoefficient_eq_zero_of_overlap G A K E root z n p hp,
      Matrix.mulVec_zero]

/-- The record Gram of the actual first-zero columns on a fixed
starting body level, including coherent body and partner inputs. -/
theorem firstUpperZero_prefix_gram
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (u v : State (D := D) (x := x) (H := H) G A E decay root.val)
    (z t : Fin (dimension d root.val) → ℂ) (n : ℕ) :
    ⟪firstUpperZero G A K E hmargin decay (loadState G A E decay z u) n,
      firstUpperZero G A K E hmargin decay (loadState G A E decay t v) n⟫_ℂ =
      if u.label = v.label then
        ∑ p : (upperTree A root).Node n,
          (∑ i, conj (zeroPrefixCoefficient G A (F := F) E root z n p i) *
            zeroPrefixCoefficient G A (F := F) E root t n p i) * ⟪u.remainder,v.remainder⟫_ℂ
      else 0 := by
  rw [firstUpperZero_prefix_sum G A K E hmargin decay root hsep u z n,
    firstUpperZero_prefix_sum G A K E hmargin decay root hsep v t n, inner_sum]
  simp only [sum_inner]
  by_cases h : u.label = v.label
  · rw [ite_eq_left h]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.sum_eq_single q]
    · exact zeroPrefixColumn_inner_same G A K E decay root u v h z t n q
    · intro p _ hpq
      exact zeroPrefixColumn_inner_ne G A K E decay root u v z t n p q (Or.inl hpq)
    · simp
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun q _ =>
      Finset.sum_eq_zero fun p _ => zeroPrefixColumn_inner_ne G A K E decay root u v z t n p q (Or.inr h)

end QG.Scalar.Microscopic.StationaryExterior
