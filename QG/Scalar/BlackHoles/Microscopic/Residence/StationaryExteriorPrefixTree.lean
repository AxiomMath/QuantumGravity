import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorPrefixLoad

/-! Augmented strict prefixes use the same physical body coefficients
as the ordinary stationary tree. Each prefix carries the partner
only until its first lowering across the threshold. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Topology InnerProductSpace ComplexConjugate Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic.StationaryExterior

open StationaryFirstZeroTrace (Word target wordColumn slotWord vacuumWord UpperLevel Retained upperTree target_lt)
open private Body from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorTerminalTail
open private Z upperStep from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorFirstZero
open private prefixCoefficient from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroTrace
open private raw Y delivery carried prefixOutput from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorPrefixStep
open private Aug Remainder partnerLoad wordLoad carried_legal from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorPrefixLoad

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} {d : Mesh s} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
  {P : PartnerPorts.Data x H F d D}
variable (G : StationaryContactData d) (A : Allocation d) (K : StationaryPartnerDesign P)
  (E : ExteriorFallbackMargins d)
  (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
  (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
    ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))

/-- One augmented prefix at a given body level, with its legal
partner label and the spectator in the original positive past. -/
structure HistoryState (m : ℕ) where
  label : Option D.Index
  legal : PartnerWalk.legal s m label
  remainder : Remainder (x := x) (H := H) G A E decay
  past : (Y G A E decay).slot.V PartnerWalk.vacuumWord remainder ∈ visitSlotSpace x H d (1 ≤ ·)

private abbrev State (m : ℕ) := HistoryState (D := D) (x := x) (H := H) G A E decay m

private def advance {m : ℕ} (b : Retained A m) (u : State (D := D) (x := x) (H := H) G A E decay m) :
    State (D := D) (x := x) (H := H) G A E decay (target A b.val) :=
  let a := delivery (s := s) m (target A b.val) u.label
  let ν := slotWord A b.val
  let hdecay := stationaryGatesWithExterior_decay G A E decay
  let v := partnerNextRemainder P G.spacing_pos hdecay a ν u.remainder u.past
  ⟨carried (s := s) m (target A b.val) u.label,
    carried_legal G (target_lt A b.val b.property.1).le _ u.legal,
    v.val, v.property.symm ▸ partnerPassedWord_past P G.spacing_pos hdecay a ν u.remainder u.past⟩

variable {initial : ℕ} (root : UpperLevel (d := d) initial)

private def prefixState (u : State (D := D) (x := x) (H := H) G A E decay root.val) :
    (n : ℕ) → (p : (upperTree A root).Node n) →
      State (D := D) (x := x) (H := H) G A E decay ((upperTree A root).level n p).val
  | 0, _ => u
  | n + 1, p => advance G A (P := P) E decay p.2 (prefixState u n p.1)

private abbrev loadState {m : ℕ}
    (z : Fin (dimension d m) → ℂ) (u : State (D := D) (x := x) (H := H) G A E decay m) :=
  partnerLoad m u.label z ((Y G A E decay).slot.V PartnerWalk.vacuumWord u.remainder)

private theorem loadState_advance {m : ℕ}
    (u : State (D := D) (x := x) (H := H) G A E decay m)
    (b : Retained A m) (z : Fin (dimension d (target A b.val)) → ℂ) :
    loadState G A E decay z (advance G A (P := P) E decay b u) =
      wordLoad G A (P := P) E decay u.label u.remainder b.val z := by
  unfold loadState partnerLoad wordLoad
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  change partnerBody x d D (target A b.val) j (carried (s := s) m (target A b.val) u.label)
    ((Y G A E decay).slot.V PartnerWalk.vacuumWord
      (advance G A (P := P) E decay b u).remainder) = prefixOutput G A (P := P) E decay u.label u.remainder ⟨b.val,j⟩
  rw [show (Y G A E decay).slot.V PartnerWalk.vacuumWord (advance G A (P := P) E decay b u).remainder =
      partnerPassedWord P G.spacing_pos (stationaryGatesWithExterior_decay G A E decay)
        (delivery (s := s) m (target A b.val) u.label) (slotWord A b.val) u.remainder from
    (partnerNextRemainder P G.spacing_pos (stationaryGatesWithExterior_decay G A E decay)
      (delivery (s := s) m (target A b.val) u.label) (slotWord A b.val) u.remainder u.past).property]
  rfl

private def strictPrefixColumn (u : State (D := D) (x := x) (H := H) G A E decay root.val)
    (z : Fin (dimension d root.val) → ℂ) (n : ℕ) (p : (upperTree A root).Node n) :
    Aug (x := x) (d := d) (D := D) :=
  loadState G A E decay (prefixCoefficient A root (F := F) G E z n p)
    (prefixState G A (P := P) E decay root u n p)

/-- The installed strict augmented column decomposes along the
original finite ordinary prefix tree at every visit. -/
theorem strictUpper_prefix_sum
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (u : State (D := D) (x := x) (H := H) G A E decay root.val)
    (z : Fin (dimension d root.val) → ℂ) (n : ℕ) :
    strictUpper G A K E hmargin decay (loadState G A E decay z u) n =
      ∑ p : (upperTree A root).Node n, strictPrefixColumn G A (P := P) E decay root u z n p := by
  induction n with
  | zero =>
      let p : (upperTree A root).Node 0 := PUnit.unit
      rw [Finset.sum_eq_single p]
      · change upperProjection (partnerLoad root.val u.label z _) = partnerLoad root.val u.label z _
        simp only [partnerLoad, map_sum, map_smul]
        apply Finset.sum_congr rfl
        intro j _
        exact congrArg (fun w : Aug (x := x) (d := d) (D := D) => z j • w)
          ((upperProjection_body root.val j u.label _).trans (ite_eq_right root.property.2.2))
      · intro q _ hq
        exact (hq ((upperTree A root).root_unique.elim q p)).elim
      · simp
  | succ n ih =>
      change (1 - Z (H := H)) (upperStep G A K E hmargin decay (strictUpper G A K E hmargin decay
        (loadState G A E decay z u) n)) = _
      rw [ih, map_sum, map_sum]
      let e : (upperTree A root).Node (n + 1) ≃
          (Σ p : (upperTree A root).Node n, Retained A ((upperTree A root).level n p).val) := Equiv.refl _
      have he : (∑ q : (upperTree A root).Node (n + 1),
          strictPrefixColumn G A (P := P) E decay root u z (n + 1) q) =
          ∑ q, strictPrefixColumn G A (P := P) E decay root u z (n + 1) (e.symm q) :=
        Fintype.sum_equiv e _ _ (fun q => by rw [e.symm_apply_apply])
      rw [he, Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro p _
      let m := (upperTree A root).level n p
      let v := prefixState G A (P := P) E decay root u n p
      let y := prefixCoefficient A root (F := F) G E z n p
      change (1 - Z (H := H)) (upperStep G A K E hmargin decay (loadState G A E decay y v)) = _
      rw [strict_retained_load G A K E hmargin decay m hsep v.label v.legal y v.remainder]
      apply Finset.sum_congr rfl
      intro b _
      exact (loadState_advance G A (P := P) E decay v b _).symm

private def zeroPrefixColumn (u : State (D := D) (x := x) (H := H) G A E decay root.val)
    (z : Fin (dimension d root.val) → ℂ) (n : ℕ) (p : (upperTree A root).Node n) :
    Aug (x := x) (d := d) (D := D) :=
  let m := (upperTree A root).level n p
  let v := prefixState G A (P := P) E decay root u n p
  let y := prefixCoefficient A root (F := F) G E z n p
  wordLoad G A (P := P) E decay v.label v.remainder (vacuumWord A m.val)
    (wordColumn A (raw (F := F) G A E) m.val (vacuumWord A m.val) *ᵥ y)

/-- The augmented first-zero column reads the same zero-word matrix
on every surviving strict prefix. -/
theorem firstUpperZero_prefix_sum
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (u : State (D := D) (x := x) (H := H) G A E decay root.val)
    (z : Fin (dimension d root.val) → ℂ) (n : ℕ) :
    firstUpperZero G A K E hmargin decay (loadState G A E decay z u) n =
      ∑ p : (upperTree A root).Node n, zeroPrefixColumn G A (P := P) E decay root u z n p := by
  unfold firstUpperZero
  rw [strictUpper_prefix_sum G A K E hmargin decay root hsep u z n, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro p _
  let m := (upperTree A root).level n p
  let v := prefixState G A (P := P) E decay root u n p
  let y := prefixCoefficient A root (F := F) G E z n p
  exact firstZero_load G A K E hmargin decay m v.label v.legal y v.remainder

end QG.Scalar.Microscopic.StationaryExterior
