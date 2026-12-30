import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightTaggedOperatorBounds
import QG.Scalar.BlackHoles.Records.OpticalTransport.VaryingInletFlight

/-! The stock, guide, counter and rotor tags attached to a field opening. -/

noncomputable section

set_option maxHeartbeats 1600000

open Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven QG.Canonical.RelayBank QG.Canonical.CompactModes

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t}
variable {E : Base x d R} {T : Ports E t} {Tape₀ : Tape} {D₀ : Receiver t L Tape₀}
variable {Y : Engine E} {Z : PortBank T} {U : Lines Y D₀} {counter : Spectrum U.other}
variable {digit : ℕ → U.other.E} {J : Registers Z U counter digit} {u : t.Port} {q : ℝ}
variable {κ : Type} {guide : ℕ → U.guides.E}

/-- Labels of the unchanged physical factors of an incoming or outgoing
field defect. The final tag indexes the remaining physical spectators. -/
structure FlightOpeningTag (t : Schedule F d R s₀) (κ : Type) where
  armed : Bool
  loan : Bool
  stock : PortOccupations t
  digit : Fin (s₀ + 1)
  guideCount : ℕ
  guideTail : ℕ
  spectatorTag : κ

/-- The actual stock and guide coordinates in which a field defect sits.
Remaining tags must be backed by orthogonality in the guide remainder,
registered spectator or rotor. -/
structure FlightOpeningPlacement (J : Registers Z U counter digit) (B : Guide U u q guide) (κ : Type) where
  remainder : FlightOpeningTag t κ → B.rem.E
  rest : FlightOpeningTag t κ → J.rest.E
  rotor : κ → E.frame.body.E
  guideTail : ∀ r, B.remainder r.guideTail (remainder r) = remainder r
  spectatorsSeparated : ∀ r s, r.spectatorTag ≠ s.spectatorTag →
    (⟪remainder r, remainder s⟫_ℂ * ⟪rest r, rest s⟫_ℂ) *
      ⟪rotor r.spectatorTag, rotor s.spectatorTag⟫_ℂ = 0

namespace FlightOpeningPlacement

variable {B : Guide U u q guide} (P : FlightOpeningPlacement J B κ)

def guideColumn (r : FlightOpeningTag t κ) : U.guides.E :=
  B.V r.guideCount (P.remainder r)

def spectator (r : FlightOpeningTag t κ) : Z.spectators.E :=
  J.slots.V r.digit (J.split.pair (P.guideColumn r) (P.rest r))

def internal (r : FlightOpeningTag t κ) : E.internal.E :=
  Z.sector r.armed r.loan r.stock (P.spectator r)

def put (r : FlightOpeningTag t κ) : x.H.E →L[ℂ] E.kit.H.E :=
  E.placed.toLinearIsometry.toContinuousLinearMap.comp
    (pairWith E.kit.split (E.extras.pair (P.internal r) (P.rotor r.spectatorTag)))

theorem put_apply (r : FlightOpeningTag t κ) (v : x.H.E) :
    P.put r v = placed E v (P.internal r) (P.rotor r.spectatorTag) := rfl

theorem put_norm (r : FlightOpeningTag t κ) (v : x.H.E) :
    ‖P.put r v‖ = ‖v‖ * (‖P.remainder r‖ * ‖P.rest r‖ * ‖P.rotor r.spectatorTag‖) := by
  rw [P.put_apply]
  simp only [placed, internal, spectator, guideColumn, LinearIsometryEquiv.norm_map,
    LinearIsometry.norm_map, pairNorm]

private theorem guideColumn_separated {r s : FlightOpeningTag t κ}
    (h : (r.guideCount, r.guideTail) ≠ (s.guideCount, s.guideTail)) :
    ⟪P.guideColumn r, P.guideColumn s⟫_ℂ = 0 := by
  by_cases hk : r.guideCount = s.guideCount
  · let N := U.number u
    have htail : r.guideTail ≠ s.guideTail := fun ht => h (Prod.ext hk ht)
    have hne : r.guideCount + r.guideTail ≠ s.guideCount + s.guideTail := by omega
    have hr : N.P {((r.guideCount + r.guideTail : ℕ) : ℝ)} (P.guideColumn r) = P.guideColumn r := by
      rw [guideColumn, B.whole, P.guideTail]
    have hs : N.P {((s.guideCount + s.guideTail : ℕ) : ℝ)} (P.guideColumn s) = P.guideColumn s := by
      rw [guideColumn, B.whole, P.guideTail]
    have hzero := wholeCountSector_disjoint N hne
    calc
      _ = ⟪N.P {((r.guideCount + r.guideTail : ℕ) : ℝ)} (P.guideColumn r),
        N.P {((s.guideCount + s.guideTail : ℕ) : ℝ)} (P.guideColumn s)⟫_ℂ := by rw [hr, hs]
      _ = ⟪P.guideColumn r, (N.P {((r.guideCount + r.guideTail : ℕ) : ℝ)} *
          N.P {((s.guideCount + s.guideTail : ℕ) : ℝ)}) (P.guideColumn s)⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right,
          (wholeCountSector_star N _).isSelfAdjoint.adjoint_eq]
        rfl
      _ = 0 := by simp only [hzero, zero_apply, inner_zero_right]
  · exact B.orthogonal _ _ hk _ _

/-- Distinct literal output tags give orthogonal placed field ranges.
The field vectors in these ranges can be arbitrary comparison defects. -/
theorem put_separated {r s : FlightOpeningTag t κ} (h : r ≠ s) (v w : x.H.E) :
    ⟪P.put r v, P.put s w⟫_ℂ = 0 := by
  rw [P.put_apply, P.put_apply]
  simp only [placed, E.placed.inner_map_map, E.kit.split.inner, E.extras.inner]
  by_cases hr : (r.armed, r.loan, r.stock) = (s.armed, s.loan, s.stock)
  · have ha : r.armed = s.armed := congrArg Prod.fst hr
    have hl : r.loan = s.loan := congrArg (fun p => p.2.1) hr
    have hs : r.stock = s.stock := congrArg (fun p => p.2.2) hr
    simp only [internal, ha, hl, hs, LinearIsometry.inner_map_map]
    by_cases hd : r.digit = s.digit
    · simp only [spectator, hd, LinearIsometry.inner_map_map, J.split.inner]
      by_cases hg : (r.guideCount, r.guideTail) = (s.guideCount, s.guideTail)
      · have hcount : r.guideCount = s.guideCount := congrArg Prod.fst hg
        have htail : r.guideTail = s.guideTail := congrArg Prod.snd hg
        have hrest : r.spectatorTag ≠ s.spectatorTag := by
          intro he
          apply h
          cases r
          cases s
          simp_all only [Prod.mk.injEq]
        simp only [guideColumn, hcount, LinearIsometry.inner_map_map,
          P.spectatorsSeparated r s hrest, mul_zero]
      · rw [P.guideColumn_separated hg, zero_mul, zero_mul, mul_zero]
    · rw [spectator, spectator, J.slots.orthogonal _ _ hd, zero_mul, mul_zero]
  · rw [internal, internal, Z.separated _ _ _ _ _ _ _ _ hr, zero_mul, mul_zero]

variable {α : Type} [Fintype α]

/-- Linear synthesis of arbitrary field columns in the given tagged slots. -/
def synthesize (tag : α → FlightOpeningTag t κ) (column : α → x.H.E) :
    (Register α).E →L[ℂ] E.kit.H.E :=
  ((EuclideanSpace.basisFun α ℂ).toBasis.constr ℂ (fun i => P.put (tag i) (column i))).toContinuousLinearMap

theorem synthesize_ket (tag : α → FlightOpeningTag t κ) (column : α → x.H.E) (i : α) :
    P.synthesize tag column (ket i) = P.put (tag i) (column i) :=
  (EuclideanSpace.basisFun α ℂ).toBasis.constr_basis ℂ _ i

/-- For each physical tag, estimate the coherent sum in the original
number graph. The only loss is the number of allowed active slots under
the square root, even when the full chart contains many spectator words. -/
theorem compactOpeningDifference_norm_le {δ b : ℝ} (C : Control x δ) (hδ : 0 ≤ δ) (hb : 0 ≤ b)
    {m : ℕ} (tag : α → FlightOpeningTag t κ) (slot : α → Fin m) (column : α → x.H.E)
    (hunit : ∀ r, ‖P.remainder r‖ * ‖P.rest r‖ * ‖P.rotor r.spectatorTag‖ ≤ 1)
    (hgraph : ∀ (a : α → ℂ) r k, ∃ K : ℝ,
      numberGraph x (∑ i ∈ flightTagFiber tag slot r k, a i • column i) K ∧
        K ≤ b * Real.sqrt (∑ i ∈ flightTagFiber tag slot r k, ‖a i‖ ^ 2)) :
    ‖P.synthesize tag (fun i => C.put (column i)) - P.synthesize tag (fun i => x.J (column i))‖ ≤
      Real.sqrt m * (δ * b) := by
  let D := P.synthesize tag (fun i => C.put (column i)) - P.synthesize tag (fun i => x.J (column i))
  have hdiff (i : α) : D (ket i) = P.put (tag i) (C.put (column i) - x.J (column i)) := by
    change P.synthesize tag (fun j => C.put (column j)) (ket i) -
      P.synthesize tag (fun j => x.J (column j)) (ket i) = _
    rw [P.synthesize_ket, P.synthesize_ket, map_sub]
  apply flightTaggedOperator_norm_le tag slot D (mul_nonneg hδ hb)
  · intro i j hij
    rw [hdiff i, hdiff j]
    exact P.put_separated hij _ _
  · intro a r k
    let s := flightTagFiber tag slot r k
    let v := ∑ i ∈ s, a i • column i
    obtain ⟨K, hK, hbK⟩ := hgraph a r k
    have hsum : (∑ i ∈ s, a i • D (ket i)) = P.put r (C.put v - x.J v) := by
      simp only [v, map_sub, map_sum, map_smul, ← Finset.sum_sub_distrib, ← smul_sub]
      apply Finset.sum_congr rfl
      intro i hi
      have ht : tag i = r := ((Finset.mem_filter.mp hi).2).1
      rw [hdiff i, ht, map_sub]
    rw [hsum, put_norm]
    have hc : ‖C.put v - x.J v‖ ≤ δ * K := by
      change ‖x.J (C.V v) - x.J v‖ ≤ _
      rw [← x.J.map_sub, x.J.norm_map]
      exact (C.close v K hK).1
    calc
      _ ≤ ‖C.put v - x.J v‖ * 1 := mul_le_mul_of_nonneg_left (hunit r) (norm_nonneg _)
      _ ≤ δ * K := by rw [mul_one]; exact hc
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hbK hδ

end FlightOpeningPlacement

variable {ι : Type} [Fintype ι]

/-- On the written-label chart, the active field slot has at most
`cap + 1` possibilities, independent of the number of other occupations. -/
def varyingInletOpeningSlot (i : ι) (cap : ℕ) (z : VaryingInletLabel t ι cap) : Fin (cap + 1) :=
  ⟨z.val.word i, Nat.lt_succ_of_le ((z.val.component_le_word i).trans (z.val.word_le_total.trans z.property))⟩

end QG.Scalar.Records
