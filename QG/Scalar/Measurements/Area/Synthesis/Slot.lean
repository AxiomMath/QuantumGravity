import QG.Scalar.Measurements.Area.Synthesis.MeshAssembly
import QG.Scalar.Measurements.Area.Synthesis.MeshMarked
import Mathlib.Data.Nat.Choose.Bounds

/-! Finite choices of a left factor or a mixed pair for each occurrence
of the target linear white coordinate. -/

noncomputable section

open Finset

namespace QG.Scalar.Measurements.Area.Synthesis

abbrev SlotChoice (k n : ℕ) := Fin k → Option (Fin n)
abbrev SlotLeg (k : ℕ) := Fin k × Bool

def selectedSlots {k n : ℕ} (ν : SlotChoice k n) : Finset (Fin k) :=
  univ.filter fun i => (ν i).isSome

def slotPair {k : ℕ} (i : Fin k) : Finset (SlotLeg k) :=
  {(i, false), (i, true)}

theorem slotPair_card {k : ℕ} (i : Fin k) : (slotPair i).card = 2 :=
  card_eq_two.mpr ⟨(i, false), (i, true), by simp, rfl⟩

theorem slotPair_mem {k : ℕ} (i : Fin k) (a : SlotLeg k) :
    a ∈ slotPair i ↔ a.1 = i := by
  obtain ⟨j, b⟩ := a
  cases b <;> simp [slotPair]

theorem slotPair_injective {k : ℕ} : Function.Injective (slotPair (k := k)) := by
  intro i j h
  have hi : (i, false) ∈ slotPair i := (slotPair_mem i _).mpr rfl
  rw [h, slotPair_mem] at hi
  exact hi

def ownSlotPairs {k n : ℕ} (ν : SlotChoice k n) : Finset (Finset (SlotLeg k)) :=
  (selectedSlots ν).image slotPair

def slotLegs {k n : ℕ} (ν : SlotChoice k n) : Finset (SlotLeg k) :=
  (ownSlotPairs ν).biUnion id

def firstSlotLegs {k n : ℕ} (ν : SlotChoice k n) : Finset (SlotLeg k) :=
  (selectedSlots ν).image fun i => (i, false)

theorem slotLegs_card {k n : ℕ} (ν : SlotChoice k n) :
    (slotLegs ν).card = 2 * (selectedSlots ν).card := by
  have hD : (↑(ownSlotPairs ν) : Set (Finset (SlotLeg k))).PairwiseDisjoint id := by
    intro s hs t ht hne
    obtain ⟨i, _, rfl⟩ := mem_image.mp hs
    obtain ⟨j, _, rfl⟩ := mem_image.mp ht
    apply Finset.disjoint_left.mpr
    intro a hi hj
    exact hne (congrArg slotPair ((slotPair_mem i a).mp hi |>.symm.trans ((slotPair_mem j a).mp hj)))
  rw [slotLegs, card_biUnion hD, ownSlotPairs,
    sum_image (fun i _ j _ h => slotPair_injective h)]
  simp [slotPair_card, Nat.mul_comm]

theorem slotLegs_card_le {k n : ℕ} (ν : SlotChoice k n) : (slotLegs ν).card ≤ 2*k := by
  rw [slotLegs_card]
  exact Nat.mul_le_mul_left _ (by simpa [selectedSlots] using card_filter_le (s := univ) (p := fun i => (ν i).isSome))

theorem ownSlotPairs_degree {k n : ℕ} (ν : SlotChoice k n) :
    coverDegree id (ownSlotPairs ν) = (slotLegs ν).card := by
  rw [slotLegs_card, coverDegree, ownSlotPairs, sum_image (fun i _ j _ h => slotPair_injective h)]
  simp [slotPair_card, Nat.mul_comm]

theorem ownSlotPairs_sub {k n : ℕ} (ν : SlotChoice k n) :
    ownSlotPairs ν ⊆ singletonPairSupports (slotLegs ν) := by
  intro s hs
  obtain ⟨i, _, rfl⟩ := mem_image.mp hs
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
  · intro a ha
    exact mem_biUnion.mpr ⟨slotPair i, hs, ha⟩
  · rw [slotPair_card]
    norm_num

theorem ownSlotPairs_marked {k n : ℕ} (ν : SlotChoice k n) :
    ∀ s ∈ ownSlotPairs ν, ∃ a ∈ s ∩ firstSlotLegs ν,
      ∀ s' ∈ ownSlotPairs ν, s' ≠ s → a ∉ s' := by
  intro s hs
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
  refine ⟨(i, false), mem_inter.mpr ⟨(slotPair_mem i _).mpr rfl, mem_image_of_mem _ hi⟩, ?_⟩
  intro s' hs' hne ha
  obtain ⟨j, _, rfl⟩ := mem_image.mp hs'
  exact hne (congrArg slotPair ((slotPair_mem j _).mp ha).symm)

theorem slot_choice_card (k n : ℕ) : Fintype.card (SlotChoice k n) = (n+1)^k := by
  simp [SlotChoice]

/-- Coefficient of a chosen pair. The factor (-iL) divides the physical
Hessian by (i/L). The alternative is the exterior white multiplier. -/
def slotChoiceFactor {k n : ℕ} (L : ℝ) (w : Fin k → ℂ)
    (c : Fin k → Fin n → ℂ) (i : Fin k) : Option (Fin n) → ℂ
  | none => w i
  | some j => -Complex.I * (L : ℂ) * c i j

def slotChoiceWeight {k n : ℕ} (L : ℝ) (w : Fin k → ℂ)
    (c : Fin k → Fin n → ℂ) (ν : SlotChoice k n) : ℂ :=
  ∏ i, slotChoiceFactor L w c i (ν i)

def slotJet {k n : ℕ} (j : Fin k → Fin n → ℂ) (i : Fin k) : Option (Fin n) → ℂ
  | none => 1
  | some r => j i r

def slotPrincipal {k n : ℕ} (j : Fin k → Fin n → ℂ) (ν : SlotChoice k n)
    (s : Finset (SlotLeg k)) : ℂ :=
  ∑ i ∈ selectedSlots ν, if s = slotPair i then slotJet j i (ν i) else 0

theorem slotPrincipal_own {k n : ℕ} (j : Fin k → Fin n → ℂ) (ν : SlotChoice k n)
    {i : Fin k} (hi : i ∈ selectedSlots ν) :
    slotPrincipal j ν (slotPair i) = slotJet j i (ν i) := by
  classical
  rw [slotPrincipal, sum_eq_single i]
  · simp
  · intro a _ hne
    have hn : slotPair i ≠ slotPair a := fun h => hne (slotPair_injective h).symm
    simp [hn]
  · intro h
    exact (h hi).elim

theorem slotPrincipal_product {k n : ℕ} (j : Fin k → Fin n → ℂ) (ν : SlotChoice k n) :
    (∏ s ∈ ownSlotPairs ν, slotPrincipal j ν s) = ∏ i, slotJet j i (ν i) := by
  rw [ownSlotPairs, prod_image (fun i _ j _ h => slotPair_injective h)]
  rw [show (∏ i ∈ selectedSlots ν, slotPrincipal j ν (slotPair i)) =
      ∏ i ∈ selectedSlots ν, slotJet j i (ν i) from prod_congr rfl fun i hi => slotPrincipal_own j ν hi,
    selectedSlots, prod_filter]
  refine prod_congr rfl fun i _ => ?_
  cases hi : ν i <;> simp [slotJet]

def reconstructedSlot {k n : ℕ} (L : ℝ) (w : Fin k → ℂ)
    (c j : Fin k → Fin n → ℂ) (i : Fin k) : ℂ :=
  w i + ∑ a, -Complex.I * (L : ℂ) * c i a * j i a

/-- Summing the weighted own-pair products reconstructs the whole
product of slots before removal of the central exponential. -/
theorem slot_choice_sum_product {k n : ℕ} (L : ℝ) (w : Fin k → ℂ)
    (c j : Fin k → Fin n → ℂ) :
    (∑ ν : SlotChoice k n, slotChoiceWeight L w c ν *
      ∏ s ∈ ownSlotPairs ν, slotPrincipal j ν s) = ∏ i, reconstructedSlot L w c j i := by
  classical
  simp_rw [slotPrincipal_product, slotChoiceWeight, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (a : Option (Fin n)) => slotChoiceFactor L w c i a * slotJet j i a)]
  refine prod_congr rfl fun i _ => ?_
  simp [Fintype.sum_option, slotChoiceFactor, slotJet, reconstructedSlot]

/-- The price of the choices is a product of per-slot absolute prices. -/
theorem slot_choice_abs_sum {k n : ℕ} {L : ℝ} (hL : 0 ≤ L) (w : Fin k → ℂ)
    (c : Fin k → Fin n → ℂ) :
    (∑ ν : SlotChoice k n, ‖slotChoiceWeight L w c ν‖) =
      ∏ i, (‖w i‖ + L * ∑ a, ‖c i a‖) := by
  classical
  simp_rw [slotChoiceWeight, norm_prod]
  rw [← Fintype.prod_sum (fun i (a : Option (Fin n)) => ‖slotChoiceFactor L w c i a‖)]
  refine prod_congr rfl fun i _ => ?_
  simp [Fintype.sum_option, slotChoiceFactor, Complex.norm_real, Real.norm_of_nonneg hL, mul_sum]

open private supports_eq_union from QG.Scalar.Measurements.Area.Synthesis.MeshJetVertices

/-- The size of the jet family grows quadratically with the number of
legs. Avoid counting the full Boolean vertex set in the pointwise error. -/
theorem slot_support_card_bound {k n : ℕ} (ν : SlotChoice k n) :
    (singletonPairSupports (slotLegs ν)).card ≤ 2*k + (2*k)^2 := by
  rw [supports_eq_union, card_union_of_disjoint (disjoint_powersetCard_of_ne (by decide) _ _),
    card_powersetCard, card_powersetCard, Nat.choose_one_right]
  exact Nat.add_le_add (slotLegs_card_le ν)
    ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (slotLegs_card_le ν) _))

end QG.Scalar.Measurements.Area.Synthesis
