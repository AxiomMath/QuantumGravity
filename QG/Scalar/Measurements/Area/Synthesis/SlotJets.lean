import QG.Scalar.Measurements.Area.Synthesis.Slot

/-! The first-leg and own-pair Gaussian jet estimates at a random centre
give the Boolean jet bounds for every finite choice, uniformly in the
choice and mesh cell. -/

noncomputable section

open Finset

namespace QG.Scalar.Measurements.Area.Synthesis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {k n : ℕ}

def slotDirection (r s : Fin k → Fin n → V) (ν : SlotChoice k n) (a : SlotLeg k) : V :=
  (ν a.1).elim 0 (fun j => if a.2 then s a.1 j else r a.1 j)

theorem slotLegs_mem (ν : SlotChoice k n) (a : SlotLeg k) :
    a ∈ slotLegs ν ↔ a.1 ∈ selectedSlots ν := by
  constructor
  · intro h
    obtain ⟨s, hs, ha⟩ := mem_biUnion.mp h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
    simpa only [(slotPair_mem i a).mp ha] using hi
  · intro h
    exact mem_biUnion.mpr ⟨slotPair a.1, mem_image_of_mem _ h, (slotPair_mem _ _).mpr rfl⟩

private theorem selectedSlots_some {ν : SlotChoice k n} {i : Fin k}
    (hi : i ∈ selectedSlots ν) : ∃ j, ν i = some j := by
  have h := (mem_filter.mp hi).2
  cases hv : ν i with
  | none => simp [hv] at h
  | some j => exact ⟨j, rfl⟩

omit [NormedSpace ℝ V] in
private theorem slotDirection_unit (r s : Fin k → Fin n → V) (ν : SlotChoice k n)
    (hr : ∀ i j, ‖r i j‖ ≤ 1) (hs : ∀ i j, ‖s i j‖ ≤ 1) (a : SlotLeg k) :
    ‖slotDirection r s ν a‖ ≤ 1 := by
  unfold slotDirection
  cases h : ν a.1 with
  | none => simp
  | some j =>
    cases hb : a.2
    · simpa [hb] using hr a.1 j
    · simpa [hb] using hs a.1 j

/-- A common set of jet bounds covers every choice of mixed pairs. The
Hessian error on an off pair only needs a first leg from another slot. -/
theorem slot_mixed_jet_error (F : AffineQuadratic V) (a z : V)
    (r s : Fin k → Fin n → V) (j : Fin k → Fin n → ℂ) (ν : SlotChoice k n)
    (hr : ∀ i m, ‖r i m‖ ≤ 1) (hs : ∀ i m, ‖s i m‖ ≤ 1)
    {ρ δ B Q G ε : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hB : 1 ≤ B)
    (hStep : δ * B ≤ 1) (hε : 0 ≤ ε) (hDist : ‖z-a‖ ≤ ρ)
    (hQ : ‖F.hessian‖ ≤ Q) (hSlope : ‖F.slope a‖ ≤ G)
    (hOrdinary : G + Q*ρ + δ*Q/2 ≤ B/2) (hPairBound : Q ≤ B/2)
    (hJ : ∀ i m, ‖j i m‖ ≤ B)
    (hFirst : ∀ i m, ‖F.slope a (r i m)‖ ≤ ε)
    (hOwn : ∀ i m, ‖F.hessian (r i m) (s i m) - j i m‖ ≤ ε)
    (hOff : ∀ i m t p, i ≠ t → ∀ b : Bool,
      ‖F.hessian (r i m) (if b then s t p else r t p)‖ ≤ ε) :
    let d := slotDirection r s ν
    let ε' := ε + Q*ρ + δ*Q/2
    ‖normalizedDifference δ (slotLegs ν) (fun D => Complex.exp (F.value (z + ∑ i ∈ D, δ • d i))) -
      Complex.exp (F.value z) * ∏ p ∈ ownSlotPairs ν, slotPrincipal j ν p‖ ≤
      ‖Complex.exp (F.value z)‖ * (2 : ℝ)^(2*k+(2*k)^2) *
        ((2*k : ℝ) * (ε' + δ*B^2) * B^(2*k) + δ * B^(2*k+1)) := by
  intro d ε'
  have hQ₀ : 0 ≤ Q := F.hessian.opNorm_nonneg.trans hQ
  have hG₀ : 0 ≤ G := (F.slope a).opNorm_nonneg.trans hSlope
  have hε' : ε ≤ ε' := by
    dsimp [ε']
    linarith only [mul_nonneg hQ₀ hρ, mul_nonneg hδ.le hQ₀]
  have hUnit v : ‖d v‖ ≤ 1 := slotDirection_unit r s ν hr hs v
  have hCoeff : ∀ p ∈ singletonPairSupports (slotLegs ν), ‖F.vertexCoeff z d δ p‖ ≤ B / 2 := by
    intro p hp
    obtain ⟨_, hlo, hhi⟩ := mem_filter.mp hp
    have hc : p.card = 1 ∨ p.card = 2 := by omega
    rcases hc with h | h
    · obtain ⟨v, rfl⟩ := card_eq_one.mp h
      rw [F.vertexCoeff_singleton]
      have hε₀ := F.singleton_error a z (d v) hDist (hUnit v) hδ.le hQ
      have hl : ‖F.slope a (d v)‖ ≤ G := by
        calc
          _ ≤ ‖F.slope a‖ * ‖d v‖ := (F.slope a).le_opNorm _
          _ ≤ G * 1 := by gcongr; exact hUnit v
          _ = _ := mul_one _
      refine (norm_le_insert' _ (F.slope a (d v))).trans ?_
      linarith only [hε₀, hl, hOrdinary]
    · obtain ⟨v, w, hvw, rfl⟩ := card_eq_two.mp h
      rw [F.vertexCoeff_pair z d δ hvw]
      have h := F.hessian_norm_le (d v) (d w)
      calc
        _ ≤ Q := h.trans (by simpa only [mul_one] using
          (mul_le_mul (mul_le_mul hQ (hUnit v) (norm_nonneg _) hQ₀) (hUnit w)
            (norm_nonneg _) (mul_nonneg hQ₀ zero_le_one)))
        _ ≤ _ := hPairBound
  have hjets : ∀ p ∈ ownSlotPairs ν, ‖slotPrincipal j ν p‖ ≤ B ∧
      ‖F.vertexCoeff z d δ p - slotPrincipal j ν p‖ ≤ ε' := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    obtain ⟨m, hm⟩ := selectedSlots_some hi
    rw [slotPrincipal_own j ν hi, hm]
    refine ⟨hJ i m, ?_⟩
    rw [slotPair, F.vertexCoeff_pair z d δ (by simp)]
    simpa [d, slotDirection, hm, slotJet] using (hOwn i m).trans hε'
  have hOffVertex {i t : Fin k} (b : Bool) (hi : i ∈ selectedSlots ν)
      (ht : t ∈ selectedSlots ν) (hne : (i, false) ≠ (t, b))
      (hNot : ({(i, false), (t, b)} : Finset (SlotLeg k)) ∉ ownSlotPairs ν) :
      ‖F.vertexCoeff z d δ {(i, false), (t, b)}‖ ≤ ε' := by
    have hit : i ≠ t := by
      intro hh
      subst t
      cases b with
      | false => exact hne rfl
      | true => exact hNot (mem_image_of_mem _ hi)
    obtain ⟨m, hm⟩ := selectedSlots_some hi
    obtain ⟨p, hp⟩ := selectedSlots_some ht
    rw [F.vertexCoeff_pair z d δ hne]
    simpa [d, slotDirection, hm, hp] using (hOff i m t p hit b).trans hε'
  have hVanishing : ∀ p ∈ singletonPairSupports (slotLegs ν), p ∉ ownSlotPairs ν →
      (p ∩ firstSlotLegs ν).Nonempty → ‖F.vertexCoeff z d δ p‖ ≤ ε' := by
    intro p hp hNot hTouch
    obtain ⟨v, hv⟩ := hTouch
    obtain ⟨hvP, hvF⟩ := mem_inter.mp hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hvF
    obtain ⟨hlegs, hlo, hhi⟩ := mem_filter.mp hp
    have hL := mem_powerset.mp hlegs
    have hc : p.card = 1 ∨ p.card = 2 := by omega
    rcases hc with h | h
    · obtain ⟨w, rfl⟩ := card_eq_one.mp h
      have hw : w = (i, false) := (mem_singleton.mp hvP).symm
      subst w
      obtain ⟨m, hm⟩ := selectedSlots_some hi
      exact F.first_singleton_vertex_bound a z d (i, false) hDist (hUnit _) hδ.le hQ
        (by simpa [d, slotDirection, hm] using hFirst i m)
    · obtain ⟨v, w, hvw, rfl⟩ := card_eq_two.mp h
      obtain (hv | hw) := mem_insert.mp hvP
      · subst v
        exact hOffVertex w.2 hi ((slotLegs_mem ν w).mp (hL (by simp))) hvw hNot
      · have hw' := mem_singleton.mp hw
        subst w
        rw [pair_comm] at hNot ⊢
        exact hOffVertex v.2 hi ((slotLegs_mem ν v).mp (hL (by simp))) hvw.symm hNot
  have hLocal := F.marked_mixed_cell_error z d (ownSlotPairs ν) (slotLegs ν) (firstSlotLegs ν)
    (ownSlotPairs_sub ν) rfl (ownSlotPairs_degree ν) (slotPrincipal j ν) (ownSlotPairs_marked ν)
    hδ hB hStep (hε.trans hε') hCoeff (fun p hp => (hjets p hp).1) (fun p hp => (hjets p hp).2)
    hVanishing
  refine hLocal.trans ?_
  have hLen := slotLegs_card_le ν
  have hLen' : ((slotLegs ν).card : ℝ) ≤ (2*k : ℝ) := by exact_mod_cast hLen
  have hSucc : (slotLegs ν).card + 1 ≤ 2*k+1 := by omega
  have hNonneg := hε.trans hε'
  gcongr
  · norm_num
  · exact slot_support_card_bound ν

/-- Aggregate over every choice and reconstruct the product, keeping
the common central factor through the choice sum. -/
theorem slot_gaussian_pointwise_error {L : ℝ} (hL : 0 ≤ L) (F₀ : ℂ)
    (w : Fin k → ℂ) (c j : Fin k → Fin n → ℂ) (q : Fin k → ℂ)
    (raw : SlotChoice k n → ℂ) (E : ℝ)
    (hRaw : ∀ ν, ‖raw ν - Complex.exp F₀ * ∏ s ∈ ownSlotPairs ν, slotPrincipal j ν s‖ ≤ E)
    {B ε : ℝ} (hB : 1 ≤ B) (hε : 0 ≤ ε)
    (hp : ∀ i, ‖reconstructedSlot L w c j i‖ ≤ B) (hq : ∀ i, ‖q i‖ ≤ B)
    (hFit : ∀ i, ‖reconstructedSlot L w c j i - q i‖ ≤ ε) :
    ‖(∑ ν, slotChoiceWeight L w c ν * raw ν) - ∏ i, q i‖ ≤
      (∏ i, (‖w i‖ + L * ∑ a, ‖c i a‖)) * E +
        (‖Complex.exp F₀ - 1‖ * B^k + (k : ℝ) * ε * B^k) := by
  have h := mesh_jet_reconstruction F₀ (slotChoiceWeight L w c) raw
    (fun ν => ∏ s ∈ ownSlotPairs ν, slotPrincipal j ν s) (reconstructedSlot L w c j) q
    (fun _ => E) hRaw (slot_choice_sum_product L w c j) hB hε hp hq hFit
  simpa only [← sum_mul, slot_choice_abs_sum hL, Fintype.card_fin] using h

end QG.Scalar.Measurements.Area.Synthesis
