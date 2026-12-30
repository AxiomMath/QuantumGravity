import QG.Scalar.Scattering.Products.FieldPhase

/-! The two varying terms of the positive signed phase on a split pair. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel

/-- In physical momentum coordinates, replacing legs from two distinct
positive blocks varies exactly the two corresponding shifted norms. -/
theorem fieldPairEnergy (c : Constants) {g n : ℕ} {p : SignedPhasePartition n}
    (hp : FieldBlocks g p) {B C : Finset (Fin n)}
    (hb : (B,false) ∈ p) (hc : (C,false) ∈ p) (hbc : B ≠ C)
    (i j : Fin n) (hi : i ∈ B) (hj : j ∈ C) (q : Shell n) :
    Disjoint B C ∧ ∃ D : ℝ, ∀ z : Shell n, (∀ k, k ≠ i → k ≠ j → z k = q k) →
      signedPhaseEnergy c p (c.hbar⁻¹ • z) =
        D + (‖z i + ∑ k ∈ B.erase i, q k‖ + ‖z j + ∑ k ∈ C.erase j, q k‖) := by
  classical
  have hUnique {k : Fin n} {a b : Finset (Fin n) × Bool}
      (ha : a ∈ p) (hb' : b ∈ p) (hka : k ∈ a.1) (hkb : k ∈ b.1) : a = b := by
    obtain ⟨d, _, hd⟩ := hp.1.2.1 k
    exact (hd a ⟨ha, hka⟩).trans (hd b ⟨hb', hkb⟩).symm
  have hDisj : Disjoint B C := Finset.disjoint_left.mpr fun _ hkB hkC =>
    hbc (congrArg Prod.fst (hUnique hb hc hkB hkC))
  have hiC : i ∉ C := fun h => Finset.disjoint_left.mp hDisj hi h
  have hjB : j ∉ B := fun h => Finset.disjoint_left.mp hDisj h hj
  have hCerase : (C,false) ∈ p.erase (B,false) :=
    Finset.mem_erase.mpr ⟨fun h => hbc (congrArg Prod.fst h.symm), hc⟩
  let rest := (p.erase (B,false)).erase (C,false)
  let F (w : Shell n) (b : Finset (Fin n) × Bool) := ‖∑ k ∈ b.1, w k‖
  refine ⟨hDisj, ∑ b ∈ rest, F q b, fun z hz => ?_⟩
  have hRest (s : Finset (Fin n)) (his : i ∉ s) (hjs : j ∉ s) :
      (∑ k ∈ s, z k) = ∑ k ∈ s, q k :=
    Finset.sum_congr rfl fun k hk => hz k (fun h => his (h ▸ hk)) (fun h => hjs (h ▸ hk))
  have hB : F z (B,false) = ‖z i + ∑ k ∈ B.erase i, q k‖ := by
    change ‖∑ k ∈ B, z k‖ = _
    rw [← Finset.sum_erase_add B z hi,
      hRest (B.erase i) (Finset.notMem_erase i B) (fun h => hjB (Finset.mem_of_mem_erase h)), add_comm]
  have hC : F z (C,false) = ‖z j + ∑ k ∈ C.erase j, q k‖ := by
    change ‖∑ k ∈ C, z k‖ = _
    rw [← Finset.sum_erase_add C z hj,
      hRest (C.erase j) (fun h => hiC (Finset.mem_of_mem_erase h)) (Finset.notMem_erase j C), add_comm]
  have hFrozen : (∑ b ∈ rest, F z b) = ∑ b ∈ rest, F q b := by
    apply Finset.sum_congr rfl
    intro b hbr
    have hbC := Finset.mem_erase.mp hbr
    have hbB := Finset.mem_erase.mp hbC.2
    have hin : i ∉ b.1 := fun h => hbB.1 (hUnique hbB.2 hb h hi)
    have hjn : j ∉ b.1 := fun h => hbC.1 (hUnique hbB.2 hc h hj)
    exact congrArg norm (hRest b.1 hin hjn)
  have hScale : signedPhaseEnergy c p (c.hbar⁻¹ • z) = ∑ b ∈ p, F z b := by
    unfold signedPhaseEnergy
    apply Finset.sum_congr rfl
    intro b hb'
    simp only [F, hp.2.1 b hb', Bool.false_eq_true, ite_false, one_mul, Pi.smul_apply,
      smul_smul, mul_inv_cancel₀ c.quantum.ne', one_smul]
  rw [hScale, ← Finset.sum_erase_add p (F z) hb,
    ← Finset.sum_erase_add (p.erase (B,false)) (F z) hCerase]
  change (∑ b ∈ rest, F z b) + F z (C,false) + F z (B,false) = _
  rw [hFrozen, hB, hC]
  abel

end QG.Scalar.Scattering
