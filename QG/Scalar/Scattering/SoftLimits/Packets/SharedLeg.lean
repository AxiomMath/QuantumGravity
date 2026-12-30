import QG.Scalar.Scattering.PhaseSpace.Invariance
import QG.Scalar.Scattering.SoftLimits.Packets.HardTest

namespace QG.Scalar.Scattering
open ScalarModel

theorem total_append {r n : ℕ} (p : Shell r) (k : Shell n) :
    total (Fin.append p k) = total p + total k := by
  simp only [total, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem hard_no_shared_leg {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    {P : Set (Shell r)} {Q : Set (Shell s)} (h : Hard P Q)
    {p : Shell r} {q : Shell s} (hp : p ∈ P) (hq : q ∈ Q) (hc : total p = total q)
    (i : Fin r) (j : Fin s) : p i ≠ q j := by
  classical
  intro hij
  obtain ⟨_, _, δ, hδ, _, _, hblocks⟩ := h
  have hne : (Sum.inl i : PairIndex r s) ≠ Sum.inr j := by simp
  let B : Finset (PairIndex r s) := {Sum.inl i, Sum.inr j}
  have hB : B ∈ internal (PairIndex r s) := by
    simp only [B, internal, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.card_pair hne, PairIndex, Fintype.card_sum, Fintype.card_fin]
    omega
  have hzero : squareMass (signedLegs p q) B = 0 := by
    simp [B, squareMass, Finset.sum_pair hne, signedLegs, hij, minkowski]
  have hsum : (∑ a, signedLegs p q a) = 0 := by
    rw [signedLegs_sum_eq, hc, sub_self]
  exact hδ.not_ge (by simpa only [hzero, abs_zero] using hblocks p hp q hq hsum B hB)

theorem shared_spectator_excluded {r s n : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (hn : 0 < n)
    {P : Set (Shell (r + n))} {Q : Set (Shell (s + n))} (h : Hard P Q)
    (p : Shell r) (q : Shell s) (k : Shell n) (hc : total p = total q)
    (σ : Equiv.Perm (Fin (r + n))) (τ : Equiv.Perm (Fin (s + n)))
    (hp : (Fin.append p k) ∘ σ ∈ P) (hq : (Fin.append q k) ∘ τ ∈ Q) : False := by
  let i : Fin n := ⟨0, hn⟩
  refine (hard_no_shared_leg (by omega : 2 ≤ r + n) (by omega : 2 ≤ s + n) h hp hq
    ?_ (σ.symm (Fin.natAdd r i)) (τ.symm (Fin.natAdd s i))) ?_
  · rw [total_perm σ, total_perm τ, total_append, total_append, hc]
  · simp only [Function.comp_apply, Equiv.apply_symm_apply, Fin.append_right]

end QG.Scalar.Scattering
