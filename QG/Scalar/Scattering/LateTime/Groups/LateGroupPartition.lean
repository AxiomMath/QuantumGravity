import QG.Scalar.Scattering.LateTime.Groups.LateGrouped
import QG.Scalar.Integration.Splitting.RegisteredGroupSingleton

/-! Grouped flight is the positive signed phase of the label fibres. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel Boson

theorem late_group_partition (c : Constants) {n m : ℕ} {ρ : Fin m → Fin n}
    (h : Function.Surjective ρ) :
    ∃ π : SignedPhasePartition m, FieldBlocks n π ∧
      ∀ t k, lateGroupPhase ρ t k = signedPhaseFactor c π t k := by
  classical
  let block (a : Fin n) : Finset (Fin m) × Bool :=
    (Finset.univ.filter (fun i => ρ i = a), false)
  have hMem (i : Fin m) (a : Fin n) : i ∈ (block a).1 ↔ ρ i = a := by simp [block]
  let label : Fin n ↪ Finset (Fin m) × Bool :=
    ⟨block, fun a b hab => by
      obtain ⟨i, hi⟩ := h a
      have hm := (hMem i a).mpr hi
      rw [hab] at hm
      exact hi.symm.trans ((hMem i b).mp hm)⟩
  let π : SignedPhasePartition m := Finset.univ.map label
  have hπ (b : Finset (Fin m) × Bool) : b ∈ π ↔ ∃ a, block a = b := by
    simp [π, label]
    rfl
  have hSigns (b : Finset (Fin m) × Bool) (hb : b ∈ π) : b.2 = false := by
    obtain ⟨a, rfl⟩ := (hπ b).mp hb
    rfl
  refine ⟨π, ⟨⟨?_, ?_, ?_⟩, hSigns, ?_⟩, ?_⟩
  · intro b hb
    obtain ⟨a, rfl⟩ := (hπ b).mp hb
    obtain ⟨i, hi⟩ := h a
    exact ⟨i, (hMem i a).mpr hi⟩
  · intro i
    refine ⟨block (ρ i), ⟨(hπ _).mpr ⟨_, rfl⟩, (hMem i (ρ i)).mpr rfl⟩, ?_⟩
    intro b hb
    obtain ⟨a, rfl⟩ := (hπ b).mp hb.1
    exact congrArg block ((hMem i a).mp hb.2).symm
  · have hEmpty : (π.filter fun a => a.2) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro b hb
      obtain ⟨hb, hNeg⟩ := Finset.mem_filter.mp hb
      simp [hSigns b hb] at hNeg
    rw [hEmpty, Finset.card_empty]
    exact Nat.zero_le _
  · simp [π]
  · intro t k
    have hEnergy : signedPhaseEnergy c π k = c.hbar * ∑ a, ‖lateGrouped ρ k a‖ := by
      rw [signedPhaseEnergy, show π = Finset.univ.map label from rfl, Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      change (if false then (-1 : ℝ) else 1) * ‖∑ i ∈ (block a).1, c.hbar • k i‖ = _
      have hFibre : (∑ i ∈ (block a).1, k i) = lateGrouped ρ k a := by
        simp only [block, lateGrouped, Finset.sum_filter]
      rw [← Finset.smul_sum, hFibre]
      simp only [Bool.false_eq_true, ite_false, one_mul, norm_smul, Real.norm_of_nonneg c.quantum.le]
    rw [lateGroupPhase, signedPhaseFactor, hEnergy]
    congr 1
    field_simp [c.quantum.ne']

theorem late_group_free (c : Constants) {n : ℕ} {ρ : Fin n → Fin n}
    (h : Function.Surjective ρ) (t : ℝ) (k : Shell n) :
    lateGroupPhase ρ t k = forward c.hbar t (freeTotal c.hbar k).1 := by
  obtain ⟨π, hπ, hPhase⟩ := late_group_partition c h
  rw [hPhase, signedPhaseFactor, QG.Scalar.Integration.RegisteredSplitting.groupSingleton_energy c hπ,
    cis, forward, neg_mul, div_mul_eq_mul_div, Complex.ofReal_neg, mul_neg, neg_mul]

end QG.Scalar.Scattering
