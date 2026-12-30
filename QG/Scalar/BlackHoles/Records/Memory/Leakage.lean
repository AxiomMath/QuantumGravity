import QG.Scalar.BlackHoles.Records.Memory.Conditional

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records
open QG.ScalarModel

private theorem classicalEntropy_large_entry {ι : Type} [Fintype ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hmass : ∑ i, p i = 1) (j : ι)
    {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) (hj : 1 - δ ≤ p j) :
    ∑ i, entropyWeight (p i) ≤ binaryEntropy δ + δ * Real.log (Fintype.card ι) := by
  let : Nonempty ι := ⟨j⟩
  let n : ℝ := Fintype.card ι
  let t := δ / n
  let s := Finset.univ.erase j
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn₁ : 1 ≤ n := by
    dsimp [n]
    exact_mod_cast (show 1 ≤ Fintype.card ι from Fintype.card_pos)
  have ht : 0 < t := div_pos hδ hn
  have htδ : t ≤ δ := (div_le_iff₀ hn).mpr (le_mul_of_one_le_right hδ.le hn₁)
  have hlog : Real.log t ≤ Real.log (1 - δ) := Real.log_le_log ht (htδ.trans (by linarith))
  have hhead := add_entropyWeight_le (hp j) (show 0 < 1 - δ by linarith)
  have htailMass : (∑ i ∈ s, p i) = 1 - p j := by
    have hsplit := Finset.sum_erase_add Finset.univ p (Finset.mem_univ j)
    change (∑ i ∈ s, p i) + p j = _ at hsplit
    rw [hmass] at hsplit
    linarith
  have hcard : s.card ≤ Fintype.card ι := Finset.card_erase_le.trans_eq Finset.card_univ
  have hcard' : (s.card : ℝ) ≤ n := by
    dsimp [n]
    exact_mod_cast hcard
  have hsize : (s.card : ℝ) * t ≤ δ :=
    (mul_le_mul_of_nonneg_right hcard' ht.le).trans_eq (mul_div_cancel₀ _ hn.ne')
  have htail := Finset.sum_le_sum (s := s) fun i _ => add_entropyWeight_le (hp i) ht
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.sum_mul, htailMass] at htail
  calc
    _ = (∑ i ∈ s, entropyWeight (p i)) + entropyWeight (p j) :=
      (Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j)).symm
    _ ≤ -(p j) * Real.log (1 - δ) - (1 - p j) * Real.log t := by
      linarith only [hsize, hhead, htail]
    _ ≤ -(1 - δ) * Real.log (1 - δ) - δ * Real.log t := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr hlog)]
    _ = _ := by
      rw [show t = δ / n from rfl, Real.log_div hδ.ne' hn.ne']
      unfold binaryEntropy entropyWeight
      change _ = -δ * Real.log δ + -(1 - δ) * Real.log (1 - δ) + δ * Real.log n
      ring

/-- Concentration on one unit vector bounds the entropy on the finite carrier. -/
theorem entropy_small_leak {H : Hilbert} [FiniteDimensional ℂ H.E] (ρ : State H)
    (z : H.E) (hz : ‖z‖ = 1) {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2)
    (h : 1 - δ ≤ (ρ.read (outer z z)).re) :
    entropy ρ ≤ binaryEntropy δ + δ * Real.log (Module.finrank ℂ H.E) := by
  have ho : Orthonormal ℂ ((↑) : ({z} : Set H.E) → H.E) := by
    constructor
    · rintro ⟨x, hx⟩
      exact (congrArg norm (Set.mem_singleton_iff.mp hx)).trans hz
    · intro i j hij
      exact (hij (Subtype.ext ((Set.mem_singleton_iff.mp i.property).trans
        (Set.mem_singleton_iff.mp j.property).symm))).elim
  obtain ⟨s, b, hs, hb⟩ := ho.exists_orthonormalBasis_extension
  let i : s := ⟨z, hs (Set.mem_singleton z)⟩
  have hbi : b i = z := congrFun hb i
  have hi : 1 - δ ≤ basisProb ρ b i := by simpa only [basisProb, hbi] using h
  rw [Module.finrank_eq_card_basis b.toBasis]
  exact (entropy_le_measurement (finiteEntropy ρ) b).trans
    (classicalEntropy_large_entry (basisProb ρ b) (basisProb_nonneg ρ b) (basisProb_sum ρ b) i hδ hhalf hi)

end QG.Scalar.Records
