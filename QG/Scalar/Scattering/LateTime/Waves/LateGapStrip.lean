import QG.Scalar.Scattering.LateTime.Waves.FieldGap
import QG.Scalar.Scattering.LateTime.Waves.LateMassStrip

/-! Quantitative sublevel bounds for the signed partition deficit. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

private def lateBlockDeficit {n : ℕ} (k : Shell n) (b : Finset (Fin n) × Bool) : ℝ :=
  (∑ i ∈ b.1, ‖k i‖) - (if b.2 then (-1 : ℝ) else 1) * ‖∑ i ∈ b.1, k i‖

private theorem late_block_signed_le_norm {n : ℕ} (k : Shell n) (b : Finset (Fin n) × Bool) :
    (if b.2 then (-1 : ℝ) else 1) * ‖∑ i ∈ b.1, k i‖ ≤ ‖∑ i ∈ b.1, k i‖ := by
  cases b.2 <;> simp [norm_nonneg]

private theorem late_block_deficit_nonneg {n : ℕ} (k : Shell n)
    (b : Finset (Fin n) × Bool) : 0 ≤ lateBlockDeficit k b :=
  sub_nonneg.mpr ((late_block_signed_le_norm k b).trans (norm_sum_le _ _))

private theorem late_splitGap_block_sum (c : Constants) {n : ℕ} {p : SignedPhasePartition n}
    (hp : IsSignedPhasePartition p) (k : Shell n) :
    splitGap c p k = ∑ b ∈ p, lateBlockDeficit k b := by
  classical
  have hcover : p.biUnion Prod.fst = Finset.univ := by
    refine Finset.eq_univ_of_forall fun i => ?_
    obtain ⟨b, hb, _⟩ := hp.2.1 i
    exact Finset.mem_biUnion.mpr ⟨b, hb.1, hb.2⟩
  have hdisjoint : Set.PairwiseDisjoint (↑p : Set (Finset (Fin n) × Bool)) Prod.fst := by
    intro b hb d hd hbd
    refine Finset.disjoint_left.mpr fun i hbi hdi => ?_
    obtain ⟨a, _, ha⟩ := hp.2.1 i
    exact hbd ((ha b ⟨hb, hbi⟩).trans (ha d ⟨hd, hdi⟩).symm)
  have hfree : (freeTotal c.hbar k).1 = c.hbar * ∑ b ∈ p, ∑ i ∈ b.1, ‖k i‖ := by
    rw [Boson.freeTotal_time, ← hcover, Finset.sum_biUnion hdisjoint, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
  have hphase : signedPhaseEnergy c p k =
      c.hbar * ∑ b ∈ p, (if b.2 then (-1 : ℝ) else 1) * ‖∑ i ∈ b.1, k i‖ := by
    rw [signedPhaseEnergy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.smul_sum, norm_smul, Real.norm_of_nonneg c.quantum.le]
    ring
  simp only [lateBlockDeficit, Finset.sum_sub_distrib]
  rw [splitGap, hfree, hphase, ← mul_sub, mul_div_cancel_left₀ _ c.quantum.ne']

theorem splitGap_nonneg (c : Constants) {n : ℕ} {p : SignedPhasePartition n}
    (hp : IsSignedPhasePartition p) (k : Shell n) : 0 ≤ splitGap c p k := by
  rw [late_splitGap_block_sum c hp k]
  exact Finset.sum_nonneg fun b _ => late_block_deficit_nonneg k b

private theorem late_pair_deficit_le_block {n : ℕ} (k : Shell n) {i j : Fin n}
    (hij : i ≠ j) {b : Finset (Fin n) × Bool} (hi : i ∈ b.1) (hj : j ∈ b.1) :
    ‖k i‖ + ‖k j‖ - ‖k i + k j‖ ≤ lateBlockDeficit k b := by
  classical
  let t : Finset (Fin n) := {i, j}
  have ht : t ⊆ b.1 := by
    intro a ha
    have har : a = i ∨ a = j := by simpa [t] using ha
    rcases har with rfl | rfl
    · exact hi
    · exact hj
  have hnorm : ‖∑ a ∈ b.1, k a‖ ≤ ‖k i + k j‖ + ∑ a ∈ b.1 \ t, ‖k a‖ := by
    rw [← Finset.sum_sdiff ht (f := k)]
    calc
      _ ≤ ‖∑ a ∈ b.1 \ t, k a‖ + ‖∑ a ∈ t, k a‖ := norm_add_le _ _
      _ ≤ (∑ a ∈ b.1 \ t, ‖k a‖) + ‖∑ a ∈ t, k a‖ :=
        add_le_add (norm_sum_le _ _) le_rfl
      _ = _ := by simp [t, hij, add_comm]
  have henergy : (∑ a ∈ b.1, ‖k a‖) = (∑ a ∈ b.1 \ t, ‖k a‖) + (‖k i‖ + ‖k j‖) := by
    simpa [t, hij] using (Finset.sum_sdiff ht (f := fun a => ‖k a‖)).symm
  unfold lateBlockDeficit
  linarith only [henergy, (late_block_signed_le_norm k b).trans hnorm]

private theorem late_pair_mass_sq_le_gap (c : Constants) {n : ℕ} {p : SignedPhasePartition n}
    (hp : IsSignedPhasePartition p) {k : Shell n} (hk : ‖k‖ ≤ 1) {i j : Fin n} (hij : i ≠ j)
    {b : Finset (Fin n) × Bool} (hb : b ∈ p) (hi : i ∈ b.1) (hj : j ∈ b.1) :
    invariantMass (nullVec (k i) + nullVec (k j)) ^ 2 ≤ 4 * splitGap c p k := by
  classical
  let E := ‖k i‖ + ‖k j‖
  let P := ‖k i + k j‖
  have hP : P ≤ E := norm_add_le _ _
  have hE : E ≤ 2 := by
    have hi₁ := (norm_le_pi_norm k i).trans hk
    have hj₁ := (norm_le_pi_norm k j).trans hk
    dsimp only [E]
    linarith
  have hpair : E - P ≤ splitGap c p k := by
    rw [late_splitGap_block_sum c hp k]
    exact (late_pair_deficit_le_block k hij hi hj).trans
      (Finset.single_le_sum (fun a _ => late_block_deficit_nonneg k a) hb)
  calc
    _ = (E - P) * (E + P) := by
      dsimp only [E, P]
      rw [null_pair_mass_sq, minkowski, nullVec, nullVec, show
        (‖k i‖ + ‖k j‖ - ‖k i + k j‖) * (‖k i‖ + ‖k j‖ + ‖k i + k j‖) =
          (‖k i‖ + ‖k j‖)^2 - ‖k i + k j‖^2 by ring, norm_add_sq_real]
      ring
    _ ≤ (E - P) * 4 := mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hP)
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hpair (by norm_num)

theorem late_gap_strip (n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ c : Constants, ∀ p : SignedPhasePartition n,
    IsSplitPartition p → ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      (volume : Measure (Shell n)) {k | ‖k‖ ≤ 1 ∧ splitGap c p k ≤ ε^4}
        ≤ ENNReal.ofReal (C * ε) := by
  obtain ⟨C, hC, hMass⟩ := late_mass_strip n
  refine ⟨C, hC, ?_⟩
  intro c p hp ε hε
  obtain ⟨b, hb, hbCard⟩ := hp.2
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hbCard
  refine (measure_mono ?_).trans (hMass ε hε)
  rintro k ⟨hk, hgap⟩
  refine ⟨hk, i, j, hij, ?_⟩
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  calc
    _ ≤ 4 * splitGap c p k := late_pair_mass_sq_le_gap c hp.1 hk hij hb hi hj
    _ ≤ 4 * ε^4 := mul_le_mul_of_nonneg_left hgap (by norm_num)
    _ = _ := by ring

end QG.Scalar.Scattering
