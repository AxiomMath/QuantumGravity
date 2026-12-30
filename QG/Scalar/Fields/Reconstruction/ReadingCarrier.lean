import QG.Scalar.Fields.Operators.Marks
import QG.Scalar.Fields.Reconstruction.RankTests
import QG.Scalar.Geometry.Normalization.Vacuum

/-! Compact neighborhoods of the canonical finite coordinate samples. -/

noncomputable section
open Set

namespace QG.Scalar.Fields
open ScalarModel

/-- A compact coordinate neighborhood of all samples obeying the regular segment bound. -/
theorem canonical_reading_sample_carrier {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
    {b : ℕ → Amp} (hb : XBasis b) {n : ℕ} (a : Sampling n) :
    ∃ Q : Set (SampleSpace a), IsCompact Q ∧
      (∀ u ∈ Q, ∀ j, Canonical.TangentBuffer.OnBranch e.stationaryBranch (combination b (u j))) ∧
      ∀ y : Fin a.count → Amp, (∀ j, SmoothEnergy (y j) ∧ xNorm 6 (y j) ≤ e.bound * e.small) →
        (fun j k => ell c (coordinate c b k.val) (y j)) ∈ _root_.interior Q := by
  let L := e.bound * e.small
  let R := (L + e.radius) / 2
  have hL : 0 < L := mul_pos (zero_lt_one.trans_le e.positive.2.2.2.1) e.positive.2.1
  have hLradius : L < e.radius := e.positive.2.2.2.2
  have hLR : L < R := by dsimp [R]; linarith
  have hR : 0 < R := hL.trans hLR
  have hRradius : R < e.radius := by dsimp [R]; linarith
  let S (u : SampleSpace a) (j : Fin a.count) := ∑ k, (u j k) ^ 2
  let Q : Set (SampleSpace a) := {u | ∀ j, S u j ≤ R ^ 2}
  let U : Set (SampleSpace a) := {u | ∀ j, S u j < R ^ 2}
  have hS (j : Fin a.count) : Continuous (fun u => S u j) := by
    dsimp [S]
    exact continuous_finsetSum _ fun k _ => (((continuous_apply k).comp (continuous_apply j)).pow 2)
  have hclosed : IsClosed Q := by
    rw [show Q = ⋂ j, {u | S u j ≤ R ^ 2} by ext u; simp [Q]]
    exact isClosed_iInter fun j => isClosed_le (hS j) continuous_const
  have hsub : Q ⊆ Metric.closedBall 0 R := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg hR.le).mpr fun j => (pi_norm_le_iff_of_nonneg hR.le).mpr fun k => ?_
    have hk : (u j k) ^ 2 ≤ S u j := Finset.single_le_sum (fun l _ => sq_nonneg (u j l)) (Finset.mem_univ k)
    rw [Real.norm_eq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) hR.le).mp (by rw [sq_abs]; exact hk.trans (hu j))
  have hUopen : IsOpen U := by
    rw [show U = ⋂ j, {u | S u j < R ^ 2} by ext u; simp [U]]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (hS j) continuous_const
  have hUi : U ⊆ _root_.interior Q := interior_maximal (fun _ hu j => (hu j).le) hUopen
  refine ⟨Q, (isCompact_closedBall 0 R).of_isClosed_subset hclosed hsub, ?_, ?_⟩
  · intro u hu j
    apply combination_onBranch e hb
    have hsq : (xNorm 2 (combination b (u j))) ^ 2 ≤ R ^ 2 := by
      rw [combination_xNorm_two_sq hb]
      exact hu j
    exact ((sq_le_sq₀ (Real.sqrt_nonneg _) hR.le).mp hsq).trans_lt hRradius
  · intro y hy
    apply hUi
    intro j
    obtain ⟨hy2, hy26⟩ := QG.Scalar.Geometry.lower_X (by decide : 2 ≤ 6) ((hy j).1 6)
    change (∑ k : Fin a.rank, (ell c (coordinate c b k.val) (y j)) ^ 2) < R ^ 2
    rw [← combination_xNorm_two_sq hb]
    change (xNorm 2 (reconstructRank c b a.rank (y j))) ^ 2 < R ^ 2
    exact (sq_lt_sq₀ (Real.sqrt_nonneg _) hR.le).mpr
      (((reconstructRank_contract c hb a.rank hy2).trans (hy26.trans (hy j).2)).trans_lt hLR)

private theorem abs_date_le_of_wait_interior {d : History} {i : ℕ} {t : ℝ} (ht : t ∈ ScalarModel.interior d i) :
    |t| ≤ |waitTime d i| := by
  change min 0 (waitTime d i) < t ∧ t < max 0 (waitTime d i) at ht
  exact abs_le.mpr ⟨(le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le _)).trans ht.1.le,
    ht.2.le.trans (max_le (abs_nonneg _) (le_abs_self _))⟩

/-- A single compact coordinate neighborhood contains the reached samples at all admissible centres. -/
theorem goodFamily_reading_sample_carrier {c : Constants} {C : Chart c} {e : Canonical.Evolution C}
    {D : Set History} (hD : Canonical.GoodFamily e D) {i : ℕ} {K : Set Four} (hK : Inside D i K)
    {b : ℕ → Amp} (hb : XBasis b) {n : ℕ} (a : Sampling n)
    (hnodes : ∀ d ∈ D, ∀ p ∈ K, ∀ j, (p + a.offset j).1 ∈ ScalarModel.interior d i) :
    ∃ Q : Set (SampleSpace a), IsCompact Q ∧
      (∀ u ∈ Q, ∀ j, Canonical.TangentBuffer.OnBranch e.stationaryBranch (combination b (u j))) ∧
      ∀ d ∈ D, ∀ p ∈ K,
        (fun j k => ell c (coordinate c b k.val) (Canonical.segment e d i (p + a.offset j).1)) ∈
          _root_.interior Q := by
  obtain ⟨Q, hQ, hbranch, hcontains⟩ := canonical_reading_sample_carrier e hb a
  exact ⟨Q, hQ, hbranch, fun d hd p hp => hcontains _ fun j =>
    regular_segment_bound e (regular_of_goodFamily e hD hd) (hK.2 d hd).1
      (abs_date_le_of_wait_interior (hnodes d hd p hp j))⟩

end QG.Scalar.Fields
