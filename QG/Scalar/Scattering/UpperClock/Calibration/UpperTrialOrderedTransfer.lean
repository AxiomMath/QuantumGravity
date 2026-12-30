import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialTaylorWickTransfer

/-! Upward energy transfer of the actual polynomial words before shell
summation and rounded spectral selection. -/

noncomputable section
open Set
open scoped Polynomial

namespace QG.Scalar.Scattering
open ScalarModel

namespace TrialTransferUp

variable {H : Hilbert} {S : Spectrum H} {A B : Op H} {w : ℝ}

theorem smulReal (hA : TrialTransferUp S A w) (r : ℝ) :
    TrialTransferUp S (r • A) w := by
  intro b
  simpa only [mul_smul_comm, smul_mul_assoc] using congrArg (r • ·) (hA b)

theorem sub (hA : TrialTransferUp S A w) (hB : TrialTransferUp S B w) :
    TrialTransferUp S (A-B) w := by
  intro b
  rw [mul_sub, sub_mul, hA b, hB b, sub_mul]

private theorem finsetSum {ι : Type*} (f : ι → Op H) (I : Finset ι)
    (h : ∀ i ∈ I, TrialTransferUp S (f i) w) :
    TrialTransferUp S (∑ i ∈ I, f i) w := by
  intro b
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i hi => h i hi b)

/-- The maximal free-energy transfer of a saturated word is its
actual degree times the transfer of one operator factor. -/
theorem aeval (hA : TrialTransferUp S A w) (hw : 0 ≤ w) (p : ℝ[X]) :
    TrialTransferUp S (Polynomial.aeval A p) ((p.natDegree : ℝ)*w) := by
  rw [Polynomial.aeval_eq_sum_range]
  apply finsetSum
  intro n hn
  have hdeg : (n : ℝ) ≤ p.natDegree := by exact_mod_cast Finset.mem_range_succ_iff.mp hn
  exact ((hA.pow n).smulReal (p.coeff n)).mono (mul_le_mul_of_nonneg_right hdeg hw)

theorem one_sub (hA : TrialTransferUp S A w) (hw : 0 ≤ w) :
    TrialTransferUp S (1-A) w :=
  ((of_commutes (fun _ => Commute.one_left _)).mono hw).sub hA

end TrialTransferUp

end QG.Scalar.Scattering
