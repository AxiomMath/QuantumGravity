import QG.Scalar.Scattering.LateTime.Groups.LateGroupRate
import QG.Scalar.Scattering.LateTime.Groups.LateGroupLeg

/-! The log-mass line of the physical active block, with spectators
in the original frequency variables. -/

noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

def lateGroupActive (m n : ℕ) : Finset (Fin (m+n)) :=
  Finset.univ.map (Fin.castAddEmb n)

def lateGroupLine (c : Constants) (ϑ : Cutoff) {m n : ℕ} (z : Shell n)
    (v : Space3) (q : Shell m) (y : ℝ) : Shell (m+n) :=
  Fin.append (c.hbar⁻¹ • shellAt q (massAt ϑ y) (momentumAt ϑ v y)) z

def lateGroupFrequency {n : ℕ} (π : SignedPhasePartition n) (k : Shell n) : ℝ :=
  ∑ a ∈ π, ‖lateGroupVector a.1 k‖

def lateGroupSlope {n : ℕ} (I : Finset (Fin n)) (π : SignedPhasePartition n)
    (k : Shell n) : ℝ :=
  lateGroupRate I π k / lateGroupEnergy I k

theorem late_group_factor {g n : ℕ} {π : SignedPhasePartition n} (hg : FieldBlocks g π)
    (c : Constants) (t : ℝ) (k : Shell n) :
    signedPhaseFactor c π t k = cis (-t * lateGroupFrequency π k) := by
  have he : signedPhaseEnergy c π k = c.hbar * lateGroupFrequency π k := by
    rw [signedPhaseEnergy,lateGroupFrequency,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hg.2.1 a ha,← Finset.smul_sum,norm_smul,Real.norm_of_nonneg c.quantum.le]
    simp only [lateGroupVector,Bool.false_eq_true,↓reduceIte,one_mul]
  rw [signedPhaseFactor,he,← mul_assoc,neg_mul,div_mul_cancel₀ _ c.quantum.ne']

end QG.Scalar.Scattering
