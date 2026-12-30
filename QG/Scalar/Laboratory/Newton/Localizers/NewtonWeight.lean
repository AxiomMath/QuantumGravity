import QG.Scalar.Integration.Propagation.RegisteredJointMarginals

/-! Energy and joint graph bounds for the two versions of `sp:II:dy:moving`. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition QG.Spectral

set_option autoImplicit false

/-- In the joint version a bounded window also bounds the fluctuation count. -/
inductive NewtonWeight
  | energy
  | joint

namespace NewtonWeight

variable {H : Hilbert} {c : Constants} {S : Sectors H}

def spectrum (w : NewtonWeight) (c : Constants) (S : Sectors H) : Spectrum H :=
  match w with
  | energy => (S.fock c.hbar).energy
  | joint => S.jointEnergy c.hbar 1

theorem nonnegative (w : NewtonWeight) (c : Constants) (S : Sectors H) :
    (w.spectrum c S).nonnegative := by
  cases w
  · exact (S.energyScale c.quantum).nonnegative
  · exact S.joint_nonnegative c.quantum zero_le_one

/-- Project the bound to free energy on the same vector, at the same order. -/
theorem free (w : NewtonWeight) {p K : ℝ} (hp : 0 ≤ p) {v : H.E}
    (hv : (w.spectrum c S).graphBound p v K) :
    (S.fock c.hbar).energy.graphBound p v K := by
  cases w
  · exact hv
  obtain ⟨z,hz,hzN⟩ := hv
  obtain ⟨y,hy,hyN⟩ := (QG.Scalar.Integration.JointOrders.marginals (S := S) c.quantum hp hz).2
  exact ⟨y,hy,hyN.trans hzN⟩

/-- Use the actual joint entrance estimate with either spectral cutoff. -/
theorem of_joint (w : NewtonWeight) {p K : ℝ} (hp : 0 ≤ p) {v : H.E}
    (hv : (S.jointEnergy c.hbar 1).graphBound p v K) :
    (w.spectrum c S).graphBound p v K := by
  cases w
  · exact joint.free (c := c) (S := S) hp hv
  · exact hv

end NewtonWeight
end QG.Scalar.Laboratory
