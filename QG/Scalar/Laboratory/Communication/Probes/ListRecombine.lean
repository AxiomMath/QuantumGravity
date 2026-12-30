import QG.Scalar.Laboratory.Communication.Probes.ListNormalize
import QG.Scalar.Fields.SplitStress.LabSplitHigherLimit

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral
open private NormalSummable normal_sub from QG.Scalar.Fields.SplitStress.LabSplitNormalPairCore

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {m d e : ℕ} {a : Fin m → Bool}

variable {H : Hilbert} (c : Constants) (S : Sectors H)

theorem joint_recombine (hu : d + e ≤ 4) {K T : Modes d × Modes e → ℂ}
    (hK : MemLp (costly 0 K) 2 ((dm d).prod (dm e)))
    (hT : MemLp (costly 0 T) 2 ((dm d).prod (dm e)))
    {A B : ℝ} (hMain : JointEstimate c S T A) (hSmall : JointEstimate c S (K - T) B) :
    JointEstimate c S K (A+B) := by
  have hSummable (L : Modes d × Modes e → ℂ) (hL : MemLp (costly 0 L) 2 ((dm d).prod (dm e))) :
      NormalSummable S (graphInverse (S.fock c.hbar).energy 3) L := by
    intro v w
    obtain ⟨hi, hs⟩ := labSplitHigherNormal_energy_integrable_summable S c.quantum hu hL v w
    exact ⟨hi, hs.of_norm⟩
  obtain ⟨P, _, hP⟩ := jointRestriction S c
  obtain ⟨V, hV, hFormV⟩ := hMain
  obtain ⟨W, hW, hFormW⟩ := hSmall
  refine ⟨V + W, (norm_add_le _ _).trans (add_le_add hV hW), ?_⟩
  intro v w
  have hSub := normal_sub S (hSummable K hK) (hSummable T hT) v (P w)
  rw [hP w] at hSub
  rw [add_apply, inner_add_right, hFormV, hFormW, hSub]
  abel

end QG.Scalar.Measurements.Laboratory
