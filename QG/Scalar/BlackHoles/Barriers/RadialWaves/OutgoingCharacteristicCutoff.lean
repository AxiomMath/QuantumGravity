import QG.ScalarModel.BlackHoles.Radial
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Localization of the outgoing speed without changing it on a compact
part of the chart. -/

noncomputable section

open Set Filter QG.ScalarModel.BH
open scoped ContDiff Topology

namespace QG.Scalar.Barriers

/-- A speed smooth on an open neighborhood of a compact set has a smooth,
compactly supported representative with the same values on that set. -/
theorem outgoingSpeed_compactExtension {K O : Set Plane} {c : Radial}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) (hc : ContDiffOn ℝ ∞ c O) :
    ∃ f : Radial, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ EqOn f c K := by
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hO hKO
  obtain ⟨χ, hχ, _, hsupport, hone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) isOpen_interior hK.isClosed hKL
  have hSupp : tsupport χ ⊆ L := by
    rw [tsupport, hsupport]
    exact closure_minimal interior_subset hL.isClosed
  have hχ₀ : HasCompactSupport χ := hL.of_isClosed_subset isClosed_closure hSupp
  refine ⟨χ * c, ?_, hχ₀.mul_right, fun p hp => ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p ∈ O
    · exact hχ.contDiffAt.mul (hc.contDiffAt (hO.mem_nhds hp))
    · have hout : p ∉ tsupport (χ * c) := fun h => hp (hLO (hSupp (tsupport_mul_subset_left h)))
      exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp hout)
  · change χ p * c p = c p
    rw [(hone p).mp hp, one_mul]

end QG.Scalar.Barriers
