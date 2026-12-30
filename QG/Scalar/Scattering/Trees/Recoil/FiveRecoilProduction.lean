import QG.Scalar.Scattering.Trees.Recoil.RecoilCentre
import QG.Scalar.Scattering.Trees.Vertices.FivePositive

/-! The checked central recoil coefficient supplies actual positive,
normalized three-graviton packet witnesses. -/

noncomputable section
open Filter
open scoped Topology ComplexOrder
namespace QG.Scalar.Scattering
open ScalarModel Canonical

variable {c : Constants} {x : Realized c}

theorem five_brackets_at_packet_centre (p : Packets x) (d : ℝ) (hd : 0 < d) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u v, aroundFive d (199/10000) δ u v → 0 < bracketTree p u v := by
  have hη : (199/10000 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  refine five_bracket_positive p d _ hd hη ?_
  rw [recoil_at_packet_centre c d hd]
  exact Complex.pos_iff.mpr ⟨fiveCoefficient_pos c d _ hd hη, rfl⟩

/-- For every positive incoming energy scale there are normalized incident
scalar and outgoing three-graviton packets with a positive tree bracket.
The same packets lie in the fixed hard supports used for the dated limits. -/
theorem exists_positive_five_packets (p : Packets x) (d : ℝ) (hd : 0 < d) :
    ∃ δ > (0 : ℝ), ∃ u v, aroundFive d (199/10000) δ u v ∧ ‖p.inject 2 u‖ = 1 ∧
      ‖p.inject 3 v‖ = 1 ∧ 0 < bracketTree p u v ∧
      Hard (Metric.closedBall (fiveIn d (199/10000)) δ)
        (Metric.closedBall (fiveOut d (199/10000)) δ) := by
  have hhard := five_hard d (199/10000) hd (by constructor <;> norm_num)
  obtain ⟨δ, hδ, hard, positive⟩ :=
    (eventually_mem_nhdsWithin.and (hhard.and (five_brackets_at_packet_centre p d hd))).exists
  obtain ⟨u, v, huv, hu, hv⟩ := five_packets p d δ hd hδ hard
  exact ⟨δ, hδ, u, v, huv, hu, hv, positive u v huv, hard⟩

/-- The normalized dated and stationary limits in both directions use the
verified central coefficient. The hard estimates and dated Gram laws are the
remaining analytic suppliers. -/
theorem probabilities_at_packet_centre {w : Field x} {f : Factors x} {p : Packets x}
    {z : Residues p f w} (m : Ends z) (hh : HardEstimates m) (hf : Canonical.FiveLegs m)
    (hg : ∀ d > (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u v, aroundFive d (199/10000) δ u v →
      DiagonalGram m u ∧ DiagonalGram m v) : BothProbabilities m :=
  both_probabilities m hh hf hg (five_brackets_at_packet_centre p)

end QG.Scalar.Scattering
