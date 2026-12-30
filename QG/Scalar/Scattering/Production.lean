import QG.Scalar.Scattering.Trees.Vertices.FivePackets
import QG.Scalar.Scattering.Gram

/-! Exclusive production at η = 199/10000, including the exchanged reading.
The hard estimates, positivity of the packet tree and the marked Gram bound
are the analytic inputs to this implication. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace ComplexOrder ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel Canonical

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
variable {p : Packets x} {z : Residues p f w}

theorem trial_orthogonal {r s : ℕ} (p : Packets x) (hrs : r ≠ s)
    {u : Sector r} {v : Sector s} (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v))
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) :
    ∀ᶠ n in atTop, ⟪p.inject r (rescalePacket (a n) u),
      p.inject s (rescalePacket (a n) v)⟫_ℂ = 0 := by
  filter_upwards [(tendsto_nhdsWithin_iff.mp ha).2] with n hn
  exact inject_orthogonal p hrs (ordered_rescale c _ hn u hu) (ordered_rescale c _ hn v hv)

/-- Both physical dates and both stationary readings use the same pair of
unit vectors. No nonemptiness or independent normalization premise is needed. -/
theorem both_probabilities (m : Ends z) (hHard : HardEstimates m) (hFive : Canonical.FiveLegs m)
    (hGram : ∀ d > (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u v, aroundFive d (199/10000) δ u v →
      DiagonalGram m u ∧ DiagonalGram m v)
    (hpos : ∀ d > (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u v, aroundFive d (199/10000) δ u v →
      0 < bracketTree p u v) : BothProbabilities m := by
  intro d hd
  have hUV := five_hard d (199/10000) hd (by constructor <;> norm_num)
  obtain ⟨δ, hδ, hard, gram, pos⟩ :=
    (eventually_mem_nhdsWithin.and (hUV.and ((hGram d hd).and (hpos d hd)))).exists
  refine ⟨δ, hδ, five_packets p d δ hd hδ hard, ?_⟩
  rintro u v ⟨huv, hu, hv⟩
  refine ⟨pos u v huv, ?_⟩
  intro a t ha i j dated
  obtain ⟨hF, hG, hsc, htt⟩ := aroundFive_packets c huv hard
  have hsc' : ∀ r ∈ ({u} : Set (Sector 2)), ScalarPair r := by simpa using hsc
  have htt' : ∀ r ∈ ({v} : Set (Sector 3)), TensorTriple r := by simpa using htt
  have ho := (hF.1 u rfl).2.1
  have ho' := (hG.1 v rfl).2.1
  obtain ⟨gs, gt⟩ := gram u v huv
  have ns := testedNorm_limit m ho hu gs i ha.1 t
  have nt := testedNorm_limit m ho' hv gt j ha.1 t
  let date := fun k => if dated then some (t k) else none
  constructor
  · exact observed_limit m (by decide) i j u v a date ha.1
      (trial_orthogonal p (by decide) ho' ho ha.1) (ns false dated) (nt true dated)
      (five_hardError m hFive hard hF hG hsc' htt' rfl rfl ha i j hHard dated)
  · obtain ⟨_, _, _, heq⟩ := (five_hardError_dated m hFive hard hF hG hsc' htt'
      (Set.mem_singleton u) (Set.mem_singleton v) ha i j 1 zero_lt_one).exists
    have rev := observed_limit m (by decide) j i v u a date ha.1
      (trial_orthogonal p (by decide) ho ho' ha.1) (nt false dated) (ns true dated)
      (five_hardError_reverse m hFive hard hF hG hsc' htt' rfl rfl ha i j hHard
        (hard_swap hard) dated)
    rw [heq, Complex.norm_conj] at rev
    exact rev

end QG.Scalar.Scattering
