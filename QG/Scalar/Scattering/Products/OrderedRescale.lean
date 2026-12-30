import QG.Scalar.Scattering.Products.OrderedComparison
import QG.Scalar.Scattering.Products.OrderedUniform

/-! Free comparison at small scale, uniformly in the date on compact
sets of ordered packets. In particular the actual measured norms converge
for every pair of date sequences. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Boson

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
  {w : Field x} {z : Residues p f w} {M : Ends z} {n : ℕ}
  {S : Sectors x.H} {T : Op x.H} {A : Shear c}
  (hm : OrderedColumns S T M) (hT : OrderedVertex S A T) (hF : x.F = S.fock c.hbar)

include hm hT hF

theorem OrderedColumns.rescale_uniform (j : Fin n → MarkKind)
    {U : Set (Sector n)} (hU : PacketCompact c U) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ t : ℝ, ∀ u ∈ U, ‖orderedError M j t a u‖ < ε := by
  have hpos : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  have h := ordered_uniform (c := c) (𝓝[>] (0 : ℝ)) (Set.univ : Set ℝ)
    (fun a t u => orderedError M j t a u) (RingHom.id ℂ)
  suffices ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ t ∈ (Set.univ : Set ℝ), ∀ u ∈ U,
      ‖orderedError M j t a u‖ < ε from
    this.mono fun _ ha t => ha t (Set.mem_univ t)
  refine h ?_ ?_ ?_ hU ε hε
  · filter_upwards [hpos] with a ha t _ u v hu hv d
    exact orderedError_linear M j t ha hu hv d
  · obtain ⟨B,hB,hb⟩ := hm.error_bound j
    exact ⟨B,hB,hpos.mono fun a ha t _ => hb t a ha⟩
  · intro g hg δ hδ
    by_contra hbad
    have hfreq : ∃ᶠ a in 𝓝[>] (0 : ℝ), ∃ t : ℝ,
        δ ≤ ‖orderedError M j t a (invariant c (productLabel g))‖ := by
      simpa only [Set.mem_univ, forall_true_left, not_forall, not_lt] using
        (not_eventually.mp hbad)
    obtain ⟨a,ha,hlarge⟩ := exists_seq_forall_of_frequently hfreq
    choose t ht using hlarge
    have hs := (tendsto_zero_iff_norm_tendsto_zero.mp
      (hm.product_limit hT hF j ha t hg)).eventually_lt_const hδ
    obtain ⟨k,hk⟩ := hs.exists
    exact (ht k).not_gt hk

theorem OrderedColumns.measured_norm (j : Fin n → MarkKind)
    {u : Sector n} (hu : Ordered (cartesian c u)) {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝[>] 0)) (t : ℕ → ℝ) :
    Tendsto (fun k => ‖M.C n j (t k) (rescalePacket (a k) u)‖)
      atTop (𝓝 ‖p.inject n u‖) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ha.eventually (hm.rescale_uniform hT hF j (ordered_compact_singleton hu) ε hε),
    (tendsto_nhdsWithin_iff.mp ha).2] with k hk hpos
  have h : 0 < a k := hpos
  have hsmall := hk (t k) u (Set.mem_singleton _)
  unfold orderedError at hsmall
  have hdiff := (abs_norm_sub_norm_le _ _).trans_lt hsmall
  rw [x.J.norm_map, free_norm, inject_rescale p _ h hu] at hdiff
  exact (Real.dist_eq _ _).trans_lt hdiff

theorem OrderedColumns.testedNorm (j : EndKind n) {u : Sector n}
    (ho : Ordered (cartesian c u)) (hu : ‖p.inject n u‖ = 1)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) (t : ℕ → Dates) (out dated : Bool) :
    Tendsto (fun k => ScalarModel.testedNorm M j (rescalePacket (a k) u) out
      (if dated then some (t k) else none)) atTop (𝓝 1) := by
  have hpos : ∀ᶠ k in atTop, 0 < a k := (tendsto_nhdsWithin_iff.mp ha).2
  cases dated with
  | false =>
    exact tendsto_const_nhds.congr' (hpos.mono fun k hk =>
      hu.symm.trans (inject_rescale p (a k) hk ho).symm)
  | true =>
    cases j with
    | none =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hpos] with k hk
      simp [ScalarModel.testedNorm, Ends.column, free_norm, inject_rescale p _ hk ho, hu]
    | some j =>
      rw [← hu]
      exact hm.measured_norm hT hF j ho ha (fun k =>
        if out then (t k).outgoing else (t k).incoming)

end QG.Scalar.Scattering
