import QG.Scalar.Scattering.Collision.Angular.PacketNorm
import QG.Scalar.Scattering.Probability
import QG.Recognition.Fourier

/-! Stationary and free normalizations, and the passage from the dated diagonal Gram
estimate of Volume II to tested column norms. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Recognition

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
variable {p : Packets x} {z : Residues p f w} {n : ℕ}

theorem free_norm (t : ℝ) (v : x.H.E) : ‖x.F.free t v‖ = ‖v‖ := by
  have h : ⟪x.F.free t v, x.F.free t v⟫_ℂ = ⟪v,v⟫_ℂ := by
    rw [Fock.free, forwardWave, boundedPair x.F.energy (waveBB _) (waveBB _),
      ← waveNeg, ← waveAdd, neg_add_cancel, waveZero, boundedOne]
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (x.F.free t v), h,
    ← norm_eq_sqrt_re_inner (𝕜 := ℂ) v]

/-- Fixed packet form of the equal-count bound. The constant absorbs the
two fixed packet norms, and the time is arbitrary at each dilation. -/
def DiagonalGram (m : Ends z) (u : Sector n) : Prop :=
  ∀ j : Fin n → MarkKind, ∃ C b : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
    |‖m.C n j t (rescalePacket a u)‖^2 - ‖p.inject n u‖^2| ≤ C * (a^2 * |Real.log a|^b)

theorem marked_norm_limit (m : Ends z) (u : Sector n) (h : DiagonalGram m u)
    (hu : ‖p.inject n u‖ = 1) (j : Fin n → MarkKind) {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝[>] 0)) (t : ℕ → ℝ) :
    Tendsto (fun k => ‖m.C n j (t k) (rescalePacket (a k) u)‖) atTop (𝓝 1) := by
  obtain ⟨C, b, hbound⟩ := h j
  have hlim := ((power_mul_log_limit b).comp ha).const_mul C
  rw [mul_zero] at hlim
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [ha.eventually hbound, hlim.eventually (gt_mem_nhds hε)] with k hk he
  have hsq := (hk (t k)).trans_lt he
  rw [hu, sq_sub_sq, abs_mul] at hsq
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ hsq
  rw [mul_comm]
  exact le_mul_of_one_le_right (abs_nonneg _) (by
    apply le_trans _ (le_abs_self _)
    linarith [norm_nonneg (m.C n j (t k) (rescalePacket (a k) u))])

theorem testedNorm_limit (m : Ends z) {u : Sector n} (ho : Ordered (cartesian c u))
    (hu : ‖p.inject n u‖ = 1) (h : DiagonalGram m u) (j : EndKind n)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) (t : ℕ → Dates) (out dated : Bool) :
    Tendsto (fun k => testedNorm m j (rescalePacket (a k) u) out
      (if dated then some (t k) else none)) atTop (𝓝 1) := by
  have hpos : ∀ᶠ k in atTop, 0 < a k := (tendsto_nhdsWithin_iff.mp ha).2
  cases dated with
  | false =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hpos] with k hk
    exact (hu.symm.trans (inject_rescale p (a k) hk ho).symm)
  | true =>
    cases j with
    | none =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hpos] with k hk
      simp [testedNorm, Ends.column, free_norm, inject_rescale p _ hk ho, hu]
    | some j =>
      exact marked_norm_limit m u h hu j ha
        (fun k => if out then (t k).outgoing else (t k).incoming)

end QG.Scalar.Scattering
