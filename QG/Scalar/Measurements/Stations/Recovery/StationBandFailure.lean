import QG.Scalar.BlackHoles.Records.Memory.BranchEntropy
import QG.Scalar.Measurements.Stations.Recovery.StationBandTail
import QG.Scalar.Measurements.Stations.Recovery.StationChecked

/-! Bind the coherent expansion error to the actual syndrome effect. -/

noncomputable section
open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical.StationRows
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open Records QG.Witness
open private ev_projection from QG.Scalar.BlackHoles.Records.Memory.BranchEntropy

set_option autoImplicit false

variable {N : ℕ} {k : Scale N} {C₅ : Encoder} {E : Code k C₅}
  {B R J : Hilbert}

/-- The residual may include arbitrary other systems. The terms supported
on small sets belong to one common subspace, before any measurement. -/
theorem band_rejection (D : Checked E B) (S : Split (Logical k) R J)
    (term : Finset (Fin k.s) → J.E)
    (small : ∀ A : Finset (Fin k.s), A.card ≤ k.s/80 →
      term A ∈ Submodule.span ℂ {w | ∃ u ∈ correctable E, ∃ y, w = S.pair u y})
    {ε : ℝ} (hε : ε ∈ Set.Icc (0:ℝ) 1)
    (large : ∀ A : Finset (Fin k.s), k.s/80 < A.card → ‖term A‖ ≤ ε^A.card) :
    (ev (∑ A, term A) (S.left.pull (1-D.project))).re ≤
      (2^k.s * ε^(k.s/80+1))^2 := by
  let P := S.left.pull (1-D.project)
  have hp : IsStarProjection D.project := ⟨D.idempotent,D.selfAdjoint⟩
  have hp' : IsStarProjection P := split_left_projection S hp.one_sub
  have hKill : Submodule.span ℂ {w | ∃ u ∈ correctable E, ∃ y, w = S.pair u y} ≤
      LinearMap.ker P.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro w ⟨u,hu,y,rfl⟩
    obtain ⟨v,rfl⟩ := D.range.symm ▸ (show u ∈ (correctable E : Set (Logical k).E) from hu)
    have hfix : D.project (D.project v) = D.project v := DFunLike.congr_fun D.idempotent v
    change S.left.pull (1-D.project) (S.pair (D.project v) y) = 0
    rw [S.first, sub_apply, one_apply_eq_self, hfix,sub_self]
    exact norm_eq_zero.mp (by rw [pairNorm,norm_zero,zero_mul])
  let bad := Finset.univ.filter (fun A : Finset (Fin k.s) => k.s/80 < A.card)
  have he : P (∑ A, term A) = P (∑ A ∈ bad, term A) := by
    rw [map_sum,map_sum]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro A hA h
    exact hKill (small A (le_of_not_gt fun hh => h (Finset.mem_filter.mpr ⟨hA,hh⟩)))
  rw [ev_projection hp',Complex.ofReal_re,he]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  exact (P.le_of_opNorm_le (IsStarProjection.norm_le P hp') _).trans (by
    rw [one_mul]
    exact uncorrected_bands_le term hε large)

/-- On the actual decoder input the failed effect includes the inner
isometry and uses the syndrome projection in the retained waste. -/
theorem checked_failure_le (D : Checked E B) (v : B.E)
    (term : Finset (Fin k.s) → D.input.E) (expand : D.read v = ∑ A, term A)
    (small : ∀ A : Finset (Fin k.s), A.card ≤ k.s/80 →
      term A ∈ Submodule.span ℂ {w | ∃ u ∈ correctable E, ∃ y, w = D.pre.pair u y})
    {ε : ℝ} (hε : ε ∈ Set.Icc (0:ℝ) 1)
    (large : ∀ A : Finset (Fin k.s), k.s/80 < A.card → ‖term A‖ ≤ ε^A.card) :
    (ev v D.failed).re ≤ (2^k.s * ε^(k.s/80+1))^2 := by
  rw [D.failed_eq,D.marginal]
  let P := D.pre.left.pull (1-D.project)
  change (⟪v,D.read.toContinuousLinearMap.adjoint (P (D.read v))⟫_ℂ).re ≤ _
  rw [D.read.toContinuousLinearMap.adjoint_inner_right]
  change (ev (D.read v) P).re ≤ _
  rw [expand]
  exact band_rejection D D.pre term small hε large

end QG.Scalar.Measurements.Stations
