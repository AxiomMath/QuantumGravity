import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedReserve

/-! Synthesis of a dyadic family of occupied columns in the actual moving cells. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct
open scoped InnerProductSpace BigOperators ENNReal

namespace QG.Scalar.Binding.OccupiedSynthesis.Reserve

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
    {n : ℕ} {C τ : ℝ} (D : OccupiedReserve x p n C τ)

private abbrev J (a : Cell) : Iso (E c n a) x.H := D.attachment a

private theorem inRows :
    MovingReserveRows.InRows (J D) p (GlobalTableSpectrum.floor n) :=
  D.inRows

private theorem orthogonal :
    OrthogonalFamily ℂ (fun a => (E c n a).E) (J D) :=
  MovingReserveRows.inner_apart (J D) (inRows D)
    (GlobalTableSpectrum.pairwiseRows p x D.enclosure)
    (fun _ _ => D.sameScale)

variable (A : ∀ a : Cell, Between x.H (E c n a))
    (hA : ∀ (j : ℕ) (v : x.H.E) (s : Finset Cell),
      ∑ a ∈ s, ‖if a.dyad = j then A a v else 0‖ ^ 2 ≤ ‖v‖ ^ 2)

private def coordinate (j : ℕ) : x.H.E →ₗ[ℂ] lp (fun a => (E c n a).E) 2 where
  toFun v := ⟨fun a => if a.dyad = j then A a v else 0,
    memℓp_gen (by
      have hs := summable_of_sum_le (fun a => sq_nonneg ‖if a.dyad = j then A a v else 0‖)
        (hA j v)
      norm_num
      exact hs)⟩
  map_add' v w := by
    apply lp.ext
    funext a
    change (if a.dyad = j then A a (v + w) else 0) =
      (if a.dyad = j then A a v else 0) + (if a.dyad = j then A a w else 0)
    split_ifs <;> simp
  map_smul' z v := by
    apply lp.ext
    funext a
    change (if a.dyad = j then A a (z • v) else 0) =
      z • (if a.dyad = j then A a v else 0)
    split_ifs <;> simp

private theorem coordinate_apply (j : ℕ) (v : x.H.E) (a : Cell) :
    coordinate A hA j v a = if a.dyad = j then A a v else 0 :=
  rfl

private theorem coordinate_norm_le (j : ℕ) (v : x.H.E) : ‖coordinate A hA j v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hn := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (coordinate A hA j v)
  norm_num at hn
  rw [hn]
  simp only [coordinate_apply]
  exact Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) (hA j v)

/-- The good contraction attaches the selected coefficients to the physical
moving cells and takes their norm-convergent orthogonal sum. -/
def good (j : ℕ) : Op x.H :=
  (orthogonal D).linearIsometry.toContinuousLinearMap.comp
    ((coordinate A hA j).mkContinuous 1 (fun v =>
      by simpa only [one_mul] using coordinate_norm_le A hA j v))

private theorem good_apply (j : ℕ) (v : x.H.E) :
    good D A hA j v = (orthogonal D).linearIsometry (coordinate A hA j v) :=
  rfl

/-- The unconditionally convergent series uses the actual cell attachments. -/
theorem good_hasSum (j : ℕ) (v : x.H.E) :
    HasSum (fun a => if a.dyad = j then D.attachment a (A a v) else 0)
      (good D A hA j v) := by
  rw [good_apply]
  refine ((orthogonal D).hasSum_linearIsometry (coordinate A hA j v)).congr_fun ?_
  intro a
  simp only [coordinate_apply]
  split_ifs <;> simp

theorem good_norm_le (j : ℕ) : ‖good D A hA j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [good_apply, LinearIsometry.norm_map, one_mul]
  exact coordinate_norm_le A hA j v

/-- The full synthesis stays in the canonical ambient moving projection. -/
theorem good_moving (j : ℕ) (v : x.H.E) :
    D.fixed.moving (good D A hA j v) = good D A hA j v := by
  have hcell (a : Cell) (w : (E c n a).E) : D.fixed.moving (J D a w) = J D a w :=
    D.moving a w
  have h := (good_hasSum D A hA j v).mapL D.fixed.moving
  refine (h.congr_fun ?_).unique (good_hasSum D A hA j v)
  intro a
  split_ifs <;> simp only [hcell, map_zero]

/-- Each selected cell lies in a shifted marker row when its output is nonzero,
so the closed synthesis has no sectors of occupation below three. -/
theorem good_mem_source (j : ℕ) (v : x.H.E) :
    good D A hA j v ∈ BindingFixedSource.source x := by
  have hcell (a : Cell) (w : (E c n a).E) : J D a w ∈ BindingFixedSource.source x := by
    by_cases hz : J D a w = 0
    · rw [hz]
      exact (BindingFixedSource.source x).zero_mem
    · exact BindingFixedSource.rowSpan_subset p x a.scaleIndex true univ ((inRows D) a w hz).2
  apply (x.F.number.P (Iio (3 : ℝ))).isClosed_ker.mem_of_tendsto (good_hasSum D A hA j v)
  apply Eventually.of_forall
  intro s
  apply (BindingFixedSource.source x).sum_mem
  intro a _
  split_ifs
  · exact hcell a (A a v)
  · exact (BindingFixedSource.source x).zero_mem

/-- Distinct dyads have orthogonal synthesized ranges for all ambient inputs. -/
theorem good_inner_eq_zero {j k : ℕ} (hjk : j ≠ k) (v w : x.H.E) :
    ⟪good D A hA j v, good D A hA k w⟫_ℂ = 0 := by
  rw [good_apply, good_apply, LinearIsometry.inner_map_map, lp.inner_eq_tsum]
  have hz (a : Cell) : ⟪coordinate A hA j v a, coordinate A hA k w a⟫_ℂ = 0 := by
    simp only [coordinate_apply]
    by_cases ha : a.dyad = j
    · simp only [ite_eq_left ha, ite_eq_right (fun hb => hjk (ha.symm.trans hb)), inner_zero_right]
    · simp only [ite_eq_right ha, inner_zero_left]
  simp only [hz, tsum_zero]

end QG.Scalar.Binding.OccupiedSynthesis.Reserve

namespace QG.Scalar.Binding.OccupiedSynthesis

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
    {n : ℕ} {C τ : ℝ} (D : BindingReserveInputs.Data x p n C τ)
    (A : ∀ a : Cell, Between x.H (E c n a))
    (hA : ∀ (j : ℕ) (v : x.H.E) (s : Finset Cell),
      ∑ a ∈ s, ‖if a.dyad = j then A a v else 0‖ ^ 2 ≤ ‖v‖ ^ 2)

abbrev good (j : ℕ) : Op x.H :=
  Reserve.good (.original D) A hA j

theorem good_moving (j : ℕ) (v : x.H.E) :
    D.fixed.moving (good D A hA j v) = good D A hA j v :=
  Reserve.good_moving (.original D) A hA j v

end QG.Scalar.Binding.OccupiedSynthesis
