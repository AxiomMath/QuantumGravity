import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerExit
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitExitComparison

/-! A finite budget for the unexited component of the actual augmented
walk. Each block of visits removes the current top body level up to its
diagonal return error. The remaining evolution preserves the norm of
that error. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic

open private partnerLevelProjection_apply partnerLevelProjection_contract partnerSum_levels
  partnerLevelProjection_ground partnerCopiedShift partnerProjection_step partnerStep_bounded
  partnerExitStep_support partnerLevelMatrix_shift partnerLevelMatrix_mul partnerLevelMatrix_norm
  from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerExit
open private iterate_unitary_norm unitaryOp_pow_apply from QG.Scalar.BlackHoles.Microscopic.Partners.VisitExit
open private liveResidual_norm_le from QG.Scalar.BlackHoles.Microscopic.Partners.VisitExitComparison

variable {c : Constants} {x : Realized c} {s : IdleLaw.Setting} {d : Mesh s}
  {μ : Measure Mat3} {D : PartnerFrame.Data s μ} {H : Harmonics}

private abbrev Body := partnerBodyHilbert x d D
private abbrev Past : Submodule ℂ (Body (x := x) (d := d) (D := D)).E :=
  partnerSlotSupport x d D H (1 ≤ ·)
private abbrev Bounded (M : ℕ) (v : (Body (x := x) (d := d) (D := D)).E) :=
  ∀ i : PartnerBodyIndex d D, M < i.1 → v i = 0

section

variable (hs : 0 < spacing s) {C : Unitary (Body (x := x) (d := d) (D := D))
  (Body (x := x) (d := d) (D := D))}
variable (A : PartnerExitPropagation x d D H C)

private abbrev U := partnerExitStep x d D C
private abbrev block (m : ℕ) :=
  partnerCopiedShift x d D * partnerLevelMatrix x d D m (A.matrix m)

include hs A in
private theorem iterate_past_bounded {M : ℕ} {v : (Body (x := x) (d := d) (D := D)).E}
    (hv : v ∈ Past (H := H)) (hM : Bounded M v) (k : ℕ) :
    (U (C := C))^[k] v ∈ Past (H := H) ∧ Bounded M ((U (C := C))^[k] v) := by
  induction k with
  | zero => exact ⟨hv, hM⟩
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact ⟨by simpa using partnerExitStep_support x d D H hs C A 1 ih.1,
      partnerStep_bounded x d D H C A M _ ih.1 ih.2⟩

private theorem top_step {m : ℕ} (hm : 0 < m) {v : (Body (x := x) (d := d) (D := D)).E}
    (hv : v ∈ Past (H := H)) (hM : Bounded m v) :
    partnerLevelProjection x d D m ((U (C := C)) v) =
      block A m (partnerLevelProjection x d D m v) := by
  rw [partnerProjection_step]
  have hsum : partnerLevelProjection x d D m (C v) =
      ∑ l ∈ Finset.range (m + 1), partnerLevelProjection x d D m
        (C (partnerLevelProjection x d D l v)) := by
    rw [← map_sum, ← map_sum C, partnerSum_levels x d D m v hM]
  rw [hsum, Finset.sum_range_succ, Finset.sum_eq_zero (fun l hl =>
    A.lower l m (Finset.mem_range.mp hl) v hv), zero_add, A.same m hm v hv]
  rfl

include hs in
private theorem top_iterate {m : ℕ} (hm : 0 < m) {v : (Body (x := x) (d := d) (D := D)).E}
    (hv : v ∈ Past (H := H)) (hM : Bounded m v) (k : ℕ) :
    partnerLevelProjection x d D m ((U (C := C))^[k] v) =
      (block A m ^ k) (partnerLevelProjection x d D m v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp := iterate_past_bounded hs A hv hM k
    rw [Function.iterate_succ_apply', top_step A hm hp.1 hp.2, ih, pow_succ']
    rfl

private theorem without_level_norm (m : ℕ) (v : (Body (x := x) (d := d) (D := D)).E) :
    ‖v - partnerLevelProjection x d D m v‖ ≤ ‖v‖ := by
  apply lp.norm_mono (by norm_num)
  intro i
  change ‖v i - partnerLevelProjection x d D m v i‖ ≤ ‖v i‖
  rw [partnerLevelProjection_apply]
  split <;> simp

include hs in
/-- If every positive body row up to level `M` returns with norm at most
`ε` after `k` diagonal visits, the actual coherent walk leaves at most
`M * ε` of the initial norm after `M * k` visits. -/
theorem partnerTerminal_residual_le (M k : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hblock : ∀ m > 0, m ≤ M → ‖block A m ^ k‖ ≤ ε)
    {v : (Body (x := x) (d := d) (D := D)).E} (hv : v ∈ Past (H := H)) (hM : Bounded M v) :
    ‖liveResidual (partnerEmpty x d D) ((U (C := C))^[M * k] v)‖ ≤ (M : ℝ) * ε * ‖v‖ := by
  induction M generalizing v with
  | zero =>
    have he : partnerLevelProjection x d D 0 v = v := by
      simpa using partnerSum_levels x d D 0 v hM
    rw [partnerLevelProjection_ground] at he
    rw [Nat.zero_mul, Function.iterate_zero_apply]
    change ‖v - projector (partnerEmpty x d D) v‖ ≤ _
    rw [he, sub_self]
    simp
  | succ m ih =>
    let w := (U (C := C))^[k] v
    let b := partnerLevelProjection x d D (m + 1) w
    let z := w - b
    have hp := iterate_past_bounded hs A hv hM k
    have hb : b ∈ Past (H := H) := by
      intro i
      dsimp [b]
      rw [partnerLevelProjection_apply]
      split
      · exact hp.1 i
      · exact Submodule.zero_mem _
    have hz : z ∈ Past (H := H) := Submodule.sub_mem _ hp.1 hb
    have hzM : Bounded m z := by
      intro i hi
      change w i - b i = 0
      dsimp [b]
      rw [partnerLevelProjection_apply]
      split
      · exact sub_self _
      · rw [hp.2 i (by omega), sub_zero]
    have hw : ‖w‖ = ‖v‖ := iterate_unitary_norm _ _ _
    have hzn : ‖z‖ ≤ ‖v‖ := (without_level_norm (m + 1) w).trans_eq hw
    have hbn : ‖b‖ ≤ ε * ‖v‖ := by
      dsimp [b, w]
      rw [top_iterate hs A (by omega : 0 < m + 1) hv hM k]
      exact (((block A (m+1) ^ k).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hblock _ (by omega) le_rfl) (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (partnerLevelProjection_contract x d D _ v) hε)
    have htail := ih (fun l hl hlm => hblock l hl (by omega)) hz hzM
    let R : Op (Body (x := x) (d := d) (D := D)) := 1 - projector (partnerEmpty x d D)
    have hsplit : z + b = w := sub_add_cancel w b
    change ‖R ((U (C := C))^[(m + 1) * k] v)‖ ≤ _
    rw [Nat.succ_mul, Function.iterate_add_apply]
    change ‖R ((U (C := C))^[m * k] w)‖ ≤ _
    have he : (U (C := C))^[m * k] w = (U (C := C))^[m * k] z + (U (C := C))^[m * k] b := by
      simp only [← unitaryOp_pow_apply (U (C := C)) (m * k)]
      rw [← hsplit, map_add]
    rw [he, map_add]
    calc
      _ ≤ ‖R ((U (C := C))^[m * k] z)‖ + ‖R ((U (C := C))^[m * k] b)‖ := norm_add_le _ _
      _ ≤ (m : ℝ) * ε * ‖z‖ + ‖b‖ := add_le_add htail
        ((liveResidual_norm_le (partnerEmpty x d D) _).trans_eq (iterate_unitary_norm _ _ _))
      _ ≤ (m : ℝ) * ε * ‖v‖ + ε * ‖v‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hzn (by positivity)) hbn
      _ = _ := by push_cast; ring

private theorem block_pow_norm_le (m k : ℕ) (hk : 0 < k) :
    ‖block A m ^ k‖ ≤ (Fintype.card (PartnerLevelRows d D m) : ℝ)^2 * ‖A.matrix m ^ k‖ := by
  have hp (n : ℕ) : partnerLevelMatrix x d D m (A.matrix m) ^ (n+1) =
      partnerLevelMatrix x d D m (A.matrix m ^ (n+1)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ' (A.matrix m), ih, partnerLevelMatrix_mul]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  unfold block
  rw [(partnerLevelMatrix_shift x d D m _).symm.mul_pow, hp]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [mul_apply_eq_comp, unitaryOp_pow_apply, iterate_unitary_norm]
  exact ((partnerLevelMatrix x d D m (A.matrix m ^ (n+1))).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (partnerLevelMatrix_norm x d D m _) (norm_nonneg _))

include hs in
/-- The finite budget in terms of the norm of the literal vacuum return
matrix, with its complete set of legal augmented rows. -/
theorem partnerTerminal_residual_le_of_matrix (M k : ℕ) (hk : 0 < k)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hblock : ∀ m > 0, m ≤ M →
      (Fintype.card (PartnerLevelRows d D m) : ℝ)^2 * ‖A.matrix m ^ k‖ ≤ ε)
    {v : (Body (x := x) (d := d) (D := D)).E}
    (hv : v ∈ Past (H := H)) (hM : Bounded M v) :
    ‖liveResidual (partnerEmpty x d D) ((U (C := C))^[M * k] v)‖ ≤ (M : ℝ) * ε * ‖v‖ :=
  partnerTerminal_residual_le hs A M k hε
    (fun m hm hM => (block_pow_norm_le A m k hk).trans (hblock m hm hM)) hv hM

end

end QG.Scalar.Microscopic
