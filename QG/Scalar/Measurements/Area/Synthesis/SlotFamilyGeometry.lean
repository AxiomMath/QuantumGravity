import QG.Scalar.Measurements.Area.Synthesis.SlotGeometry
import QG.Scalar.Measurements.Area.Exterior.Operators
import QG.Scalar.Measurements.Area.LowBlock.Support
import QG.Scalar.BlackHoles.Records.Histories.Mesh

/-! Identification of the orthonormal centre frame and the actual
physical white projections. -/

noncomputable section

open Filter MeasureTheory Finset QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Scalar.Laboratory
open QG.Scalar.Records (degreeLines mem_degreeLines)
open QG.Scalar.Measurements.Area.LowBlock QG.Scalar.Measurements.Area.Exterior
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.Synthesis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 768

open private species ModesThrough toMode from QG.Scalar.BlackHoles.Records.Histories.Mesh


private theorem degreeLines_card_le (n : ℕ) :
    (degreeLines n).card ≤ 3 * (n + 1) * (2 * n + 1) := by
  classical
  have hcard : (degreeLines n).card ≤ Fintype.card (ModesThrough n) :=
    Finset.card_image_le.trans_eq Finset.card_univ
  refine hcard.trans ?_
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ s : ↥species, ∑ _ : Fin (n + 1), (2 * n + 1) := by
      refine Finset.sum_le_sum fun s _ => ?_
      rw [Fintype.card_sigma]
      refine Finset.sum_le_sum fun l _ => ?_
      exact (Fintype.card_subtype_le _).trans (by
        simp only [Fintype.card_fin]
        omega)
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
        Fintype.card_coe, Nat.mul_assoc]
      have hs : species.card = 3 := by simp [species]
      rw [hs]
      simp

theorem slot_degreeLines_card {a : ℝ} (ha : 1 ≤ a) :
    ((degreeLines ⌊a⌋₊).card : ℝ) ≤ 18*a^2 := by
  have h := Nat.floor_le (zero_le_one.trans ha)
  calc
    _ ≤ 3*((⌊a⌋₊ : ℝ)+1)*(2*(⌊a⌋₊ : ℝ)+1) := by exact_mod_cast degreeLines_card_le ⌊a⌋₊
    _ ≤ 3*(2*a)*(3*a) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [h, ha]) (by norm_num))
        (by linarith only [h, ha]) (by positivity) (by positivity)
    _ = _ := by ring

theorem slot_radial_norm_le (v : realFrameSpace) (j : ModeIndex) :
    ‖whiteRadialEquiv v j‖ ≤ ‖v‖ :=
  (lp.norm_apply_le_norm (by norm_num) (whiteRadialEquiv v) j).trans_eq (whiteRadialEquiv.norm_map v)

theorem slot_cut_mono {a T : ℝ} (hTa : T ≤ a) {y : realFrameSpace}
    (hT : whiteInfraredCut T y = y) : whiteInfraredCut a y = y := by
  rw [whiteInfraredCut_eq_self_iff_physicalSupport] at hT ⊢
  exact hT.mono fun _ hp h => hp (hTa.trans_lt h)

theorem slot_cut_selfAdjoint (β : ℝ) : IsSelfAdjoint (whiteInfraredCut β) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (mask_inner β)

theorem slot_moment_selfAdjoint (β : ℝ) (M : ℕ) :
    IsSelfAdjoint (whiteMomentProjection β M) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (whiteMomentProjection_inner β M)

theorem slot_residual_selfAdjoint (β : ℝ) (M : ℕ) : IsSelfAdjoint (whiteInfraredResidual β M) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪whiteInfraredCut β x - whiteMomentProjection β M x, y⟫_ℝ =
    ⟪x, whiteInfraredCut β y - whiteMomentProjection β M y⟫_ℝ
  rw [inner_sub_left, inner_sub_right, mask_inner, whiteMomentProjection_inner]

theorem slot_moment_norm_le (β : ℝ) (M : ℕ) : ‖whiteMomentProjection β M‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  have hSum : whiteMomentProjection β M v + whiteInfraredResidual β M v = whiteInfraredCut β v := by
    change _ + (whiteInfraredCut β - whiteMomentProjection β M) v = _
    rw [sub_apply]
    abel
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (whiteMomentProjection_orthogonal β M v v)
  rw [hSum] at h
  exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by linarith only [h, sq_nonneg ‖whiteInfraredResidual β M v‖])).trans
    (whiteInfraredCut_contract β v)

theorem slot_residual_norm_le (β : ℝ) (M : ℕ) : ‖whiteInfraredResidual β M‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  exact whiteInfraredResidual_contract β M v

theorem slot_cut_add_moment (β : ℝ) (M : ℕ) (v : realFrameSpace) :
    whiteInfraredCut β v = whiteInfraredResidual β M v + whiteMomentProjection β M v := by
  change _ = (whiteInfraredCut β - whiteMomentProjection β M) v + _
  rw [sub_apply, sub_add_cancel]

theorem slot_projection_selfAdjoint (E : Submodule ℝ realFrameSpace) [E.HasOrthogonalProjection] :
    IsSelfAdjoint E.starProjection :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr E.inner_starProjection_left_eq_right

theorem slot_projection_norm_le (E : Submodule ℝ realFrameSpace) [E.HasOrthogonalProjection] :
    ‖E.starProjection‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  exact E.norm_starProjection_apply_le v

theorem slot_projection_frame {ι : Type} [Fintype ι]
    (E : Submodule ℝ realFrameSpace) [E.HasOrthogonalProjection] (b : OrthonormalBasis ι ℝ E)
    (v : realFrameSpace) :
    E.starProjection v = slotFrameProjection (fun i => (b i).val) v := by
  have h := congrArg (fun z : E => z.val) (b.orthogonalProjectionOnto_apply_eq_sum v)
  exact h.trans (by simp only [slotFrameProjection, slotFrameAssemble, Submodule.coe_sum, Submodule.coe_smul])

theorem slot_assemble_frame_repr {ι : Type} [Fintype ι] (E : Submodule ℝ realFrameSpace)
    (b : OrthonormalBasis ι ℝ E) (v : E) :
    slotFrameAssemble (fun i => (b i).val) (fun i => b.repr v i) = v.val := by
  have h := congrArg (fun z : E => z.val) (b.sum_repr v)
  exact (by
    simpa only [slotFrameAssemble, Submodule.coe_sum, Submodule.coe_smul] using h)

theorem slot_cut_moment_sum {ι : Type} [Fintype ι] (β : ℝ) (M : ℕ)
    (v : ι → realFrameSpace) (p : ι → ℝ) :
    whiteInfraredCut β (∑ i, p i • whiteMomentProjection β M (v i)) =
      ∑ i, p i • whiteMomentProjection β M (v i) := by
  simp only [map_sum, map_smul, whiteInfraredCut_momentProjection]

end QG.Scalar.Measurements.Area.Synthesis
