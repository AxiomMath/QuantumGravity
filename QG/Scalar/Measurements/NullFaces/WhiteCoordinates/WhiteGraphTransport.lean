import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhitePrefixGraphs
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteOrthogonalAdjustment
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic

/-! Uniform prefix bounds survive a finite-rank orthogonal adjustment whose
correction range lies in the weighted domain. -/

noncomputable section

open Set Submodule
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson

private theorem whiteGraph_size_of_correction {w : Space3 → ℝ} {K : Submodule ℝ realFrameSpace}
    (hK : K ≤ whiteWeightedDomain w) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ x : K, ‖whiteWeightedMap w (Submodule.inclusion hK x)‖ ≤ M * ‖x‖)
    (U : realFrameSpace ≃ₗᵢ[ℝ] realFrameSpace) (hU : ∀ x, U x - x ∈ K)
    (u : whiteWeightedDomain w) :
    ∃ hu : U u.val ∈ whiteWeightedDomain w,
      whiteGraphSize w ⟨U u.val, hu⟩ ≤ (1 + 2 * M) * whiteGraphSize w u := by
  let d : K := ⟨U u.val - u.val, hU u.val⟩
  let q := Submodule.inclusion hK d
  have hu : U u.val ∈ whiteWeightedDomain w :=
    (sub_add_cancel (U u.val) u.val) ▸ (whiteWeightedDomain w).add_mem q.property u.property
  refine ⟨hu, ?_⟩
  have he : (⟨U u.val, hu⟩ : whiteWeightedDomain w) = q + u :=
    Subtype.ext (sub_add_cancel _ _).symm
  have hd : ‖d‖ ≤ 2 * ‖u.val‖ := by
    change ‖U u.val - u.val‖ ≤ _
    calc
      _ ≤ ‖U u.val‖ + ‖u.val‖ := norm_sub_le _ _
      _ = _ := by rw [U.norm_map, two_mul]
  have hq : ‖whiteWeightedMap w q‖ ≤ M * (2 * ‖u.val‖) := by
    exact (hA d).trans (mul_le_mul_of_nonneg_left hd hM)
  simp only [whiteGraphSize, U.norm_map]
  rw [he, map_add]
  have h := (norm_add_le (whiteWeightedMap w q) (whiteWeightedMap w u)).trans
    (add_le_add hq le_rfl)
  nlinarith [mul_nonneg hM (norm_nonneg (whiteWeightedMap w u))]

set_option maxHeartbeats 1000000 in
/-- Both directions of the orthogonal adjustment are bounded on the
one-body graph, with one constant. -/
theorem whiteGraph_orthogonal_transport {w : Space3 → ℝ} (K : Submodule ℝ realFrameSpace)
    [FiniteDimensional ℝ K] (hK : K ≤ whiteWeightedDomain w)
    (U : realFrameSpace ≃ₗᵢ[ℝ] realFrameSpace) (hU : ∀ x, U x - x ∈ K) :
    ∃ C : ℝ, 1 ≤ C ∧ (∀ u : whiteWeightedDomain w,
      ∃ h : U u.val ∈ whiteWeightedDomain w, whiteGraphSize w ⟨U u.val, h⟩ ≤ C * whiteGraphSize w u) ∧
      (∀ u : whiteWeightedDomain w, ∃ h : U.symm u.val ∈ whiteWeightedDomain w,
        whiteGraphSize w ⟨U.symm u.val, h⟩ ≤ C * whiteGraphSize w u) := by
  let L : K →ₗ[ℝ] RealFrameAmbient := (whiteWeightedMap w).comp (Submodule.inclusion hK)
  let : NormedSpace ℝ RealFrameAmbient := NormedSpace.restrictScalars ℝ ℂ RealFrameAmbient
  let : NormedSpace ℝ realFrameSpace :=
    (inferInstance : InnerProductSpace ℝ realFrameSpace).toNormedSpace
  let : NormedSpace ℝ K :=
    { norm_smul_le := fun a x => by
        change ‖a • (x : realFrameSpace)‖ ≤ ‖a‖ * ‖(x : realFrameSpace)‖
        exact NormedSpace.norm_smul_le a (x : realFrameSpace) }
  have hL : Continuous L := LinearMap.continuous_of_finiteDimensional
    (𝕜 := ℝ) (E := K) (F' := RealFrameAmbient) L
  let A : K →L[ℝ] RealFrameAmbient := { toLinearMap := L, cont := hL }
  obtain ⟨M, hM, hA⟩ := ContinuousLinearMap.bound (𝕜 := ℝ) (𝕜₂ := ℝ) (E := K) (F := RealFrameAmbient) A
  have hV (x : realFrameSpace) : U.symm x - x ∈ K := by
    have h := hU (U.symm x)
    rw [U.apply_symm_apply] at h
    simpa only [neg_sub] using K.neg_mem h
  refine ⟨1 + 2 * M, le_add_of_nonneg_right (mul_nonneg (by norm_num) hM.le), ?_, ?_⟩
  · exact whiteGraph_size_of_correction hK hM.le hA U hU
  · exact whiteGraph_size_of_correction hK hM.le hA U.symm hV

/-- Apply an orthogonal change of coordinates to a white basis. -/
def whiteBasisMove (b : WhiteBasis) (U : realFrameSpace ≃ₗᵢ[ℝ] realFrameSpace) : WhiteBasis :=
  ⟨U.symm.trans b.repr⟩

theorem whiteBasisMove_apply (b : WhiteBasis) (U : realFrameSpace ≃ₗᵢ[ℝ] realFrameSpace)
    (i : ℕ) : whiteBasisMove b U i = U (b i) := rfl

theorem whiteBasisMove_project (b : WhiteBasis) (U : realFrameSpace ≃ₗᵢ[ℝ] realFrameSpace)
    (n : ℕ) (u : realFrameSpace) :
    project (whiteBasisMove b U) n u = U (project b n (U.symm u)) := by
  simp only [project, assemble, readout, whiteBasisMove_apply, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i _
  have h : ⟪U (b i.val), u⟫_ℝ = ⟪b i.val, U.symm u⟫_ℝ :=
    (congrArg (fun x : realFrameSpace => ⟪U (b i.val), x⟫_ℝ)
      (U.apply_symm_apply u).symm).trans (U.inner_map_map (b i.val) (U.symm u))
  rw [h]

/-- All prefixes of the moved basis obey one operator bound in the same
weighted graph. -/
theorem whitePrefixGraphBound_move {w : Space3 → ℝ} {b : WhiteBasis} {C : ℝ}
    (hC : 0 ≤ C) (hb : WhitePrefixGraphBound w b C)
    (K : Submodule ℝ realFrameSpace) [FiniteDimensional ℝ K] (hK : K ≤ whiteWeightedDomain w)
    (U : realFrameSpace ≃ₗᵢ[ℝ] realFrameSpace) (hU : ∀ x, U x - x ∈ K) :
    ∃ D : ℝ, 0 ≤ D ∧ WhitePrefixGraphBound w (whiteBasisMove b U) D := by
  obtain ⟨M, hM, hU', hV'⟩ := whiteGraph_orthogonal_transport K hK U hU
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  refine ⟨M * (C * M), by positivity, fun n u => ?_⟩
  obtain ⟨hv, hV⟩ := hV' u
  let v : whiteWeightedDomain w := ⟨U.symm u.val, hv⟩
  obtain ⟨hp, hP⟩ := hb n v
  let p : whiteWeightedDomain w := ⟨project b n v.val, hp⟩
  obtain ⟨hup, hUP⟩ := hU' p
  have h := whiteBasisMove_project b U n u.val
  refine ⟨h ▸ hup, ?_⟩
  calc
    _ = whiteGraphSize w ⟨U p.val, hup⟩ := congrArg (whiteGraphSize w) (Subtype.ext h)
    _ ≤ M * whiteGraphSize w p := hUP
    _ ≤ M * (C * whiteGraphSize w v) := mul_le_mul_of_nonneg_left hP hM0
    _ ≤ M * (C * (M * whiteGraphSize w u)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV hC) hM0
    _ = _ := by ring

end QG.Scalar.Laboratory
