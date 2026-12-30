import QG.Scalar.Laboratory.Dials.LabTriangleCalibration
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! The cutoff and the pose estimates depend only on the two labelled edges. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace NNReal Classical Matrix.Norms.Elementwise

namespace QG.Scalar.Measurements.Laboratory

open QG.ScalarModel hiding spatialBlock
open QG.ScalarModel.Lab QG.Boson QG.Scalar.Laboratory.LabTriangle
open private timeBlock spatialBlock from QG.Scalar.Laboratory.Dials.LabTriangleCalibration

set_option autoImplicit false

private abbrev Edges := Space3 × Space3

private def edgePair (X : Forty) : Edges := (edge X false, edge X true)

private theorem edgePair_norm_sub (X Y : Forty) :
    ‖edgePair X - edgePair Y‖ ≤ 2 * ‖X - Y‖ := by
  have hb (b : Bool) : ‖edge X b - edge Y b‖ ≤ 2 * ‖X - Y‖ := by
    let i : Fin 40 := if b then 2 else 1
    have he : edge X b - edge Y b = (X - Y) i - (X - Y) 0 := by
      change (X i - X 0) - (Y i - Y 0) = (X i - Y i) - (X 0 - Y 0)
      abel
    rw [he, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm (X - Y) i)
      (norm_le_pi_norm (X - Y) 0))
  change max ‖edge X false - edge Y false‖ ‖edge X true - edge Y true‖ ≤ _
  exact max_le (hb false) (hb true)

private def edgeGram (e : Edges) : Fin 3 → ℝ :=
  ![‖e.1‖ ^ 2, ‖e.2‖ ^ 2, ⟪e.1, e.2⟫_ℝ]

private theorem edgeGram_smooth : ContDiff ℝ 1 edgeGram := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_fst.norm_sq ℝ
  · exact contDiff_snd.norm_sq ℝ
  · exact contDiff_fst.inner ℝ contDiff_snd

private def edgeTrace (e : Edges) : ℝ := ‖e.1‖ ^ 2 + ‖e.2‖ ^ 2

private theorem edgeTrace_continuous : Continuous edgeTrace := by
  unfold edgeTrace
  fun_prop

private theorem edge_mem_ball {e : Edges} (he : edgeTrace e ≤ 4) :
    e ∈ Metric.closedBall (0 : Edges) 2 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  change max ‖e.1‖ ‖e.2‖ ≤ 2
  unfold edgeTrace at he
  exact max_le (by nlinarith [sq_nonneg ‖e.2‖]) (by nlinarith [sq_nonneg ‖e.1‖])

/-- The installed Gram cutoff is globally Lipschitz in the labelled positions. -/
theorem cutoff_gram_lipschitz :
    ∃ K : ℝ≥0, LipschitzWith K (fun X : Forty => triangle.ζ (gram X)) := by
  let f : Edges → ℝ := cutoff ∘ edgeGram
  have hs : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Edges) 2)
    intro e he
    apply edge_mem_ball
    by_contra! htr
    exact he (cutoff_zero _ (Or.inr htr.le))
  have hc : ContDiff ℝ 1 f := (cutoff_smooth 1).comp edgeGram_smooth
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hc one_ne_zero
  refine ⟨2 * K, LipschitzWith.of_dist_le_mul fun X Y => ?_⟩
  have h := hK.dist_le_mul (edgePair X) (edgePair Y)
  change dist (f (edgePair X)) (f (edgePair Y)) ≤ _
  simp only [dist_eq_norm] at h ⊢
  push_cast
  exact h.trans ((mul_le_mul_of_nonneg_left (edgePair_norm_sub X Y) K.coe_nonneg).trans_eq
    (by ring))

private def withEdges (e : Edges) (i : Fin 40) : Space3 :=
  if i = 1 then e.1 else if i = 2 then e.2 else 0

private theorem withEdges_edge (e : Edges) (b : Bool) :
    edge (withEdges e) b = if b then e.2 else e.1 := by
  cases b <;> norm_num [edge, withEdges]

private theorem withEdges_gram (e : Edges) : gram (withEdges e) = edgeGram e := by
  simp [Lab.gram, edgeGram, withEdges_edge]

private theorem withEdges_smooth : ContDiff ℝ 1 withEdges := by
  apply contDiff_pi.mpr
  intro i
  by_cases h₁ : i = 1
  · simpa only [withEdges, h₁, ite_true] using
      (contDiff_fst : ContDiff ℝ 1 (Prod.fst : Edges → Space3))
  by_cases h₂ : i = 2
  · subst i
    have h₂₁ : (2 : Fin 40) ≠ 1 := by decide
    simpa only [withEdges, h₂₁, ite_false, ite_true] using
      (contDiff_snd : ContDiff ℝ 1 (Prod.snd : Edges → Space3))
  simpa only [withEdges, h₁, h₂, ite_false] using
    (contDiff_const : ContDiff ℝ 1 (fun _ : Edges => (0 : Space3)))

private theorem frame_smoothAt {X : Forty} (hX : X ∈ good) :
    ContDiffAt ℝ 1 QG.Scalar.Laboratory.LabTriangle.frame X := by
  have he (b : Bool) : ContDiffAt ℝ 1 (fun Y : Forty => edge Y b) X :=
    (contDiffAt_apply ℝ Space3 (if b then 2 else 1) X).sub
      (contDiffAt_apply ℝ Space3 0 X)
  have h₁ : ContDiffAt ℝ 1 first X :=
    (((he false).norm ℝ (first_leg_ne_zero hX)).inv
      (norm_ne_zero_iff.mpr (first_leg_ne_zero hX))).smul (he false)
  have hr : ContDiffAt ℝ 1 QG.Scalar.Laboratory.LabTriangle.residual X :=
    (he true).sub ((h₁.inner ℝ (he true)).smul h₁)
  have h₂ : ContDiffAt ℝ 1 second X :=
    ((hr.norm ℝ (residual_ne_zero hX)).inv (norm_ne_zero_iff.mpr (residual_ne_zero hX))).smul hr
  have firstCoord (i : Axis) : ContDiffAt ℝ 1 (fun Y => first Y i) X :=
    (contDiff_piLp_apply 2).contDiffAt.comp X h₁
  have secondCoord (i : Axis) : ContDiffAt ℝ 1 (fun Y => second Y i) X :=
    (contDiff_piLp_apply 2).contDiffAt.comp X h₂
  have h₃ : ContDiffAt ℝ 1 third X := by
    apply (contDiffAt_piLp 2).mpr
    intro i
    fin_cases i <;>
      exact ((firstCoord _).mul (secondCoord _)).sub ((firstCoord _).mul (secondCoord _))
  have hAxis (i : Axis) : ContDiffAt ℝ 1 (fun Y => frameAxis Y i) X := by
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  exact (contDiff_piLp_apply 2).contDiffAt.comp X (hAxis j)

private theorem pose_matrix_eq {X : Forty} (hX : X ∈ good) :
    boostMatrix (triangle.pose X) = timeBlock + spatialBlock (QG.Scalar.Laboratory.LabTriangle.frame X) := by
  apply ContinuousLinearMap.ext
  intro p
  change (pose X).L p = _
  rw [pose_on_good hX]
  change (p.1, (QG.Scalar.Laboratory.LabTriangle.frame X).toEuclideanLin p.2) =
    (p.1 + 0, 0 + (QG.Scalar.Laboratory.LabTriangle.frame X).toEuclideanLin p.2)
  rw [add_zero, zero_add]

private theorem pose_edges {X : Forty} (hX : X ∈ good) :
    boostMatrix (triangle.pose (withEdges (edgePair X))) = boostMatrix (triangle.pose X) := by
  have he (b : Bool) : edge (withEdges (edgePair X)) b = edge X b := by
    cases b <;> simp [withEdges_edge, edgePair]
  have hg : withEdges (edgePair X) ∈ good := by
    simpa only [good, mem_ofPred_eq, Lab.gram, he] using hX
  rw [pose_matrix_eq hg, pose_matrix_eq hX]
  simp only [QG.Scalar.Laboratory.LabTriangle.frame, frameAxis, third, second, QG.Scalar.Laboratory.LabTriangle.residual, first, he]

private def poseRegion : Set Edges :=
  {e | 1/4 ≤ determinant (edgeGram e) ∧ edgeTrace e ≤ 4}

private theorem poseRegion_compact : IsCompact poseRegion := by
  have hd : Continuous (determinant ∘ edgeGram) := by
    have h : Continuous determinant := by unfold determinant; fun_prop
    exact h.comp edgeGram_smooth.continuous
  have hclosed : IsClosed poseRegion :=
    (isClosed_le continuous_const hd).inter (isClosed_le edgeTrace_continuous continuous_const)
  exact (isCompact_closedBall (0 : Edges) 2).of_isClosed_subset hclosed
    (fun _ he => edge_mem_ball he.2)

private theorem cutoff_nonzero_region {X : Forty} (h : triangle.ζ (gram X) ≠ 0) :
    edgePair X ∈ poseRegion := by
  constructor
  · exact (lt_of_not_ge fun hdet => h (cutoff_zero _ (Or.inl hdet))).le
  · exact (lt_of_not_ge fun htr => h (cutoff_zero _ (Or.inr htr))).le

/-- The pose matrix is Lipschitz on the set where the installed cutoff is nonzero. -/
theorem pose_matrix_lipschitzOn :
    ∃ K : ℝ≥0, LipschitzOnWith K (boostMatrix ∘ triangle.pose)
      {X : Forty | triangle.ζ (gram X) ≠ 0} := by
  let f (e : Edges) := timeBlock + spatialBlock (QG.Scalar.Laboratory.LabTriangle.frame (withEdges e))
  have hg {e : Edges} (he : e ∈ poseRegion) : withEdges e ∈ good := by
    change 0 < determinant (gram (withEdges e))
    rw [withEdges_gram]
    exact (by norm_num : (0 : ℝ) < 1/4).trans_le he.1
  have hf : LocallyLipschitzOn poseRegion f := by
    intro e he
    have hframe := (frame_smoothAt (hg he)).comp e withEdges_smooth.contDiffAt
    have hblock : ContDiff ℝ 1 spatialBlock :=
      spatialBlock.toContinuousLinearMap.contDiff
    have hd : ContDiffAt ℝ 1 f e := contDiffAt_const.add (hblock.contDiffAt.comp e hframe)
    obtain ⟨K, t, ht, hK⟩ := hd.exists_lipschitzOnWith
    exact ⟨K, t, nhdsWithin_le_nhds ht, hK⟩
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact poseRegion_compact hf
  refine ⟨2 * K, LipschitzOnWith.of_dist_le_mul fun X hX Y hY => ?_⟩
  have hXe := cutoff_nonzero_region hX
  have hYe := cutoff_nonzero_region hY
  have hXg : X ∈ good := (by norm_num : (0 : ℝ) < 1/4).trans_le hXe.1
  have hYg : Y ∈ good := (by norm_num : (0 : ℝ) < 1/4).trans_le hYe.1
  have hmatch (Z : Forty) (he : edgePair Z ∈ poseRegion) (hz : Z ∈ good) :
      (boostMatrix ∘ triangle.pose) Z = f (edgePair Z) :=
    (pose_edges hz).symm.trans (pose_matrix_eq (hg he))
  rw [hmatch X hXe hXg, hmatch Y hYe hYg]
  have h := hK.dist_le_mul _ hXe _ hYe
  rw [dist_eq_norm (edgePair X) (edgePair Y)] at h
  rw [dist_eq_norm X Y]
  push_cast
  exact h.trans ((mul_le_mul_of_nonneg_left (edgePair_norm_sub X Y) K.coe_nonneg).trans_eq
    (by ring))

end QG.Scalar.Measurements.Laboratory
