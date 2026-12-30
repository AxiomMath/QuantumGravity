import QG.Scalar.Geometry.Spacetime.VerticalTransport
import QG.Scalar.Geometry.Spacetime.VerticalGrowth
import QG.Scalar.Geometry.Spacetime.CausalSeedNeighborhood
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Bounded

/-! Bounds for vertical connection transport over compact families of traces. -/

noncomputable section
open Set Matrix
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment QG.Scalar.Fields Gauge

private def frobeniusCoordinates :
    Tensor →ₗᵢ[ℝ] EuclideanSpace ℝ (Index × Index) where
  toLinearMap :=
    { toFun := fun M => WithLp.toLp 2 (fun i : Index × Index => M i.1 i.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  norm_map' M := by
    change ‖(WithLp.toLp 2 fun i : Index × Index => M i.1 i.2)‖ = ‖M‖
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow, frobenius_norm_def, ← Finset.sum_product',
      Finset.univ_product_univ]
    simp only [Real.rpow_two]

private theorem norm_at4_le (v : Four) (i : Index) : |at4 v i| ≤ ‖v‖ := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact norm_fst_le v
  · exact (PiLp.norm_apply_le v.2 _).trans (norm_snd_le v)

private theorem gamma_contraction_bound {g : Metric4} {q : Four} {M : ℝ}
    (hM : ∀ i, ‖gamma g i q‖ ≤ M) (v : Four) :
    ‖∑ i, at4 v i • gamma g i q‖ ≤ (4 * M) * ‖v‖ := by
  calc
    _ ≤ ∑ i, ‖at4 v i • gamma g i q‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Index, ‖v‖ * M := Finset.sum_le_sum fun i _ => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (norm_at4_le v i) (hM i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [Index, mul_comm, mul_left_comm, mul_assoc]

/-- The connection is bounded on every compact subset of a solved wait's
open slab, uniformly over all four derivative directions. -/
theorem SolvedWait.exists_connection_bound {c : Constants} {A : Wait} (hA : SolvedWait c A)
    {K : Set Four} (hK : IsCompact K) (hK' : ∀ p ∈ K, p.1 ∈ A.times) :
    ∃ M ≥ 0, ∀ p ∈ K, ∀ i, ‖gamma A.metric i p‖ ≤ M := by
  have hg (i : Index) : ContinuousOn (gamma A.metric i) K := by
    intro p hp
    have ht := hK' p hp
    have hN := (hA.times_open.prod (isOpen_univ : IsOpen (univ : Set Space3))).mem_nhds
      (show p ∈ A.times ×ˢ univ from ⟨ht, mem_univ _⟩)
    have hm : ContDiffAt ℝ 2 A.metric p := ADM.contDiffAt_metric_iff.mpr fun i j =>
      ((hA.metric_smooth i j).of_le (by simp)).contDiffAt hN
    have hn : IsUnit (A.metric p).det := isUnit_iff_ne_zero.mpr (hA.margins p ht).2.2.ne
    exact (ADM.connection_smooth_at hm hn i).continuousAt.continuousWithinAt
  choose m hm using fun i => hK.exists_bound_of_continuousOn (hg i)
  refine ⟨∑ i, max 0 (m i), Finset.sum_nonneg (fun _ _ => le_max_left _ _), ?_⟩
  intro p hp i
  exact ((hm i p hp).trans (le_max_right _ _)).trans
    (Finset.single_le_sum (fun j _ => le_max_left 0 (m j)) (Finset.mem_univ i))

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Transport relative to the earlier or later endpoint of an oriented
vertical trace. The exponent only uses the source and image time increments. -/
theorem OpenComparison.vertical_jacobian_bound {c : Constants} {A B : Wait}
    (F : OpenComparison A B) (hA : SolvedWait c A) (hB : SolvedWait c B)
    (hAt : ∀ p ∈ F.source, p.1 ∈ A.times)
    (hBt : ∀ q ∈ F.target, q.1 ∈ B.times)
    (hBs : ∀ q ∈ F.target, (B.metric q)ᵀ = B.metric q)
    (hVert : ∀ p : Four, p.1 ∈ A.times → metricPair (A.metric p) (1,0) (1,0) < 0)
    {C M N : ℝ} (hspeed : CausalSpeedBound B C) (hN : 0 ≤ N)
    {r : Space3} {a b : ℝ} (hab : a ≤ b)
    (hPath : ∀ s ∈ Icc a b, (s,r) ∈ F.source)
    (hMA : ∀ s ∈ Icc a b, ‖gamma A.metric 0 (s,r)‖ ≤ M)
    (hMB : ∀ s ∈ Icc a b, ∀ i, ‖gamma B.metric i (F.toFun (s,r))‖ ≤ N) :
    let J := fun s => jacobian F.toFun (s,r)
    let D := M * (b-a) + 4 * N * max 1 C * ((F.toFun (b,r)).1 - (F.toFun (a,r)).1)
    ‖J b‖ ≤ Real.exp D * ‖J a‖ ∧ ‖J a‖ ≤ Real.exp D * ‖J b‖ := by
  let Y : ℝ → Four := fun s => F.toFun (s,r)
  let v : ℝ → Four := fun s => fderiv ℝ F.toFun (s,r) (unit4 0)
  let J : ℝ → Tensor := fun s => jacobian F.toFun (s,r)
  let G : ℝ → Tensor := fun s => ∑ i, at4 (v s) i • gamma B.metric i (Y s)
  let H : ℝ → Tensor := fun s => J s * gamma A.metric 0 (s,r) - G s * J s
  let W : ℝ → ℝ := fun s => M * s + 4 * N * max 1 C * (Y s).1
  let L : ℝ → ℝ := fun s => M + 4 * N * max 1 C * (v s).1
  have hM := (norm_nonneg _).trans (hMA a ⟨le_rfl,hab⟩)
  have hY (s) (hs : s ∈ Icc a b) : HasDerivAt Y (v s) s :=
    F.image_vertical_hasDerivAt (hPath s hs)
  have hu (s) (hs : s ∈ Icc a b) : HasDerivAt (fun t => (Y t).1) (v s).1 s :=
    (ContinuousLinearMap.fst ℝ ℝ Space3).hasFDerivAt.comp_hasDerivAt s (hY s hs)
  have hVel (s) (hs : s ∈ Icc a b) : 0 < (v s).1 ∧ ‖v s‖ ≤ max 1 C * (v s).1 := by
    have hs' := hPath s hs
    have ht := hVert (s,r) (hAt _ hs')
    have htime : 0 < (v s).1 := ((F.future _ hs' (unit4 0) ht).mp (by norm_num [unit4]))
    have hC := hspeed (Y s) (hBt _ (F.maps hs')) (v s) htime.le
      ((F.isometry _ hs' (unit4 0) (unit4 0)) ▸ ht.le)
    refine ⟨htime, ?_⟩
    rw [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg htime.le]
    exact max_le (by
      simpa using mul_le_mul_of_nonneg_right (le_max_left 1 C) htime.le)
      (hC.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C) htime.le))
  have hW (s) (hs : s ∈ Icc a b) : HasDerivAt W (L s) s := by
    simpa only [W, L, id_eq, mul_one] using
      ((hasDerivAt_id s).const_mul M).fun_add ((hu s hs).const_mul (4 * N * max 1 C))
  have hJ (s) (hs : s ∈ Icc a b) : HasDerivAt J (H s) s := by
    have hg (i j : Index) : ContDiffOn ℝ 1 (fun q => B.metric q i j) F.target :=
      ((hB.metric_smooth i j).of_le (by simp)).mono fun q hq => ⟨hBt q hq, mem_univ _⟩
    exact F.jacobian_vertical_hasDerivAt (fun q hq => (hA.margins q (hAt q hq)).2.2.ne)
      (fun q hq => (hB.margins q (hBt q hq)).2.2.ne) hBs hg (hPath s hs)
  have hnorm (s) (hs : s ∈ Icc a b) : ‖H s‖ ≤ L s * ‖J s‖ := by
    have hG : ‖G s‖ ≤ 4 * N * (max 1 C * (v s).1) :=
      (gamma_contraction_bound (hMB s hs) (v s)).trans
        (mul_le_mul_of_nonneg_left (hVel s hs).2 (by positivity))
    calc
      _ ≤ ‖J s * gamma A.metric 0 (s,r)‖ + ‖G s * J s‖ := norm_sub_le _ _
      _ ≤ ‖J s‖ * ‖gamma A.metric 0 (s,r)‖ + ‖G s‖ * ‖J s‖ :=
        add_le_add (frobenius_norm_mul _ _) (frobenius_norm_mul _ _)
      _ ≤ ‖J s‖ * M + (4 * N * (max 1 C * (v s).1)) * ‖J s‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (hMA s hs) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hG (norm_nonneg _))
      _ = _ := by unfold L; ring
  have hmono : MonotoneOn (fun s => (Y s).1) (Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun s hs => (hu s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hu s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => (hu s (interior_subset hs)).deriv.symm ▸ (hVel s (interior_subset hs)).1.le)
  have hDiff : W b - W a =
      M * (b-a) + 4 * N * max 1 C * ((Y b).1 - (Y a).1) := by unfold W; ring
  have hWab : 0 ≤ W b - W a := by
    rw [hDiff]
    exact add_nonneg (mul_nonneg hM (sub_nonneg.mpr hab))
      (mul_nonneg (by positivity)
        (sub_nonneg.mpr (hmono ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab)))
  have hh (s) (hs : s ∈ Icc a b) :
      HasDerivAt (fun t => frobeniusCoordinates (J t)) (frobeniusCoordinates (H s)) s :=
    frobeniusCoordinates.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (hJ s hs)
  have hn (s) (hs : s ∈ Icc a b) :
      ‖frobeniusCoordinates (H s)‖ ≤ L s * ‖frobeniusCoordinates (J s)‖ := by
    simpa only [LinearIsometry.norm_map] using hnorm s hs
  have hEst := norm_le_exp_abs_sub_of_hasDerivAt hab hh hW hn
  simp only [LinearIsometry.norm_map, abs_of_nonneg hWab] at hEst
  rw [hDiff] at hEst
  exact hEst

end QG.Scalar.Geometry
