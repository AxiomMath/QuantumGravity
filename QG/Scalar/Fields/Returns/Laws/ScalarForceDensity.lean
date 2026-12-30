import QG.Scalar.Fields.Returns.Laws.ScalarForceCone
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Finite positive sums of scalar stresses are dense in spatial TT momentum. -/

noncomputable section
open Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel QG.Geometry

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

private theorem scalarForce_smul (c : Constants) (s : ℝ) (f : Test) :
    scalarForce c (s • f) = (s^2) • scalarForce c f := by
  have he : gradientOuter (s • f) (s • f) = (s^2) • gradientOuter f f := by
    funext i j
    ext x
    change multiplyTest (testD i (s • f)) (testD j (s • f)) x = _
    simp [gradientOuter, multiplyTest_apply, smul_eq_mul]
    ring
  rw [scalarForce, he, map_smul, map_smul, smul_comm, scalarForce]

private def forcePoint (c : Constants) (f : Test) : spatialTT :=
  ⟨scalarForce c f, scalarForce_mem c f⟩

private def forceSums (c : Constants) : Set spatialTT :=
  {v | ∃ fs : List Test, (fs.map (forcePoint c)).sum = v}

private theorem forcePoint_sqrt (c : Constants) {s : ℝ} (hs : 0 ≤ s) (f : Test) :
    forcePoint c (Real.sqrt s • f) = s • forcePoint c f := by
  apply Subtype.ext
  change scalarForce c (Real.sqrt s • f) = _
  rw [scalarForce_smul, Real.sq_sqrt hs]
  rfl

private theorem forceSums_add {c : Constants} {u v : spatialTT}
    (hu : u ∈ forceSums c) (hv : v ∈ forceSums c) : u + v ∈ forceSums c := by
  obtain ⟨us, rfl⟩ := hu
  obtain ⟨vs, rfl⟩ := hv
  exact ⟨us ++ vs, by simp⟩

private theorem forceSums_smul {c : Constants} {s : ℝ} (hs : 0 ≤ s)
    {v : spatialTT} (hv : v ∈ forceSums c) : s • v ∈ forceSums c := by
  obtain ⟨fs, rfl⟩ := hv
  refine ⟨fs.map (fun f => Real.sqrt s • f), ?_⟩
  induction fs with
  | nil => simp
  | cons f fs ih =>
    simp only [List.map_cons, List.sum_cons, forcePoint_sqrt c hs, ih, smul_add]

private theorem forceSums_convex (c : Constants) : Convex ℝ (forceSums c) :=
  fun _ hu _ hv _ _ ha hb _ => forceSums_add (forceSums_smul ha hu) (forceSums_smul hb hv)

private theorem forceSums_dense (c : Constants) : Dense (forceSums c) := by
  intro x
  by_contra hx
  obtain ⟨L, a, hxa, hL⟩ := geometric_hahn_banach_point_closed
    (forceSums_convex c).closure isClosed_closure hx
  have h0 : (0 : spatialTT) ∈ forceSums c := ⟨[], rfl⟩
  have ha : a < 0 := by simpa using hL 0 (subset_closure h0)
  let w : spatialTT := (InnerProductSpace.toDual ℝ spatialTT).symm L
  have hw (f : Test) : 0 ≤ ⟪w, forcePoint c f⟫_ℝ := by
    rw [InnerProductSpace.toDual_symm_apply]
    by_contra! hf
    let s := a / L (forcePoint c f)
    have hs : 0 ≤ s := (div_pos_of_neg_of_neg ha hf).le
    have hsf := hL (s • forcePoint c f) (subset_closure
      (forceSums_smul hs (show forcePoint c f ∈ forceSums c from ⟨[f], by simp⟩)))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hf.ne] at hsf
    exact (lt_irrefl _ hsf)
  have hzero : w = 0 := by
    apply Subtype.ext
    exact scalarForce_spatialTT_dual w.property hw
  have hLzero : L x = 0 := by
    rw [← InnerProductSpace.toDual_symm_apply (x := x) (y := L)]
    change ⟪w, x⟫_ℝ = 0
    rw [hzero, inner_zero_left]
  linarith

/-- Every spatial TT momentum can be approximated by a finite sum of
the actual scalar configuration stresses with unit positive weights. -/
theorem scalarForce_spatialTT_approx (c : Constants) {v : TensorL2} (hv : WeakTT v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ fs : List Test, ‖(fs.map (scalarForce c)).sum - v‖ < ε := by
  obtain ⟨w, ⟨fs, rfl⟩, hw⟩ :=
    (Metric.mem_closure_iff.mp (forceSums_dense c (show spatialTT from ⟨v, hv⟩))) ε hε
  have he : ((fs.map (forcePoint c)).sum : TensorL2) = (fs.map (scalarForce c)).sum := by
    change spatialTT.subtype ((fs.map (forcePoint c)).sum) = _
    rw [map_list_sum, List.map_map]
    rfl
  refine ⟨fs, ?_⟩
  rw [dist_comm, dist_eq_norm] at hw
  change ‖(((fs.map (forcePoint c)).sum : spatialTT) : TensorL2) - v‖ < ε at hw
  simpa only [he] using hw

end QG.Scalar.Fields
