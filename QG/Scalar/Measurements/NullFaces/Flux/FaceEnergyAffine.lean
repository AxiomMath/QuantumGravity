import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyDensity
import QG.Scalar.Measurements.Stations.Rays.RadialClock
import QG.Scalar.Measurements.NullFaces.Flux.FaceAffine

/-! Absolute continuity and energy of the literal zero extension.
The radial Einstein equation controls the inverse clock through the tip. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff Topology NNReal ENNReal

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b : ℝ} {z : Label} {D : Diamond e b z} {positive : Bool}

open private faceAffine_image from QG.Scalar.Measurements.NullFaces.Flux.FaceAffine

private theorem affine_expands_dist (h : ∀ r ∈ Ioc 0 D.rim, 1 ≤ D.k (0,r))
    {u v : ℝ} (hu : u ∈ Icc 0 D.rim) (hv : v ∈ Icc 0 D.rim) :
    dist u v ≤ dist (D.affine u) (D.affine v) := by
  have h₁ (u v : ℝ) (hu : u ∈ Icc 0 D.rim) (hv : v ∈ Icc 0 D.rim) (hle : u ≤ v) :
      dist v u ≤ dist (D.affine v) (D.affine u) := by
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hle),
      abs_of_nonneg (sub_nonneg.mpr (D.affineClock.2.1.monotoneOn hu hv hle))]
    simpa only [one_mul] using affine_secant_lower D h hu hv hle
  rcases le_total u v with hle|hle
  · rw [dist_comm,dist_comm (D.affine u)]
    exact h₁ u v hu hv hle
  · exact h₁ v u hv hu hle

private theorem affine_lipschitz_of_radial (hk : ∀ r ∈ Ioc 0 D.rim, 1 ≤ D.k (0,r))
    {f g : ℝ → ℝ} (h₀ : g 0 = 0) (hf : f 0 = 0)
    (he : EqOn g (fun r => f (D.affine r)) (Ioc 0 D.rim)) {K : ℝ≥0}
    (hd : ∀ r ∈ Icc 0 D.rim, ContDiffAt ℝ 1 g r ∧ ‖deriv g r‖ ≤ K) :
    LipschitzOnWith K f (Icc 0 D.B) := by
  have hEq (r : ℝ) (hr : r ∈ Icc 0 D.rim) : f (D.affine r) = g r := by
    rcases hr.1.eq_or_lt with h|h
    · rw [← h,D.ends.1,hf,h₀]
    exact (he ⟨h,hr.2⟩).symm
  have hg : LipschitzOnWith K g (Icc 0 D.rim) :=
    (convex_Icc _ _).lipschitzOnWith_of_nnnorm_deriv_le
      (fun r hr => (hd r hr).1.differentiableAt one_ne_zero) (fun r hr => (hd r hr).2)
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  obtain ⟨r,hr,rfl⟩ := (faceAffine_image D).symm ▸ hu
  obtain ⟨s,hs,rfl⟩ := (faceAffine_image D).symm ▸ hv
  rw [hEq r hr,hEq s hs]
  exact (hg.dist_le_mul _ hr _ hs).trans
    (mul_le_mul_of_nonneg_left (affine_expands_dist hk hr hs) K.coe_nonneg)

/-- Transfer only the first radial derivative. The pointwise
representative at both ends agrees with the original Green read. -/
theorem faceEnergyDomain_of_radial_decay (hk : ∀ r ∈ Ioc 0 D.rim, 1 ≤ D.k (0,r))
    {F : Profile} (hoff : ∀ j t, t ∉ Ioo 0 D.B → F j t = 0)
    {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ j, ∃ f : ℝ → ℝ, f 0 = 0 ∧
      EqOn f (fun r => F j (D.affine r)) (Ioc 0 D.rim) ∧
      ∀ r ∈ Icc 0 D.rim, ContDiffAt ℝ 1 f r ∧ ‖deriv f r‖ ≤ M/((j.degree:ℝ)+1)^4) :
    energyDomain positive D.B F := by
  have hb : 0 < D.B := D.regular.2.2.2.2.2.2.1
  let K (j : ModeIndex) : ℝ≥0 := ⟨M/((j.degree:ℝ)+1)^4,by positivity⟩
  have hL (j) : LipschitzOnWith (K j) (F j) (Icc 0 D.B) := by
    obtain ⟨f,hf,he,hd'⟩ := hd j
    exact affine_lipschitz_of_radial hk hf (hoff j 0 (by simp)) he hd'
  refine faceEnergyDomain_of_decay hb (fun j => ⟨?_,hoff j⟩) (fun j => ?_) (C := M) ?_
  · have hm := (hL j).continuousOn.measurable_piecewise
      (g := fun _ => 0) continuousOn_const measurableSet_Icc
    have he : (Icc 0 D.B).piecewise (F j) (fun _ => 0) = F j := by
      funext t
      by_cases ht : t ∈ Icc 0 D.B
      · exact piecewise_eq_of_mem _ _ _ ht
      · rw [piecewise_eq_of_notMem _ _ _ ht]
        exact (hoff j t (fun hu => ht (Ioo_subset_Icc_self hu))).symm
    rwa [he] at hm
  · apply LipschitzOnWith.absolutelyContinuousOnInterval (K := K j)
    rw [uIcc_of_le hb.le]
    exact hL j
  · exact fun j _ ht => norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ht.1 ht.2) (hL j)

end QG.Scalar.Measurements.Stations
