import QG.Scalar.Measurements.NullFaces.Curvature.SeedKomarTipChart
import QG.Scalar.Measurements.NullFaces.Curvature.SeedStokesCurrent

/-! The background and original Green jets in a Cartesian neighborhood of the tip. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel QG.Scalar.Fields
open QG.Canonical.Null (Diamond)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff)
open QG.Geometry (UnitSphere)
open QG.Scalar.Measurements.Stations (station_metric_det station_scalar_smooth)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedKomar_cut_eventually from QG.Scalar.Measurements.NullFaces.Curvature.SeedKomarTipChart
open private seedStokes_signedRegular seedStokes_metric_entries
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedStokesCurrent
open private wardBackground_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardMatchedReads

set_option autoImplicit false
set_option maxHeartbeats 1700000

private theorem seedKomar_finite_local_bound {ι : Type*} [Fintype ι] {p : Four}
    {f : ι → Four → ℝ} (hf : ∀ i, ContinuousAt (f i) p) :
    ∃ B ≥ (1 : ℝ), ∀ᶠ y in 𝓝 p, ∀ i, |f i y| ≤ B := by
  let B := max 1 (∑ i, (|f i p|+1))
  refine ⟨B,le_max_left _ _,eventually_all.mpr fun i => ?_⟩
  have hlt : |f i p| < |f i p|+1 := by linarith
  have hle : |f i p|+1 ≤ ∑ j, (|f j p|+1) :=
    Finset.single_le_sum (f := fun j => |f j p|+1) (fun _ _ => by positivity) (Finset.mem_univ i)
  exact ((hf i).abs.eventually_lt_const (hlt.trans_le (hle.trans (le_max_right _ _)))).mono
    fun _ hy => hy.le

private theorem seedKomar_d4_continuous {f : Function4} {p : Four} (hf : ContDiffAt ℝ 1 f p)
    (k : Index) : ContinuousAt (d4 f k) p :=
  (hf.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {z : Label} {b : ℝ}

private theorem seedKomar_background_cut_bounds (D : Diamond e b z)
    {T : ℝ → ℝ} (hT : ContinuousAt T 0) (hDate : T 0 = D.future) :
    ∃ B ≥ (1 : ℝ), |c.gamma⁻¹| ≤ B ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ n : UnitSphere,
      SeedKomarBackgroundBounds D.g D.field (T r,r • n.val) B := by
  let p : Four := (T 0,0)
  let O : Set Four := Prod.fst ⁻¹' D.slab
  have hO : IsOpen O := D.regular.1.preimage continuous_fst
  have hp : p ∈ O := by
    change T 0 ∈ D.slab
    rw [hDate]
    exact D.regular.2.1 ⟨D.regular.2.2.1.le.trans D.regular.2.2.2.1.le,le_rfl⟩
  have hM (i j : Index) : ContDiffAt ℝ ∞ (fun y => D.g y i j) p :=
    (wardBackground_smooth D i j).contDiffAt (hO.mem_nhds hp)
  have hΦ := (station_scalar_smooth D).contDiffAt (hO.mem_nhds hp)
  have hG : ContinuousAt D.g p := (contDiffAt_metric_iff.mpr hM).continuousAt
  have hDet := station_metric_det D p hp
  have hInv : ContinuousAt (fun y => (D.g y)⁻¹) p :=
    (continuousAt_matrix_inv (D.g p) (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hDet.ne)).comp hG
  have hρ : ContinuousAt (fun y => massElement (D.g y)) p :=
    (Real.continuous_sqrt.continuousAt.comp (continuous_id.matrix_det.neg.continuousAt)).comp hG
  obtain ⟨B₁,hB₁,hρ'⟩ := seedKomar_finite_local_bound (ι := Unit) (f := fun _ y => massElement (D.g y))
    (fun _ => hρ)
  obtain ⟨B₂,hB₂,hI⟩ := seedKomar_finite_local_bound (ι := Index × Index)
    (f := fun i y => (D.g y)⁻¹ i.1 i.2)
    (fun i => (continuous_apply_apply i.1 i.2).continuousAt.comp hInv)
  obtain ⟨B₃,hB₃,hDG⟩ := seedKomar_finite_local_bound (ι := Index × Index × Index)
    (f := fun i => d4 (fun y => D.g y i.1 i.2.1) i.2.2)
    (fun i => seedKomar_d4_continuous ((hM i.1 i.2.1).of_le (by simp)) i.2.2)
  obtain ⟨B₄,hB₄,hDΦ⟩ := seedKomar_finite_local_bound
    (f := fun i => d4 D.field i) (fun i => seedKomar_d4_continuous (hΦ.of_le (by simp)) i)
  let B := B₁+B₂+B₃+B₄+|c.gamma⁻¹|
  have hB : 1 ≤ B := by dsimp [B]; linarith [abs_nonneg c.gamma⁻¹]
  have hγ : |c.gamma⁻¹| ≤ B := by dsimp [B]; linarith
  refine ⟨B,hB,hγ,?_⟩
  apply seedKomar_cut_eventually hT (P := fun y => SeedKomarBackgroundBounds D.g D.field y B)
  filter_upwards [hρ',hI,hDG,hDΦ,hO.mem_nhds hp] with y hyρ hyI hyDG hyDΦ hy
  exact ⟨(hyρ ()).trans (by dsimp [B]; linarith [abs_nonneg c.gamma⁻¹]),
    fun i j => (hyI (i,j)).trans (by dsimp [B]; linarith [abs_nonneg c.gamma⁻¹]),
    fun i j k => (hyDG (i,j,k)).trans (by dsimp [B]; linarith [abs_nonneg c.gamma⁻¹]),
    fun i => (hyDΦ i).trans (by dsimp [B]; linarith [abs_nonneg c.gamma⁻¹]),
    fun i j => ((wardBackground_smooth D i j).contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp),
    station_metric_det D y hy⟩

private theorem seedKomar_original_cut_bounds (D : Diamond e b z)
    {J R A : Source} (hR : Green c D.g D.field D.slab J R true)
    (hA : Green c D.g D.field D.slab J A false)
    {T : ℝ → ℝ} (hT : ContinuousAt T 0) (hDate : T 0 = D.future) :
    ∃ H ≥ (1 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ n : UnitSphere,
      SeedKomarPerturbationBounds (A-R) (T r,r • n.val) H (H/r) := by
  let p : Four := (T 0,0)
  let O : Set Four := Prod.fst ⁻¹' D.slab
  have hO : IsOpen O := D.regular.1.preimage continuous_fst
  have hp : p ∈ O := by
    change T 0 ∈ D.slab
    rw [hDate]
    exact D.regular.2.1 ⟨D.regular.2.2.1.le.trans D.regular.2.2.2.1.le,le_rfl⟩
  obtain ⟨hM,hΦ,hSym⟩ := seedStokes_signedRegular D hR hA
  have hG (i j : Index) := seedStokes_metric_entries hO hM i j
  have hG₀ (i j : Index) := (hG i j).contDiffAt (hO.mem_nhds hp)
  obtain ⟨H₁,hH₁,hV⟩ := seedKomar_finite_local_bound (ι := Index × Index)
    (f := fun i y => (A-R).1 y i.1 i.2) (fun i => (hG₀ i.1 i.2).continuousAt)
  obtain ⟨H₂,hH₂,hD⟩ := seedKomar_finite_local_bound (ι := Index × Index × Index)
    (f := fun i => d4 (fun y => (A-R).1 y i.1 i.2.1) i.2.2)
    (fun i => seedKomar_d4_continuous ((hG₀ i.1 i.2.1).of_le (by simp)) i.2.2)
  obtain ⟨H₃,hH₃,hS⟩ := seedKomar_finite_local_bound (ι := Unit) (f := fun _ => (A-R).2)
    (fun _ => (hΦ.contDiffAt (hO.mem_nhds hp)).continuousAt)
  let H := H₁+H₂+H₃
  have hH : 1 ≤ H := by dsimp [H]; linarith
  have hLocal : ∀ᶠ y in 𝓝 p, SeedKomarPerturbationBounds (A-R) y H H := by
    filter_upwards [hV,hD,hS,hO.mem_nhds hp] with y hyV hyD hyS hy
    exact ⟨fun i j => (hyV (i,j)).trans (by dsimp [H]; linarith),
      fun i j k => (hyD (i,j,k)).trans (by dsimp [H]; linarith),
      (hyS ()).trans (by dsimp [H]; linarith),
      fun i j => ((hG i j).contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp),
      hSym y hy⟩
  refine ⟨H,hH,?_⟩
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  filter_upwards [seedKomar_cut_eventually hT hLocal,hpos,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hB hr hsmall n
  have hHr : H ≤ H/r := (le_div_iff₀ (show 0 < r from hr)).2 (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (le_of_lt hsmall) (by linarith : 0 ≤ H))
  exact { hB n with metricDerivative := fun i j k => ((hB n).metricDerivative i j k).trans hHr }

end QG.Scalar.Laboratory
