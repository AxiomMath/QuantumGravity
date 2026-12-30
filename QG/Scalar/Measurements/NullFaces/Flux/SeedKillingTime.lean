import QG.Scalar.Measurements.NullFaces.Flux.SeedKillingRadial
import QG.Scalar.Measurements.NullFaces.Flux.SeedKillingGerm
import QG.Scalar.Measurements.NullFaces.Flux.SourceZeroPair
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimDiamondShiftRate

/-! The scalar at the strict rim detects the time component of a decaying gauge. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open Fields QG.Scalar.Laboratory QG.Boson QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Canonical.BH.RegularFlow

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b τ : ℝ} {z : Label}

open Bornology ScalarModel.Null Canonical.Null
open NativePilotAdmission (grazingUnitRadius grazingUnitRadius_norm grazingUnitRadius_scale)
open private rimSeed_diamond_scalar_zero from QG.Scalar.Measurements.Survey.Apparatus.PilotRimDiamondShiftRate
open private wardBackground_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardMatchedReads
open private original_symm from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein

variable {χ : Test} {θ : Param} {C a : ℝ}

/-- On the equator the scalar is identically zero. At the rim its derivative
in the cone direction is nonzero by Strict, so its time derivative is nonzero. -/
theorem seedKilling_time_ne (D : Diamond e b z) (hz : Seed c χ θ z)
    (hs : Strict D C true) {y : Space3} (hy : ‖y‖ = b) :
    fderiv ℝ D.field (0,y) (1,0) ≠ 0 := by
  have hb : 0 < b := D.regular.2.2.2.2.1
  have ht : (0 : ℝ) ∈ D.slab := D.regular.2.1 ⟨D.regular.2.2.1.le,D.regular.2.2.2.1.le⟩
  have hr : D.rim ∈ Ioc 0 D.rim := ⟨D.regular.2.2.2.2.2.1,le_rfl⟩
  have hf : DifferentiableAt ℝ D.field (0,y) :=
    ((station_scalar_smooth D).contDiffAt
      ((D.regular.1.preimage continuous_fst).mem_nhds ht)).differentiableAt (by simp)
  let n := grazingUnitRadius y
  have hn : ‖n‖ = 1 := grazingUnitRadius_norm (norm_pos_iff.mp (hy.trans_gt hb))
  let path (r : ℝ) := radialMap D.q (0,r) n
  have hp : path D.rim = (0,y) := by
    simp only [path,radialMap,D.ends.2.2.2]
    exact Prod.ext rfl (hy ▸ grazingUnitRadius_scale (norm_pos_iff.mp (hy.trans_gt hb)))
  have hU := D.chart.1.mem_nhds (D.chart.2.1 hr)
  have hq : DifferentiableAt ℝ (fun r => D.q (0,r)) D.rim :=
    (((D.chart.2.2.1 1).1.contDiffAt hU).differentiableAt (by simp)).comp D.rim
      (ContinuousLinearMap.inr ℝ ℝ ℝ).differentiableAt
  have hd : DifferentiableAt ℝ path D.rim := hq.fst.prodMk (hq.snd.smul_const n)
  have he : D.field ∘ path =ᶠ[𝓝 D.rim] (fun r => D.φ (0,r)) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hU]
      with r hr'
    exact ((D.chart.2.2.2 _ hr').2.2.2.2 n hn).1
  intro hzero
  let i := ContinuousLinearMap.inr ℝ ℝ Space3
  have hf₀ : D.field ∘ i = 0 := funext (rimSeed_diamond_scalar_zero hz ht)
  have hcomp : fderiv ℝ (D.field ∘ i) y = (fderiv ℝ D.field (0,y)).comp i :=
    (hf.hasFDerivAt.comp y i.hasFDerivAt).fderiv
  rw [hf₀] at hcomp
  simp only [Pi.zero_def,fderiv_const_apply] at hcomp
  have hz' (v : Four) : fderiv ℝ D.field (0,y) v = 0 := by
    have hv : fderiv ℝ D.field (0,y) (0,v.2) = 0 :=
      congrArg (fun g : Space3 →L[ℝ] ℝ => g v.2) hcomp.symm
    rw [show v = v.1 • ((1,0) : Four) + (0,v.2) by simp [Prod.smul_mk],map_add,map_smul,hzero,hv]
    simp
  have hpath : DifferentiableAt ℝ D.field (path D.rim) := hp.symm ▸ hf
  have hφ : φr D D.rim = 0 := by
    rw [Canonical.Null.φr,← he.deriv_eq,(hpath.hasFDerivAt.comp_hasDerivAt D.rim hd.hasDerivAt).deriv,hp,hz']
  have hpos := ((hs.2 _ hr).1 rfl).2.1
  rw [hφ,abs_zero] at hpos
  exact (inv_pos.mpr (zero_lt_one.trans_le hs.1)).not_ge hpos

/-- The spatial Killing equations and decay fix the spatial displacement.
The time derivative test fixes the remaining component in a neighbourhood
of each rim point. Propagate the zero jet in spacetime. -/
theorem station_seed_positive_killing_germ (D : Diamond e b z) (hχ : Completion χ)
    (hz : Seed c χ θ z) (hs : Strict D C true) (ha : 0 < a) (ha' : a < b)
    {X : Four → Four} (hx : ContDiffOn ℝ ∞ X (Prod.fst ⁻¹' D.slab))
    (hdecay : Tendsto (fun y => X (0,y)) (cobounded Space3) (𝓝 0))
    (hLie : ∀ y, a < ‖y‖ → lie D.g X =ᶠ[𝓝 (0,y)] 0)
    (hφ : ∀ y, a < ‖y‖ → fderiv ℝ D.field (0,y) (X (0,y)) = 0)
    {y : Space3} (hy : ‖y‖ = b) : X =ᶠ[𝓝 (0,y)] 0 := by
  have ht : (0 : ℝ) ∈ D.slab := D.regular.2.1 ⟨D.regular.2.2.1.le,D.regular.2.2.2.1.le⟩
  have ho : IsOpen (Prod.fst ⁻¹' D.slab : Set Four) := D.regular.1.preimage continuous_fst
  have hy' := ha'.trans_eq hy.symm
  have hspace := seedDiamond_spatialKilling_zero D hχ hz ha hx (continuous_snd.continuousAt.tendsto.comp hdecay)
    (fun w hw => (hLie w hw).eq_of_nhds)
  let U := _root_.interior {p | lie D.g X p = 0} ∩ (Prod.fst ⁻¹' D.slab)
  have hU : IsOpen U := isOpen_interior.inter ho
  have hmem : (0,y) ∈ U := ⟨mem_interior_iff_mem_nhds.mpr (hLie y hy'),ht⟩
  refine station_killing_germ hU (fun i j => (wardBackground_smooth D i j).mono inter_subset_right)
    (fun p hp => original_symm (D := D) p hp.2) (fun p hp => station_metric_det D p hp.2)
    (hx.mono inter_subset_right) (fun q h => show q ∈ {p | lie D.g X p = 0} from interior_subset h.1) hmem ?_
  have hcont : ContinuousAt (fun w : Space3 => fderiv ℝ D.field (0,w) (1,0)) y :=
    ((((station_scalar_smooth D).contDiffAt (ho.mem_nhds (show ((0,y) : Four) ∈
      Prod.fst ⁻¹' D.slab from ht))).fderiv_right (m := 0) (by simp)).clm_apply
        contDiffAt_const).continuousAt.comp (ContinuousLinearMap.inr ℝ ℝ Space3).continuous.continuousAt
  have hn := hcont.eventually_ne (seedKilling_time_ne D hz hs hy)
  filter_upwards [hn,continuous_norm.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hy')] with w hw hwa
  have he : X (0,w) = (X (0,w)).1 • ((1,0) : Four) :=
    Prod.ext (by simp) (by simp [hspace w hwa])
  have h := hφ w hwa
  rw [he,map_smul,smul_eq_mul] at h
  exact Prod.ext ((mul_eq_zero.mp h).resolve_right hw) (hspace w hwa)
end QG.Scalar.Measurements.Stations
