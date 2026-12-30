import QG.Scalar.Measurements.NullFaces.Charts.SeedDiamondAssembly
import QG.Scalar.Measurements.NullFaces.Charts.FacePastRawSpherical
import QG.Scalar.Fields.Slices.ADMEllipsoidControls
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The equatorial frontier of the two-tip causal interior. -/

noncomputable section
open Filter Set QG.ScalarModel QG.Scalar.Fields
open scoped Topology

namespace QG.Scalar.Laboratory

open NativePilotAdmission
open private radialADM_pair norm_radial from QG.Scalar.Measurements.Survey.Apparatus.PilotBondiFace
open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Reflected radial reachability and vertical causal segments fill open
sets approaching the marked equatorial sphere from inside. Strict
future-tip exclusion gives the complementary closure. -/
theorem twoTip_equator_mem_frontier {g : Metric4} {I : Set ℝ}
    {past future a b δ d : ℝ} {R : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hδ : 0 < δ) (hSlab : Icc (-δ) δ ⊆ I)
    (hR : ContinuousOn R (Icc 0 δ)) (hR₀ : R 0 = b)
    (hDeriv : HasDerivAt R d 0) (hd : d < 0)
    (hVertical : ∀ t ∈ Icc (-δ) δ, ∀ y : Space3, ‖y‖ ∈ Ioo a b →
      metricPair (g (t,y)) (1,0) (1,0) ≤ 0)
    (hPast : ∀ s ∈ Ioc 0 δ, ∀ n : Space3, ‖n‖ = 1 →
      Reaches g I (past,0) (-s,R s • n))
    (hFuture : ∀ s ∈ Ioc 0 δ, ∀ n : Space3, ‖n‖ = 1 →
      Reaches g I (s,R s • n) (future,0))
    (hExterior : ∀ r > b, ∀ n : Space3, ‖n‖ = 1 →
      ¬ Reaches g I (0,r • n) (future,0)) :
    ∀ n : Space3, ‖n‖ = 1 →
      (0,b • n) ∈ frontier (interior {p | Reaches g I (past,0) p ∧ Reaches g I p (future,0)}) := by
  let C : Set Four := {p | Reaches g I (past,0) p ∧ Reaches g I p (future,0)}
  have hNear : Tendsto R (𝓝[>] (0 : ℝ)) (𝓝 b) :=
    hR₀ ▸ hDeriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hSlope : Tendsto (fun s : ℝ => s⁻¹ * (R s - b)) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
    simpa only [zero_add,smul_eq_mul,hR₀] using hDeriv.tendsto_slope_zero_right
  have hChoose : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 δ ∧ a < R s ∧ R s < b := by
    filter_upwards [Ioo_mem_nhdsGT hδ,hNear.eventually_const_lt hab,
      hSlope.eventually_lt_const hd] with s hs haR hSlope'
    exact ⟨hs,haR,sub_neg.mp (neg_of_mul_neg_right hSlope' (inv_nonneg.mpr hs.1.le))⟩
  obtain ⟨σ,hσ,haσ,hσb⟩ := hChoose.exists
  have hInside (r : ℝ) (hr : r ∈ Ioo (R σ) b) (n : Space3) (hn : ‖n‖ = 1) :
      ((0,r • n) : Four) ∈ interior C := by
    have hη : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioo 0 σ ∧ r < R η := by
      filter_upwards [Ioo_mem_nhdsGT hσ.1,hNear.eventually_const_lt hr.2] with η hη hrη
      exact ⟨hη,hrη⟩
    obtain ⟨η,hη,hrη⟩ := hη.exists
    let B : Set Four := Ioo (-η) η ×ˢ ((fun y : Space3 => ‖y‖) ⁻¹' Ioo (R σ) (min (R η) b))
    have hB : IsOpen B := isOpen_Ioo.prod (isOpen_Ioo.preimage continuous_norm)
    have hrPos : 0 < r := ha.trans_lt (haσ.trans hr.1)
    have hpB : ((0,r • n) : Four) ∈ B := by
      refine ⟨⟨neg_lt_zero.mpr hη.1,hη.1⟩,?_⟩
      change ‖r • n‖ ∈ Ioo (R σ) (min (R η) b)
      rw [norm_radial hn hrPos]
      exact ⟨hr.1,lt_min hrη hr.2⟩
    apply (hB.subset_interior_iff.mpr ?_) hpB
    rintro ⟨t,y⟩ htB
    have ht : t ∈ Ioo (-η) η := htB.1
    have hy : ‖y‖ ∈ Ioo (R σ) (min (R η) b) := htB.2
    have hyCol : ‖y‖ ∈ Ioo a b := ⟨haσ.trans hy.1,hy.2.trans_le (min_le_right _ _)⟩
    have hy₀ : y ≠ 0 := norm_pos_iff.mp (ha.trans_lt hyCol.1)
    have hCont : ContinuousOn R (Icc η σ) :=
      hR.mono fun _ hu => ⟨hη.1.le.trans hu.1,hu.2.trans hσ.2.le⟩
    obtain ⟨s,hs,hRs⟩ := intermediate_value_Icc' hη.2.le hCont
      (show ‖y‖ ∈ Icc (R σ) (R η) from ⟨hy.1.le,hy.2.le.trans (min_le_left _ _)⟩)
    have hs' : s ∈ Ioc 0 δ := ⟨hη.1.trans_le hs.1,hs.2.trans hσ.2.le⟩
    have hScale : R s • grazingUnitRadius y = y := hRs.symm ▸ grazingUnitRadius_scale hy₀
    have hVerticalBetween (u v : ℝ) (hu : -δ ≤ u) (hv : v ≤ δ) (huv : u ≤ v) :
        Reaches g I (u,y) (v,y) :=
      reaches_vertical_of_nonpos huv
        (fun _ hw => hSlab ⟨hu.trans hw.1,hw.2.trans hv⟩)
        (fun w hw => hVertical w ⟨hu.trans hw.1,hw.2.trans hv⟩ y hyCol)
    have hLeft : -s ≤ t := (neg_le_neg hs.1).trans ht.1.le
    have hRight : t ≤ s := ht.2.le.trans hs.1
    have hIn := hPast s hs' _ (grazingUnitRadius_norm hy₀)
    have hOut := hFuture s hs' _ (grazingUnitRadius_norm hy₀)
    rw [hScale] at hIn hOut
    exact ⟨hIn.trans (hVerticalBetween (-s) t (neg_le_neg hs'.2) (hRight.trans hs'.2) hLeft),
      (hVerticalBetween t s ((neg_le_neg hs'.2).trans hLeft) hs'.2 hRight).trans hOut⟩
  intro n hn
  change (0,b • n) ∈ frontier (interior C)
  rw [frontier_eq_closure_inter_closure]
  let f (r : ℝ) : Four := (0,r • n)
  have hf : Continuous f := continuous_const.prodMk (continuous_id.smul continuous_const)
  refine ⟨?_,?_⟩
  · let _ : NeBot (𝓝[Ioo (R σ) b] b) := right_nhdsWithin_Ioo_neBot hσb
    refine mem_closure_of_tendsto (b := 𝓝[Ioo (R σ) b] b)
      (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hInside r hr n hn
  · refine mem_closure_of_tendsto (b := 𝓝[>] b)
      (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact fun hp => hExterior r hr n hn (interior_subset (s := C) hp).2

/-- The outward field of `SeedDiamondCausalTests` for the literal singleton.
The lapse and shift bound is only required on the collar traversed by the
vertical segments. The signed derivative is that of the incoming ADM ray. -/
theorem seedDiamond_equator_outward {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
    {z : Label} {χ : Test} {p : Null.Param} (hχ : Null.Completion χ) (hz : Null.Seed c χ p z)
    {I : Set ℝ} {past future a b δ : ℝ} {R : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hδ : 0 < δ) (hSlab : Icc (-δ) δ ⊆ I)
    (hRegular : ∀ t ∈ Icc (-δ) δ, QG.Canonical.Regular e [(z,t)])
    (hR : ContinuousOn R (Icc 0 δ)) (hR₀ : R 0 = b)
    (hDeriv : HasDerivAt R (-(singletonLapse e z (0,b) / singletonPsi e z (0,b)^2 +
      singletonShift e z (0,b))) 0)
    (hSpeed : 0 < singletonLapse e z (0,b) / singletonPsi e z (0,b)^2 + singletonShift e z (0,b))
    (hCollar : ∀ t ∈ Icc (-δ) δ, ∀ r ∈ Ioo a b,
      0 < singletonPsi e z (t,r) ∧
        |singletonShift e z (t,r)| ≤ singletonLapse e z (t,r) / singletonPsi e z (t,r)^2)
    (hPast : ∀ s ∈ Ioc 0 δ, ∀ n : Space3, ‖n‖ = 1 →
      Reaches (QG.Canonical.waitMetric e [(z,0)] 0) I (past,0) (-s,R s • n))
    (hFuture : ∀ s ∈ Ioc 0 δ, ∀ n : Space3, ‖n‖ = 1 →
      Reaches (QG.Canonical.waitMetric e [(z,0)] 0) I (s,R s • n) (future,0))
    (hExterior : ∀ r > b, ∀ n : Space3, ‖n‖ = 1 →
      ¬ Reaches (QG.Canonical.waitMetric e [(z,0)] 0) I (0,r • n) (future,0)) :
    ∀ n : Space3, ‖n‖ = 1 → (0,b • n) ∈ frontier (seedDiamond_domain e z I past future) := by
  refine twoTip_equator_mem_frontier (g := QG.Canonical.waitMetric e [(z,0)] 0)
    ha hab hδ hSlab hR hR₀ hDeriv (neg_lt_zero.mpr hSpeed) ?_ hPast hFuture hExterior
  intro t ht y hy
  have hyPos : 0 < ‖y‖ := ha.trans_lt hy.1
  have hMetric := facePast_radialMetric_of_regular hχ hz (hRegular t ht) hyPos
  obtain ⟨hψ,hShift⟩ := hCollar t ht ‖y‖ hy
  have hn := grazingUnitRadius_norm (norm_pos_iff.mp hyPos)
  rw [hMetric,show ((1,0) : Four) = (1,(0 : ℝ) • grazingUnitRadius y) by simp,
    radialADM_pair _ _ _ hn]
  simp only [one_pow,mul_one,zero_add]
  have hBound := (le_div_iff₀ (sq_pos_of_pos hψ)).mp hShift
  have hSquare := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (sq_nonneg _)) hBound 2
  rw [mul_pow,sq_abs,← pow_mul,show (2 : ℕ) * 2 = 4 by decide,mul_comm] at hSquare
  exact (add_le_add (le_refl _) hSquare).trans_eq (neg_add_cancel _)

end QG.Scalar.Laboratory
