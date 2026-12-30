import QG.Scalar.Measurements.Stations.Readout.StationSeedDates
import QG.Scalar.Measurements.Stations.Readout.StationReserved

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Stations QG.Canonical.StationPlacement Set Metric
open QG.Scalar.Geometry.Dirichlet (StationaryEnergy)
open scoped ContDiff Topology

set_option autoImplicit false

open private prior_positive_strength from QG.Scalar.Measurements.Stations.SeedInteriorFits

/-- Transfer an actual affine hit to another member of the prior at the
same affine mark, with uniform bounds for the date and every unit direction. -/
theorem SeedBox.station_hitChange {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ C : ℝ} {p : Param} {H : Harmonics}
    (B : SeedBox e hχ b τ p) (E : StationaryEnergy c)
    (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius) (hτ : 0 < τ)
    (V : ∀ θ ∈ closedBall p B.r, Canonical.Null.Inverse H (B.D θ) true C)
    (I : Band) (hI : I.B ≤ 7*b/8) :
    let P := B.prior hτ V I hI
    ∃ K ≥ (1:ℝ), ∀ θ β : P.box, ∀ J : Cell, J.range ⊆ P.layer.range →
    ∀ r ∈ hits (P.D θ.val) J, ∃ s ∈ hits (P.D β.val) J,
      (P.D β.val).affine s = (P.D θ.val).affine r ∧
      |date (P.D θ.val) r - date (P.D β.val) s| ≤ K * ‖θ.val-β.val‖ ∧
      ∀ n : Space3, ‖n‖ = 1 →
        dist (radialMap (P.D θ.val).q (0,r) n) (radialMap (P.D β.val).q (0,s) n) ≤ K * ‖θ.val-β.val‖ := by
  intro P
  let W := B.V ∩ {θ : Param | 0 < θ.1}
  have hW : IsOpen W := B.opened.inter (isOpen_lt continuous_const continuous_fst)
  have hBW : P.box ⊆ W := fun θ hθ => ⟨B.covers hθ, prior_positive_strength hθ⟩
  obtain ⟨hRim, d, hd, hArc, hQ, hDates⟩ := IncomingTube.smooth_arc B.opened B.spans B.tracks
  let U := Ioo (-d) (3*b/2)
  have hZero : (0:ℝ) ∈ U :=
    ⟨neg_lt_zero.mpr hd, div_pos (mul_pos (by norm_num) B.spans.1) (by norm_num)⟩
  obtain ⟨k, hk, hkEq⟩ := seed_density_smooth_extension (P := P) E hLift hRadius hW isOpen_Ioo
    (convex_Ioo _ _) hZero (fun _ hθ => hθ.2) (fun θ hθ => B.label θ hθ.1)
    (fun θ hθ => B.tracks θ hθ.1) hArc hQ hDates
  have hMem (a : Param × ℝ) (ha : a ∈ priorRadiusPairs P) : W ×ˢ U ∈ 𝓝 a :=
    (hW.prod isOpen_Ioo).mem_nhds ⟨hBW ha.1, hArc _ (hBW ha.1) ha.2⟩
  obtain ⟨_, _, Lₐ, Lq, _, _, hAffine, hChart⟩ := smooth_mark_bounds (P := P)
    (fun θ hθ => hRim.contDiffAt (hW.mem_nhds (hBW hθ)))
    (fun a ha => hk.contDiffAt (hMem a ha)) (fun a ha => hQ.contDiffAt (hMem a ha))
    (fun _ _ => rfl) (fun a ha => hkEq _ (hBW ha.1) _ ha.2) (fun _ _ => rfl)
  obtain ⟨_, _, _, _, _, _, hSec⟩ := B.station_secants E hLift hRadius hτ V I hI
  have hOrdered (θ β : P.box) {r s : ℝ}
      (hr : r ∈ Icc 0 (P.D θ.val).rim) (hs : s ∈ Icc 0 (P.D β.val).rim)
      (hrs : r ≤ s) (hEqual : (P.D β.val).affine s = (P.D θ.val).affine r) :
      s-r ≤ (Lₐ:ℝ)*‖θ.val-β.val‖ := by
    have hCommon : r ∈ Icc 0 (P.D β.val).rim := ⟨hr.1, hrs.trans hs.2⟩
    have hNear := hAffine.dist_le_mul (θ.val,r) ⟨θ.property, hr⟩ (β.val,r) ⟨β.property, hCommon⟩
    change dist ((P.D θ.val).affine r) ((P.D β.val).affine r) ≤
      (Lₐ:ℝ)*dist (θ.val,r) (β.val,r) at hNear
    rw [dist_prod_same_right, dist_eq_norm θ.val β.val, Real.dist_eq] at hNear
    calc
      s-r ≤ (P.D β.val).affine s - (P.D β.val).affine r := (hSec β hCommon hs hrs).2.2.1
      _ = (P.D θ.val).affine r - (P.D β.val).affine r := by rw [hEqual]
      _ ≤ _ := (le_abs_self _).trans hNear
  let K := max 1 ((Lq:ℝ)*(1+(Lₐ:ℝ)))
  refine ⟨K, le_max_left _ _, ?_⟩
  intro θ β J hLayer r hr
  let t := (P.D θ.val).affine r
  have ht : t ∈ Ioo 0 (P.D β.val).B :=
    P.interior β.val β.property (subset_closure (hLayer hr.2))
  let C : Cell :=
    ⟨t/2, t, (t+(P.D β.val).B)/2, by constructor <;> linarith only [ht.1, ht.2]⟩
  have hC : C.range ⊆ Ioo 0 (P.D β.val).B := by
    intro a ha
    change t/2 ≤ a ∧ a ≤ (t+(P.D β.val).B)/2 at ha
    exact ⟨by linarith only [ha.1, ht.1], by linarith only [ha.2, ht.2]⟩
  obtain ⟨s, hs, hEqual⟩ := stationReserved_centre_exists (P.D β.val) C hC
  change (P.D β.val).affine s = (P.D θ.val).affine r at hEqual
  have hsJ : s ∈ hits (P.D β.val) J :=
    ⟨hs.1, by rw [hEqual]; exact hr.2⟩
  have hrClosed := Ioo_subset_Icc_self hr.1
  have hsClosed := Ioo_subset_Icc_self hs.1
  have hRadius : |r-s| ≤ (Lₐ:ℝ)*‖θ.val-β.val‖ := by
    rcases le_total r s with hrs | hsr
    · rw [abs_of_nonpos (sub_nonpos.mpr hrs), neg_sub]
      exact hOrdered θ β hrClosed hsClosed hrs hEqual
    · rw [abs_of_nonneg (sub_nonneg.mpr hsr)]
      simpa only [norm_sub_rev β.val θ.val] using hOrdered β θ hsClosed hrClosed hsr hEqual.symm
  have hPairs : dist (θ.val,r) (β.val,s) ≤ (1+(Lₐ:ℝ))*‖θ.val-β.val‖ := by
    rw [Prod.dist_eq, dist_eq_norm θ.val β.val, Real.dist_eq]
    have hOne : 1 ≤ 1+(Lₐ:ℝ) := le_add_of_nonneg_right Lₐ.coe_nonneg
    exact max_le (le_mul_of_one_le_left (norm_nonneg _) hOne)
      (hRadius.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)))
  have hCoord : dist ((P.D θ.val).q (0,r)) ((P.D β.val).q (0,s)) ≤ K*‖θ.val-β.val‖ := calc
    _ ≤ (Lq:ℝ)*dist (θ.val,r) (β.val,s) :=
      hChart.dist_le_mul (θ.val,r) ⟨θ.property, hrClosed⟩ (β.val,s) ⟨β.property, hsClosed⟩
    _ ≤ (Lq:ℝ)*((1+(Lₐ:ℝ))*‖θ.val-β.val‖) := mul_le_mul_of_nonneg_left hPairs Lq.coe_nonneg
    _ = ((Lq:ℝ)*(1+(Lₐ:ℝ)))*‖θ.val-β.val‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  refine ⟨s, hsJ, hEqual, ?_, ?_⟩
  · rw [← Real.dist_eq]
    exact (le_max_left _ _).trans (by simpa only [Prod.dist_eq, date] using hCoord)
  · intro n hn
    let q := (P.D θ.val).q (0,r)
    let q' := (P.D β.val).q (0,s)
    change dist (q.1,q.2 • n) (q'.1,q'.2 • n) ≤ _
    rw [Prod.dist_eq, dist_eq_norm (q.2 • n) (q'.2 • n), ← sub_smul, norm_smul, hn,
      mul_one, ← dist_eq_norm q.2 q'.2]
    simpa only [Prod.dist_eq, q, q'] using hCoord

end QG.Scalar.Measurements.Stations
