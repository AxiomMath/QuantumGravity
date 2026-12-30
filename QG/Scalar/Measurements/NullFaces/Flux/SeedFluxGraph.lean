import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxRadius
import QG.Scalar.Measurements.NullFaces.Curvature.SeedKomarMoveSeed
import QG.Scalar.Measurements.NullFaces.Curvature.SeedStokesGraph

/-! The punctured Cartesian graph flux in the registered incoming ray parameter. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields
open QG.Canonical.Null (polarGauge)
open scoped ContDiff Interval Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedKomar_norm_on_sphere seedKomar_radial_partial
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedKomarGraphCuts
open private SeedDiamondRawInputs.seedRicciPhysicalPatch_open
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciGreen

set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The graph date from the Cartesian description agrees with the seed chart.
The increasing coordinate radius gives the stated Jacobian and the two terms
of the conormal are evaluated on the same physical ray point. -/
theorem SeedDiamondRawInputs.graphFlux_reparametrize
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    let ρ (r : ℝ) := (D.q (0,r)).2
    let t (r : ℝ) := (D.q (0,r)).1
    ∀ {V : Set ℝ} {T : ℝ → ℝ}, IsOpen V → Icc 0 b ⊆ V → ContDiffOn ℝ 2 T V →
      (∀ r ∈ Icc 0 D.rim, ρ r ∈ Icc 0 b ∧ T (ρ r) = t r) →
      ∀ {j : Index → Function4}, (∀ i, ContinuousOn (j i) (seedRicciPhysicalPatch D)) →
      ∀ {s : ℝ}, 0 < s → s < D.rim →
      (∫ y in ball (0 : Space3) b \ ball 0 (ρ s), seedKomarGraphDensity (fun y => T ‖y‖) j y) =
        ∫ r in s..D.rim, ∫ n : Angle, ρ r ^ 2 *
          (deriv ρ r * j 0 (radialMap D.q (0,r) n.val) -
            deriv t r * ∑ i : Axis, n.val i * j i.succ (radialMap D.q (0,r) n.val)) ∂solid := by
  intro D ρ t V T hV hI hT hGraph j hj s hs hsr
  have hQ : ContDiffOn ℝ ∞ (fun r : ℝ => P.q (0,r)) P.S :=
    P.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hr => ⟨P.zero_u,hr⟩)
  have hρ : ContDiffOn ℝ ∞ ρ P.S := hQ.snd
  have ht : ContDiffOn ℝ ∞ t P.S := hQ.fst
  have hρAt (r : ℝ) (hr : r ∈ P.S) : HasDerivAt ρ (deriv ρ r) r :=
    ((hρ.contDiffAt (P.open_s.mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
  have hρPos (r : ℝ) (hr : r ∈ P.S) : 0 < deriv ρ r := by
    obtain ⟨hV₀,d,hd,hRay⟩ := P.ray (0,r) ⟨P.zero_u,hr⟩
    change 0 < deriv (fun a : ℝ => (P.q (0,a)).2) r
    rw [hRay.hasFDerivAt.snd.hasDerivAt.deriv]
    simpa using mul_pos hV₀ hd
  have hMono : StrictMonoOn ρ P.S :=
    strictMonoOn_of_deriv_pos P.convex_s hρ.continuousOn fun r hr => hρPos r (interior_subset hr)
  have hZero : ρ 0 = 0 := congrArg Prod.snd P.tip
  have hRim : ρ D.rim = b := congrArg Prod.snd P.equator
  have hPosRim : 0 < D.rim := hs.trans hsr
  have hδ : 0 < ρ s :=
    hZero ▸ hMono (P.arc ⟨le_rfl,hPosRim.le⟩) (P.arc ⟨hs.le,hsr.le⟩) hs
  have hδb : ρ s ≤ b := (hGraph s ⟨hs.le,hsr.le⟩).1.2
  have hArc : Icc s D.rim ⊆ P.S := fun _ hr => P.arc ⟨hs.le.trans hr.1,hr.2⟩
  have hImage : ρ '' Icc s D.rim = Icc (ρ s) b := by
    rw [(hρ.continuousOn.mono hArc).image_Icc_of_monotoneOn hsr.le
      (hMono.monotoneOn.mono hArc), hRim]
  have hBand (y : Space3) (hy : y ∈ closedBall (0 : Space3) b \ ball 0 (ρ s)) :
      (T ‖y‖,y) ∈ seedRicciPhysicalPatch D := by
    have hyLow : ρ s ≤ ‖y‖ := le_of_not_gt fun h =>
      hy.2 (by simpa only [mem_ball, dist_zero_right] using h)
    obtain ⟨r,hr,hrEq⟩ := hImage.symm ▸
      (show ‖y‖ ∈ Icc (ρ s) b from ⟨hyLow,mem_closedBall_zero_iff.mp hy.1⟩)
    change (T ‖y‖,‖y‖) ∈ D.q '' D.patch
    have hrPatch : (0,r) ∈ D.patch :=
      show (0,r) ∈ P.U ×ˢ (P.S ∩ Ioi 0) from ⟨P.zero_u,hArc hr,hs.trans_le hr.1⟩
    exact ⟨(0,r),hrPatch,Prod.ext
      ((hGraph r ⟨hs.le.trans hr.1,hr.2⟩).2.symm.trans (congrArg T hrEq)) hrEq⟩
  let F (u : ℝ) := u ^ 2 * ∫ n : Angle, seedKomarGraphDensity (fun y => T ‖y‖) j (u • n.val) ∂solid
  have hF := seedFluxRadius_graph hV hT hδ hδb
    (fun _ hu => hI ⟨hδ.le.trans hu.1,hu.2⟩) hj hBand
  have hChange := intervalIntegral.integral_comp_mul_deriv' (f := ρ) (f' := deriv ρ) (g := F)
    (a := s) (b := D.rim)
    (fun r hr => hρAt r (hArc (by rwa [uIcc_of_le hsr.le] at hr)))
    (by rw [uIcc_of_le hsr.le]; exact (hρ.continuousOn_deriv_of_isOpen P.open_s (by simp)).mono hArc)
    (by rw [uIcc_of_le hsr.le, hImage]; exact hF.1)
  rw [hRim] at hChange
  rw [hF.2, ← hChange]
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le hsr.le] at hr
  have hrFull : r ∈ Icc 0 D.rim := ⟨hs.le.trans hr.1,hr.2⟩
  have hDate := (hGraph r hrFull).2
  have hρr : 0 < ρ r := hδ.trans_le (hMono.monotoneOn (hArc ⟨le_rfl,hsr.le⟩) (hArc hr) hr.1)
  have hTAt : DifferentiableAt ℝ T (ρ r) :=
    (hT.contDiffAt (hV.mem_nhds (hI (hGraph r hrFull).1))).differentiableAt (by norm_num)
  have hChain : deriv T (ρ r) * deriv ρ r = deriv t r := by
    have hComp : HasDerivWithinAt t (deriv T (ρ r) * deriv ρ r) (Icc 0 D.rim) r :=
      ((hTAt.hasDerivAt.comp r (hρAt r (hArc hr))).hasDerivWithinAt).congr
        (fun q hq => (hGraph q hq).2.symm) hDate.symm
    have htAt : HasDerivAt t (deriv t r) r :=
      ((ht.contDiffAt (P.open_s.mem_nhds (hArc hr))).differentiableAt (by simp)).hasDerivAt
    have hUnique := uniqueDiffOn_Icc hPosRim r hrFull
    exact (hComp.derivWithin hUnique).symm.trans (htAt.hasDerivWithinAt.derivWithin hUnique)
  change (ρ r ^ 2 * (∫ n : Angle, seedKomarGraphDensity (fun y => T ‖y‖) j (ρ r • n.val) ∂solid)) *
    deriv ρ r = _
  rw [mul_assoc, ← integral_mul_const, integral_const_mul]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun n => ?_
  have hPoint : (t r,ρ r • n.val) = radialMap D.q (0,r) n.val := rfl
  simp only [seedKomarGraphDensity, seedKomar_norm_on_sphere _ hρr n,
    seedKomar_radial_partial hρr hTAt n, hDate, hPoint]
  have hSum : (∑ i : Axis, (deriv T (ρ r) * n.val i) * j i.succ (radialMap D.q (0,r) n.val)) =
      deriv T (ρ r) * ∑ i : Axis, n.val i * j i.succ (radialMap D.q (0,r) n.val) := by
    simp only [Finset.mul_sum, mul_assoc]
  rw [hSum, ← hChain]
  ring

/-- Both moved signed Green fields give a continuous current on the punctured
physical graph. The exact graph flux therefore admits the ray readout. -/
theorem SeedDiamondRawInputs.signedGreen_twoGauges_graph_reparametrize
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    let ρ (r : ℝ) := (D.q (0,r)).2
    let t (r : ℝ) := (D.q (0,r)).1
    ∀ {J₁ J₂ R₁ R₂ A₁ A₂ : Source},
      Green c D.g D.field D.slab J₁ R₁ true → Green c D.g D.field D.slab J₁ A₁ false →
      Green c D.g D.field D.slab J₂ R₂ true → Green c D.g D.field D.slab J₂ A₂ false →
      ∀ {Xs Xc : Four → Four},
      let u' := movePoints D.g D.field (A₁ - R₁) Xs
      let v' := movePoints D.g D.field (A₂ - R₂) Xc
      let j := einsteinScalarLagrangeCurrent c D.g D.field u' v'
      polarGauge D.q D.patch Xs u' → polarGauge D.q D.patch Xc v' →
      ∀ {V : Set ℝ} {T : ℝ → ℝ}, IsOpen V → Icc 0 b ⊆ V → ContDiffOn ℝ 2 T V →
      (∀ r ∈ Icc 0 D.rim, ρ r ∈ Icc 0 b ∧ T (ρ r) = t r) →
      ∀ {s : ℝ}, 0 < s → s < D.rim →
      (∫ y in ball (0 : Space3) b \ ball 0 (ρ s), seedKomarGraphDensity (fun y => T ‖y‖) j y) =
        ∫ r in s..D.rim, ∫ n : Angle, ρ r ^ 2 *
          (deriv ρ r * j 0 (radialMap D.q (0,r) n.val) -
            deriv t r * ∑ i : Axis, n.val i * j i.succ (radialMap D.q (0,r) n.val)) ∂solid := by
  intro D ρ t J₁ J₂ R₁ R₂ A₁ A₂ hR₁ hA₁ hR₂ hA₂ Xs Xc u' v' j hs hc V T hV hI hT hGraph s hs₀ hsR
  let S := seedRicciPhysicalPatch D
  have hS : IsOpen S := SeedDiamondRawInputs.seedRicciPhysicalPatch_open P hχ hz
  have hDet (p : Four) (hp : p ∈ S) : (D.g p).det < 0 := by
    obtain ⟨a,ha,n,_,rfl⟩ := (P.seedRicciPhysicalPatch_geometry hχ hz p).mp hp
    have h := (show a ∈ P.U ×ˢ (P.S ∩ Ioi 0) from ha)
    exact QG.Scalar.Measurements.Stations.station_metric_det D _ (P.date a ⟨h.1,h.2.1⟩)
  obtain ⟨hG,hφ,_,hUM,hUφ,_,_⟩ := P.signedGreen_bondiEuler hχ hz hR₁ hA₁ hs
  obtain ⟨_,_,_,hVM,hVφ,_,_⟩ := P.signedGreen_bondiEuler hχ hz hR₂ hA₂ hc
  have hj (i : Index) : ContinuousOn (j i) S :=
    (einsteinScalarLagrangeCurrent_smooth hS hG hDet hφ hUM hUφ hVM hVφ i).continuousOn
  exact P.graphFlux_reparametrize hχ hz hV hI hT hGraph hj hs₀ hsR

end QG.Scalar.Laboratory
