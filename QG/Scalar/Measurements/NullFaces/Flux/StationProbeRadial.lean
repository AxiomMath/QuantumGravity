import QG.Scalar.Measurements.NullFaces.Flux.StationProbeCurrent
import QG.Scalar.Measurements.NullFaces.Flux.SeedTraceRadial
import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarSum

/-! Radial integration of the scalar moment in the mixed Komar probe. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (completeIn φr)
open QG.Scalar.Barriers (modes)
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private flatRicci_cutDerivative_hasDerivAt
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciCutSetup
open private flatRicci_cutDerivative_angularProduct
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRowNormalization
open private seedFluxKomar_scalar_hasSum from QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarSum

set_option autoImplicit false
set_option maxHeartbeats 3600000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- Scalar Parseval for the radially integrated signed scalar field,
with the first displacement held fixed on the rim. -/
theorem SeedDiamondRawInputs.stationProbeRadial
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {Ju Ru Au Jv Rv Av : Source}, completeIn D Ju →
      Green c D.g D.field D.slab Ju Ru true → Green c D.g D.field D.slab Ju Au false →
      Green c D.g D.field D.slab Jv Rv true → Green c D.g D.field D.slab Jv Av false →
      ∀ (U : SeedMasterMove P hχ hz (Au-Ru)) (V : SeedMasterMove P hχ hz (Av-Rv)),
        let R := D.rim
        let X := P.polarLieCoordinate U.ξ
        let Y := seedTraceRawEven P V.K V.E modes
        ContinuousOn (stationProbeMoment D V.E X) (Icc 0 R) ∧
        HasSum (fun j : ModeIndex => if j.type = .scalar then
          seedPolarLieBeta modes j X (0,R) * (∫ r in Ioc 0 R, r^2 * φr D r * deriv (Y j) r 1)
          else 0)
          (∫ r in Ioc 0 R, stationProbeMoment D V.E X r) := by
  intro D Ju Ru Au Jv Rv Av _hJu _hRu _hAu _hRv _hAv U V R X Y
  let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  let a : QuotientPoint := (0,R)
  let β (n : Space3) := (X (a,n)).1.2
  let E₁ (p : FlatFaceRayPoint) := p.1.2 * V.E p
  let J := flatRicciCutDerivative E₁
  have hR : 0 < R := P.rim_pos
  have ha : a ∈ D.patch := D.chart.2.1 ⟨hR,le_rfl⟩
  have hβ (n : Angle) : ContinuousAt β n.val := by
    have hX := P.polarLieCoordinate_smooth_cut hχ hz ha 1
      (fun n => U.gauge.1 a ha n.val (mem_sphere_zero_iff_norm.mp n.property) 1) n
    exact hX.fst.snd.continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt
  have hRaw (r : ℝ) (hr : r ∈ Icc 0 R) : ((0,r) : QuotientPoint) ∈ P.U ×ˢ P.S :=
    ⟨P.zero_u,P.arc hr⟩
  have hE₁ (r : ℝ) (hr : r ∈ Icc 0 R) (n : Space3) :
      ContDiffAt ℝ 2 E₁ ((0,r),n) :=
    contDiffAt_fst.snd.mul (V.scalarSmooth (0,r) (hRaw r hr) n 2)
  have hJet (r : ℝ) (hr : r ∈ Icc 0 R) (n : Space3) :
      deriv (fun s => s * V.E ((0,s),n)) r = J ((0,r),n) :=
    (flatRicci_cutDerivative_hasDerivAt ((hE₁ r hr n).differentiableAt two_ne_zero)).deriv
  have hΦ (r : ℝ) (hr : r ∈ Icc 0 R) : ContinuousAt (φr D) r := by
    have hF := (seedUpper_sliceSmooth (P.open_u.prod P.open_s) P.fields.smooth.2.2).2
    exact ((hF.contDiffAt ((P.open_u.prod P.open_s).mem_nhds (hRaw r hr))).continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt)
  -- Extend the continuous integrand outside the compact radial interval
  -- by holding its endpoint values fixed.
  let clip (r : ℝ) := max 0 (min R r)
  let H (p : ℝ × Space3) := p.1^2 * φr D p.1 * J ((0,p.1),p.2)
  let S (r : ℝ) (n : Space3) := H (clip r,n)
  have hClip (r : ℝ) : clip r ∈ Icc 0 R :=
    ⟨le_max_left _ _, max_le hR.le (min_le_left _ _)⟩
  have hS : Continuous (fun p : ℝ × Space3 => S p.1 p.2) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hJ : ContDiffAt ℝ 1 J ((0,clip p.1),p.2) :=
      (((hE₁ (clip p.1) (hClip p.1) p.2).fderiv_right (m := 1) (by decide)).clm_apply
        contDiffAt_const)
    have hClipC : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
    have hRadius : ContinuousAt (fun q : ℝ × Space3 => clip q.1) p :=
      (hClipC.comp continuous_fst).continuousAt
    have hEmbed : ContinuousAt (fun q : ℝ × Space3 => (((0 : ℝ),clip q.1),q.2)) p :=
      ((continuous_const.prodMk (hClipC.comp continuous_fst)).prodMk continuous_snd).continuousAt
    exact (((hRadius.pow 2).mul ((hΦ (clip p.1) (hClip p.1)).comp_of_eq hRadius rfl)).mul
      (hJ.continuousAt.comp_of_eq hEmbed rfl))
  have hSEq (r : ℝ) (hr : r ∈ Icc 0 R) (n : Space3) : S r n = stationProbeScalar D V.E r n := by
    have hc : clip r = r := by simp only [clip,min_eq_right hr.2,max_eq_right hr.1]
    simp only [S,H,hc,stationProbeScalar,hJet r hr n]
  let B (n : Space3) := ∫ r in Ioc 0 R, S r n
  have hB : Continuous B := by
    have h := continuous_parametric_integral_of_continuous (μ := volume)
      (f := fun (n : Space3) (r : ℝ) => S r n) (s := Icc 0 R) (hS.comp continuous_swap) isCompact_Icc
    simpa only [B,integral_Icc_eq_integral_Ioc] using h
  have hSwap (g : Space3 → ℝ) (hg : Continuous (fun n : Angle => g n.val)) :
      (∫ n : Angle, g n.val * B n.val ∂solid) =
        ∫ r in Ioc 0 R, ∫ n : Angle, g n.val * stationProbeScalar D V.E r n.val ∂solid := by
    let F (n : Angle) (r : ℝ) := g n.val * S r n.val
    have hF : Continuous (Function.uncurry F) :=
      (hg.comp continuous_fst).mul (hS.comp
        (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)))
    have hInt : Integrable (Function.uncurry F) (solid.prod (volume.restrict (Ioc 0 R))) := by
      have hi := hF.continuousOn.integrableOn_compact (μ := solid.prod volume)
        (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := R)))
      simpa only [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] using
        hi.mono_set (prod_mono_right Ioc_subset_Icc_self)
    calc
      _ = ∫ n : Angle, (∫ r in Ioc 0 R, F n r) ∂solid := by simp only [B,F,integral_const_mul]
      _ = ∫ r in Ioc 0 R, ∫ n : Angle, F n r ∂solid := integral_integral_swap hInt
      _ = _ := setIntegral_congr_fun measurableSet_Ioc fun r hr =>
        integral_congr_ae (.of_forall fun n => by
          simp only [F,hSEq r (Ioc_subset_Icc_self hr) n.val])
  have hβ' : Continuous (fun n : Angle => β n.val) :=
    continuous_iff_continuousAt.mpr fun n => (hβ n).comp continuous_subtype_val.continuousAt
  have hMoment : Continuous (fun r => ∫ n : Angle, β n.val * S r n.val ∂solid) := by
    have h := continuous_parametric_integral_of_continuous (μ := solid)
      (f := fun (r : ℝ) (n : Angle) => β n.val * S r n.val)
      ((hβ'.comp continuous_snd).mul (hS.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))) isCompact_univ
    simpa only [setIntegral_univ] using h
  have hReadJet (j : ModeIndex) (r : ℝ) (hr : r ∈ Icc 0 R) :
      readScalar modes j (stationProbeScalar D V.E r) = r^2 * φr D r * deriv (Y j) r 1 := by
    let G (p : FlatFaceRayPoint) := E₁ p * modes.atMode j p.2
    have hMode (n : Space3) : ContDiffAt ℝ 1 (modes.atMode j) n :=
      (modes.smooth j.degree j.component 1).contDiffAt
    have hG (n : Angle) : ContDiffAt ℝ 1 G ((0,r),n.val) :=
      ((hE₁ r hr n.val).of_le (by decide)).mul
        ((hMode n.val).comp ((0,r),n.val) contDiffAt_snd)
    have hY := P.traceRawEven_smoothAt (K := V.K) (E := V.E) V.metricSmooth V.onCut modes j hr 1
    have hD := (hasDerivAt_pi.mp hY.differentiableAt_one.hasDerivAt) 1
    change HasDerivAt (fun t => Y j t 1) (deriv (Y j) r 1) r at hD
    have hFun : (fun t => Y j t 1) = fun t => ∫ n : Angle, G ((0,t),n.val) ∂solid := by
      funext t
      change t * readScalar modes j (fun n => V.E ((0,t),n)) = _
      rw [readScalar, ← integral_const_mul]
      simp only [G,E₁,mul_assoc]
    rw [hFun] at hD
    rw [hD.unique (flatRicciCut_integral_hasDerivAt hG), readScalar, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun n => ?_)
    have hGJet : flatRicciCutDerivative G ((0,r),n.val) = J ((0,r),n.val) * modes.atMode j n.val :=
      flatRicci_cutDerivative_angularProduct ((hE₁ r hr n.val).differentiableAt two_ne_zero)
        (hMode n.val).differentiableAt_one
    simp only [stationProbeScalar,hGJet,hJet r hr n.val,mul_assoc]
  have hRead (j : ModeIndex) :
      readScalar modes j B = ∫ r in Ioc 0 R, r^2 * φr D r * deriv (Y j) r 1 := by
    have hM : Continuous (fun n : Angle => modes.atMode j n.val) :=
      (modes.smooth j.degree j.component 1).continuous.comp continuous_subtype_val
    calc
      _ = ∫ n : Angle, modes.atMode j n.val * B n.val ∂solid := by simp only [readScalar,mul_comm]
      _ = ∫ r in Ioc 0 R, readScalar modes j (stationProbeScalar D V.E r) := by
        simpa only [readScalar,mul_comm] using hSwap (modes.atMode j) hM
      _ = _ := setIntegral_congr_fun measurableSet_Ioc fun r hr => hReadJet j r (Ioc_subset_Icc_self hr)
  refine ⟨hMoment.continuousOn.congr (fun r hr => ?_), ?_⟩
  · exact integral_congr_ae (.of_forall fun n => by
      change β n.val * stationProbeScalar D V.E r n.val = β n.val * S r n.val
      rw [hSEq r hr])
  · have hSum := seedFluxKomar_scalar_hasSum β B hβ (fun n => hB.continuousAt)
    have hSwapβ := hSwap β hβ'
    change (∫ n : Angle, β n.val * B n.val ∂solid) =
      ∫ r in Ioc 0 R, stationProbeMoment D V.E X r at hSwapβ
    rw [hSwapβ] at hSum
    refine hSum.congr_fun fun j => ?_
    by_cases hj : j.type = .scalar
    · simp only [hj,ite_true, hRead j]
      rfl
    · simp only [hj,ite_false]

end QG.Scalar.Laboratory
