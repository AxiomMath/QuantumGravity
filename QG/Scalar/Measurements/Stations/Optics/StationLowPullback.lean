import QG.Scalar.Measurements.NullFaces.Charts.SeedDipoleJointReads
import QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi

/-! The signed metric and scalar reads pulled back to the proper clock chart. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open QG.Scalar.Geometry (EinsteinFlow)
open QG.Scalar.Laboratory.PilotGrazingNewtonMargin
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

def stationLowMetric (e : Canonical.Background x) (χ : Test)
    (J : Param × QuotientPoint → QuotientPoint) (a : (Param × ℝ) × ℝ) : ℝ :=
  let y := a.1.1
  seedUpper_k (fun p => seedIncoming_signedPsi e χ (y,p))
    (fun p => seedIncoming_signedLapse e χ (y,p))
    (fun p => seedIncoming_signedShift e χ (y,p))
    (fun p => J (y,p)) (a.1.2,a.2)

def stationLowScalar (e : Canonical.Background x) (χ : Test)
    (J : Param × QuotientPoint → QuotientPoint) (y : Param) (p : QuotientPoint) : ℝ :=
  seedIncoming_signedScalar e χ (y,J (y,p))

/-- The metric and scalar slice derivatives are jointly smooth, with zero scalar reads in vacuum. -/
theorem stationLowPullback (e : Canonical.Background x) (G : EinsteinFlow c)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (χ : Test) (a : ℝ) {V : Set (Param × QuotientPoint)}
    {J : Param × QuotientPoint → QuotientPoint}
    (hV : IsOpen V) (h₀ : ((0,a),0,0) ∈ V)
    (hJ : ContDiffOn ℝ ∞ J V) (hZero : J ((0,a),0,0) = (0,0)) :
    let f := stationLowScalar e χ J
    let F := fun w : (Param × ℝ) × ℝ => radialSliceDeriv (f w.1.1) (w.1.2,w.2)
    let U := fun w : (Param × ℝ) × ℝ => angularSliceDeriv (f w.1.1) (w.1.2,w.2)
    ∃ O : Set ((Param × ℝ) × ℝ), IsOpen O ∧ (((0,a),0),0) ∈ O ∧
      ContDiffOn ℝ ∞ (stationLowMetric e χ J) O ∧ ContDiffOn ℝ ∞ F O ∧
      ContDiffOn ℝ ∞ U O ∧ ∀ s t r : ℝ, F (((0,s),t),r) = 0 ∧ U (((0,s),t),r) = 0 := by
  intro f F U
  obtain ⟨M, hM, hM₀, hψ, hα, hβ, hψPos, _, _⟩ :=
    seedIncoming_registeredProfiles e G hFlow hLift χ a
  obtain ⟨S, hS, hS₀, hScalar⟩ := seedIncoming_signedScalar_near e G hFlow χ a
  let pack (w : (Param × ℝ) × ℝ) : Param × QuotientPoint := (w.1.1,w.1.2,w.2)
  let chart := J ∘ pack
  let state (w : (Param × ℝ) × ℝ) := (w.1.1,chart w)
  let W := pack ⁻¹' V
  let O := W ∩ state ⁻¹' (M ∩ S)
  have hPack : ContDiff ℝ ∞ pack := contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)
  have hChart : ContDiffOn ℝ ∞ chart W := hJ.comp hPack.contDiffOn (fun _ hw => hw)
  have hState : ContDiffOn ℝ ∞ state W := contDiffOn_fst.fst.prodMk hChart
  have hO : IsOpen O :=
    hState.continuousOn.isOpen_inter_preimage (hV.preimage hPack.continuous) (hM.inter hS)
  have hBase : (((0,a),0),0) ∈ O := by
    change ((0,a),0,0) ∈ V ∧ ((0,a),J ((0,a),0,0)) ∈ M ∩ S
    rw [hZero]
    exact ⟨h₀, hM₀, hS₀⟩
  have hStateO := hState.mono (show O ⊆ W from inter_subset_left)
  have hψJ := hψ.comp hStateO (fun _ (hw : _ ∈ O) => hw.2.1)
  have hαJ := hα.comp hStateO (fun _ (hw : _ ∈ O) => hw.2.1)
  have hβJ := hβ.comp hStateO (fun _ (hw : _ ∈ O) => hw.2.1)
  have hSpeed := (hαJ.div (hψJ.pow 2) (fun w (hw : w ∈ O) =>
    pow_ne_zero 2 (hψPos (state w) hw.2.1).ne')).add hβJ
  have hReads (g : (Param × ℝ) × ℝ → ℝ) (hg : ContDiffOn ℝ ∞ g O) :
      ContDiffOn ℝ ∞ (fun w => radialSliceDeriv (fun p => g ((w.1.1,p.1),p.2)) (w.1.2,w.2)) O ∧
      ContDiffOn ℝ ∞ (fun w => angularSliceDeriv (fun p => g ((w.1.1,p.1),p.2)) (w.1.2,w.2)) O := by
    have hD := hg.fderiv_of_isOpen hO (m := ∞) (by simp)
    have hAt (w : (Param × ℝ) × ℝ) (hw : w ∈ O) : DifferentiableAt ℝ g w :=
      (hg.contDiffAt (hO.mem_nhds hw)).differentiableAt (by simp)
    have hRad : ContDiffOn ℝ ∞ (fun w => fderiv ℝ g w ((0,0),1)) O :=
      hD.clm_apply contDiffOn_const
    have hAng : ContDiffOn ℝ ∞ (fun w => fderiv ℝ g w ((0,1),0)) O :=
      hD.clm_apply contDiffOn_const
    refine ⟨hRad.congr ?_, hAng.congr ?_⟩
    · intro w hw
      exact ((hAt w hw).hasFDerivAt.comp_hasDerivAt w.2
        ((hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id' w.2))).deriv
    · intro w hw
      exact ((hAt w hw).hasFDerivAt.comp_hasDerivAt w.1.2
        (((hasDerivAt_const w.1.2 w.1.1).prodMk (hasDerivAt_id' w.1.2)).prodMk
          (hasDerivAt_const w.1.2 w.2))).deriv
  have hChartO := hChart.mono (show O ⊆ W from inter_subset_left)
  obtain ⟨hRt, hUt⟩ := hReads (Prod.fst ∘ chart) hChartO.fst
  have hUr := (hReads (Prod.snd ∘ chart) hChartO.snd).2
  have hMetric : ContDiffOn ℝ ∞ (stationLowMetric e χ J) O :=
    ((hαJ.mul (hψJ.pow 2)).mul hRt).mul (hUr.add (hSpeed.mul hUt))
  have hScalarJ : ContDiffOn ℝ ∞ (fun w => f w.1.1 (w.1.2,w.2)) O :=
    hScalar.comp hStateO (fun _ hw => hw.2.2)
  obtain ⟨hF, hU⟩ := hReads (fun w => f w.1.1 (w.1.2,w.2)) hScalarJ
  refine ⟨O, hO, hBase, hMetric, hF, hU, ?_⟩
  intro s t r
  have hVac : f (0,s) = fun _ => 0 := by
    funext p
    exact seedIncoming_signedScalar_zero χ s (J ((0,s),p)).1 (J ((0,s),p)).2
  change radialSliceDeriv (f (0,s)) (t,r) = 0 ∧ angularSliceDeriv (f (0,s)) (t,r) = 0
  rw [hVac]
  simp [radialSliceDeriv, angularSliceDeriv]

end QG.Scalar.Measurements.Stations
