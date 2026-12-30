import QG.Scalar.Integration.ClockCoordinates.RegisteredLineTranslationCut
import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockResolution
import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningPhysicalReduction
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRowClosure
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFourierShift

/-! Covariance of the native key–age masks compressed by the registered line read. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson
open Canonical.ReleasedColumn (ReleaseIndex)
open Canonical.SpatialInput (translate)
open Spectral (translations)
open QG.Scalar.Binding.MovingAttachmentRotation (restLift)
open QG.Scalar.Microscopic.ClockAnalysisDilation (ClockLabel)
open QG.Scalar.Microscopic.PhysicalClockResolution (AngularActions)
open QG.Scalar.Microscopic.PhysicalPolygonRowClosure (mask mask_ae)
open QG.Scalar.Microscopic.ReleasedClockResolution (nativeLabel nativeLabel_measurable)
open private pullCentre pullCentre_preserving from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFourierShift
open private rowMomentum_eq from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningPhysicalReduction

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 950000
set_option quotPrecheck false

variable (c : Constants) (μ : Measure Front.Fine)

local notation "X" => (elementaryInputs c).witness
local notation "release" => μ.prod (volume : Measure (ℝ × Space3))

/-- The compressed measurable key–age cut commutes with momentum cuts,
scalar sign and rest rotations when the release read intertwines their actions. -/
theorem lineKeyActions [IsFiniteMeasure μ]
    (hrev : MeasurePreserving Front.reverse μ μ)
    (F : completedHilbert.E →L[ℂ] Lp completedHilbert.E 2 release)
    (shift : ∀ (Y : Space3) v, ∀ᵐ p : ReleaseIndex ∂release,
      F (translate X Y v) p = F v (p.1, p.2.1, p.2.2 - Y))
    (sgn : ∀ v, ∀ᵐ p : ReleaseIndex ∂release,
      F ((X).θ.boundary.symmetry.sign v) p =
        (X).θ.boundary.symmetry.sign (F v (Front.reverse p.1, p.2)))
    (turn : ∀ (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) v, ∀ᵐ p : ReleaseIndex ∂release,
      F ((X).F.boost A v) p = (X).F.boost A (F v (p.1, p.2.1,
        (restLift A hA).momentum.symm p.2.2)))
    (U : Set ClockLabel) (hU : MeasurableSet U) :
    AngularActions (x := X) (F.adjoint.comp ((mask (nativeLabel_measurable hU)).comp F)) := by
  let x := (elementaryInputs c).witness
  let K : Lp completedHilbert.E 2 release →L[ℂ] Lp completedHilbert.E 2 release :=
    mask (nativeLabel_measurable hU)
  let P : Op completedHilbert := F.adjoint.comp (K.comp F)
  have hComm (G V : Unitary completedHilbert completedHilbert)
      (T : ReleaseIndex → ReleaseIndex) (hT : MeasurePreserving T release release)
      (hLabel : ∀ p, nativeLabel (T p) = nativeLabel p)
      (hRead : ∀ v, ∀ᵐ p ∂release, F (G v) p = V (F v (T p))) :
      Function.Commute P G := by
    have hMasked (v : completedHilbert.E) :
        ∀ᵐ p ∂release, K (F (G v)) p = V (K (F v) (T p)) := by
      filter_upwards [hRead v, mask_ae (nativeLabel_measurable hU) (F (G v)),
        hT.quasiMeasurePreserving.ae (mask_ae (nativeLabel_measurable hU) (F v))] with p hv hp hTp
      change K (F v) (T p) = (nativeLabel ⁻¹' U).indicator (F v) (T p) at hTp
      have hm : T p ∈ nativeLabel ⁻¹' U ↔ p ∈ nativeLabel ⁻¹' U := by
        change nativeLabel (T p) ∈ U ↔ nativeLabel p ∈ U
        rw [hLabel]
      rw [hp, hTp]
      by_cases h : p ∈ nativeLabel ⁻¹' U
      · rw [indicator_of_mem h, indicator_of_mem (hm.mpr h), hv]
      · rw [indicator_of_notMem h, indicator_of_notMem (mt hm.mp h), map_zero]
    have hForm (u v : completedHilbert.E) : ⟪G u, P (G v)⟫_ℂ = ⟪u, P v⟫_ℂ := by
      change ⟪G u, F.adjoint (K (F (G v)))⟫_ℂ = ⟪u, F.adjoint (K (F v))⟫_ℂ
      rw [F.adjoint_inner_right, F.adjoint_inner_right, L2.inner_def, L2.inner_def]
      let f (p : ReleaseIndex) : ℂ := ⟪F u p, K (F v) p⟫_ℂ
      have hf : AEStronglyMeasurable f release :=
        (L2.integrable_inner (F u) (K (F v))).aestronglyMeasurable
      calc
        _ = ∫ p, f (T p) ∂release := by
          apply integral_congr_ae
          filter_upwards [hRead u, hMasked v] with p hu hv
          change ⟪F (G u) p, K (F (G v)) p⟫_ℂ = ⟪F u (T p), K (F v) (T p)⟫_ℂ
          rw [hu, hv, V.inner_map_map]
        _ = _ := by
          have hMap := integral_map hT.measurable.aemeasurable (hT.map_eq.symm ▸ hf)
          simpa only [hT.map_eq] using hMap.symm
    intro v
    apply ext_inner_left ℂ
    intro w
    let u := G.symm w
    have hw : G u = w := G.apply_symm_apply w
    change ⟪w, P (G v)⟫_ℂ = ⟪w, G (P v)⟫_ℂ
    rw [← hw, G.inner_map_map]
    exact hForm u v
  have hTranslate (Y : Space3) : Commute (translate x Y) P := by
    let G := translations x.F.charge c.hbar (0, c.length • Y)
    have h : Function.Commute P G :=
      hComm G (LinearIsometryEquiv.refl ℂ completedHilbert.E) (pullCentre Y)
        (pullCentre_preserving μ Y) (fun _ => rfl) (shift Y)
    exact (ContinuousLinearMap.ext fun v => (h v).symm)
  refine ⟨?_, ?_, ?_⟩
  · intro W hW
    let W' := (fun q : Space3 => (c.hbar / c.length) • q) ⁻¹' W
    have hW' : MeasurableSet W' := (measurable_const_smul (c.hbar / c.length)) hW
    have h := (lineTranslation_cut x P hTranslate W' hW').symm
    rw [rowMomentum_eq (x := x) W] at h
    exact h
  · let T := Prod.map Front.reverse (id : ℝ × Space3 → ℝ × Space3)
    exact hComm x.θ.boundary.symmetry.sign x.θ.boundary.symmetry.sign T
      (hrev.prod (MeasurePreserving.id _)) (fun _ => rfl) sgn
  · intro A hA
    let R := (restLift A hA).momentum.symm
    let T := Prod.map (id : Front.Fine → Front.Fine) (Prod.map (id : ℝ → ℝ) R)
    have hT : MeasurePreserving T release release :=
      (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod R.measurePreserving)
    exact hComm (x.F.boost A) (x.F.boost A) T hT (fun _ => rfl) (turn A hA)

end QG.Scalar.Integration.RegisteredClockBlocks
