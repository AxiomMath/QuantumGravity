import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeWidth
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeActivation
import QG.Scalar.Geometry.CalibrationNative.NativePositiveDilation

/-! Positive-radius geometry on admitted activation charts. -/

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Canonical.BH.RegularFlow (coordinates)
open QG.Canonical.ClockMargins (referencePath)
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open QG.Scalar.Geometry NativeAperture NativeRadialRatio NativeMeshSmooth Dirichlet
  NativeCoefficientPlacedCover OuterSixSphereDifferential
open private dilatedEnergy_scalarOnly from QG.Scalar.Geometry.Radial.Evolution.RadialPhaseSixStagePlacement
open private norm_radialPoint_of_pos from QG.Scalar.Geometry.Radial.Evolution.RadialConstraintODE

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem tubeRatio_observables_of_inverse_overlap
    (A : QG.Canonical.BH.Continuation g J) (t : ℝ) {b : ℝ} (hb : 0 < b)
    {B : ℕ → ℝ} (chart : onBranch (A.y t) (A.a t) 6 b B (A.solve t)) :
    ∃ ε > (0 : ℝ), ∀ {s : Schedule} {j : ℕ} (S : Stage s j), S.valid →
      ∀ {L : ℝ}, 0 < L → ∀ {I : Set (Coeff S)}, IsOpen I →
        (∀ p ∈ I, amplitude S p ∈ S.tube ∧
          xNorm 6 (dilatedEnergy L⁻¹ (toEnergy units (datum S p)) - A.y t) < ε) →
        MapsTo (fun p => (p, radius S p)) I (I ×ˢ Ioi 0) ∧
        ContDiffOn ℝ 5 (equation (conformalTrace S)) (I ×ˢ Ioi 0) ∧
        ContDiffOn ℝ 4 (adm S) I ∧ ContDiffOn ℝ 4 (area S) (I ×ˢ Ioi 0) := by
  obtain ⟨r₁, hr₁, hADM⟩ := continuation_selected_native_ADM_plane A t 5 hb chart
  obtain ⟨r₂, hr₂, hTraces⟩ := continuation_selected_native_trace_plane_order A t 5 hb chart
  obtain ⟨r₃, hr₃, hSelected⟩ := continuation_selected_radialSolve_of_inverse_overlap A t hb chart
  refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), ?_⟩
  intro s j S hValid L hLp I hI hChart
  obtain ⟨_, lower, hl, _, _, hLaw⟩ := hValid
  let Y (p : Coeff S) := dilatedEnergy L⁻¹ (toEnergy units (datum S p))
  let a (p : Coeff S) := dilatedSolve L (A.solve t) (toEnergy units (datum S p))
  let ψ (p : Coeff S) := radialFourthRoot (a p)
  have hScalar (p : Coeff S) : ScalarOnly (toEnergy units (datum S p)) :=
    scalarOnly_spherical_energy _
  have hRadial (p : Coeff S) : radialScalar (datum S p) := spherical_is_radial _
  have hSmooth (p : Coeff S) : SmoothEnergy (toEnergy units (datum S p)) :=
    stage_radialData_smoothEnergy S (amplitude_valid S p)
  have hData (p : Coeff S) : SmoothEnergy (Y p) ∧ ScalarOnly (Y p) :=
    ⟨fun m => (dilatedEnergy_X_of_pos (inv_pos.mpr hLp) (hSmooth p m)).1,
      dilatedEnergy_scalarOnly (inv_ne_zero hLp.ne') (hScalar p)⟩
  have hAperture (p : Coeff S) (hp : p ∈ I) : 0 < aperture S p :=
    hl.trans_le (hLaw _ (hChart p hp).1).2.2.2.1
  have hCoordinates : ContDiffOn ℝ 5 (fun p => coordinates 6 (Y p)) I := fun p hp =>
    (mesh_coordinates_contDiffAt S p (hAperture p hp) (inv_pos.mpr hLp) 6 5).contDiffWithinAt
  have hInstalled (p : Coeff S) (hp : p ∈ I) :
      regularSolve (datum S p) (S.solve (datum S p)) (conformalTrace S p) ∧ 0 < adm S p := by
    have h := hLaw _ (hChart p hp).1
    exact ⟨h.2.2.2.2.1, hl.trans_le h.2.2.2.2.2.1⟩
  have hSolve (p : Coeff S) (hp : p ∈ I) :
      radialScalar (datum S p) ∧ regularSolve (datum S p) (a p) (ψ p) :=
    ⟨hRadial p, hSelected hLp (hRadial p) (hScalar p) (hSmooth p) (hData p).1
      ((hChart p hp).2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))⟩
  have hAgree (p : Coeff S) (hp : p ∈ I) :=
    regularSolve_radial_observables_eq (hInstalled p hp).1 (hSolve p hp).2 (hScalar p) (hRadial p)
  have hAdm : ContDiffOn ℝ 5 (adm S) I := by
    apply (hADM (datum S) (fun _ => L) ψ contDiffOn_const (fun _ _ => hLp) hSolve
      (fun p hp => ⟨(hData p).1, (hData p).2, (hChart p hp).2.trans_le (min_le_left _ _)⟩)
      hCoordinates).congr
    exact fun p hp => (hAgree p hp).2.1
  have hEnergy (m : ℕ) : ContDiffOn ℝ ∞ (fun p => coordinates m (toEnergy units (datum S p))) I := by
    apply contDiffOn_infty.mpr
    intro n p hp
    have h := (mesh_coordinates_contDiffAt S p (hAperture p hp)
      (D := 1) one_pos m n).contDiffWithinAt (s := I)
    simpa only [show ∀ u : Amp, dilatedEnergy 1 u = u by intro u; ext x i; simp [dilatedEnergy]] using h
  obtain ⟨hTrace, hCurvature⟩ := hTraces hI (datum S) ψ hLp hSolve
    (fun p hp => ⟨(hData p).1, (hData p).2,
      (hChart p hp).2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩) hCoordinates hEnergy
  have hConformal : ContDiffOn ℝ 5 (Function.uncurry (conformalTrace S)) (I ×ˢ Ioi 0) :=
    hTrace.congr fun p hp => (hAgree p.1 hp.1).1 (mem_Ici.mpr (mem_Ioi.mp hp.2).le)
  have hCurv : ContDiffOn ℝ 4 (curvatureTrace S) (I ×ˢ Ioi 0) :=
    (hCurvature.of_le (by norm_num)).congr
      fun p hp => (hAgree p.1 hp.1).2.2 hp.2
  have hOpen := hI.prod (isOpen_Ioi (a := (0 : ℝ)))
  refine ⟨?_, ?_, hAdm.of_le (by norm_num), ?_⟩
  · intro p hp
    exact ⟨hp, (regularSolve_outerSixSphere (hInstalled p hp).1 (hInstalled p hp).2).1.1.1⟩
  · change ContDiffOn ℝ 5 (fun p : Coeff S × ℝ => p.2 *
      Function.uncurry (conformalTrace S) p ^ 2 - 6 * adm S p.1) (I ×ˢ Ioi 0)
    have hMass : ContDiffOn ℝ 5 (fun p : Coeff S × ℝ => adm S p.1) (I ×ˢ Ioi 0) :=
      hAdm.comp contDiffOn_fst (fun (_ : Coeff S × ℝ) hp => hp.1)
    exact (contDiffOn_snd.mul (hConformal.pow 2)).sub (contDiffOn_const.mul hMass)
  · intro p hp
    have hN := hOpen.mem_nhds hp
    have hDiff := hConformal.contDiffAt hN
    have hψ := ((hInstalled p.1 hp.1).1.2.2.1 (radialPoint p.2)).1
    change 0 < conformalTrace S p.1 ‖radialPoint p.2‖ at hψ
    rw [norm_radialPoint_of_pos hp.2] at hψ
    have hCast : ((4 : ℕ) : ℕ∞ω) + 1 = 5 := by rw [← Nat.cast_succ]; rfl
    exact (area_contDiffAt S p 4 (by simpa only [hCast] using hDiff)
      (hCurv.contDiffAt hN) hψ).contDiffWithinAt

/-- One width at a compact set of dates gives the equation and area
regularity on the installed positive-radius chart. The selected radial
solve transfers a common ADM floor to the installed solve. -/
theorem regularHeatScheduledTube_compact_observables {K : Set ℝ}
    (A : QG.Canonical.BH.Continuation g J) (hK : IsCompact K) (hKn : K.Nonempty) :
    ∃ ε > (0 : ℝ), ∃ lower > (0 : ℝ), ∀ (t : K) {s : Schedule} {j : ℕ}
      (S : Stage s j), S.valid → ∀ {L : ℝ}, (1 / 4 : ℝ) ≤ L →
      ∀ {I : Set (Coeff S)}, IsOpen I →
      (∀ p ∈ I, amplitude S p ∈ S.tube ∧
        xNorm 6 (dilatedEnergy L⁻¹ (toEnergy units (datum S p)) - A.y t) < ε) →
      MapsTo (fun p => (p, radius S p)) I (I ×ˢ Ioi 0) ∧
      ContDiffOn ℝ 5 (equation (conformalTrace S)) (I ×ˢ Ioi 0) ∧
      ContDiffOn ℝ 4 (adm S) I ∧ ContDiffOn ℝ 4 (area S) (I ×ˢ Ioi 0) ∧
      ∀ p ∈ I, lower ≤ adm S p := by
  obtain ⟨I, _, _, hKI, _, _, _, b, hb, _, _, _, ⟨B, hBranch⟩, _⟩ := A.moves K hK
  choose d hd hObs using fun t : K => tubeRatio_observables_of_inverse_overlap A t hb (hBranch t (hKI t.property))
  obtain ⟨ε, hε, _, hCover⟩ := continuation_compact_selected_charts A hK hKn d hd
  obtain ⟨a₀, ha₀, lower, hLower, hSelected⟩ :=
    continuation_compact_selected_radialMargins A hK (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨min ε a₀, lt_min hε ha₀, lower, hLower, fun t s j S hValid L hL I hI hNear => ?_⟩
  have hL₀ : 0 < L := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hL
  have hY (p : Coeff S) : SmoothEnergy (dilatedEnergy L⁻¹ (toEnergy units (datum S p))) :=
    fun m => (dilatedEnergy_X_of_pos (inv_pos.mpr hL₀) (stage_radialData_smoothEnergy S (amplitude_valid S p) m)).1
  obtain ⟨τ, _, hτ⟩ := hCover t
  obtain ⟨hGraph, hF, hM, hA⟩ := hObs τ S hValid hL₀ hI
    (fun p hp => ⟨(hNear p hp).1, hτ _ (hY p) ((hNear p hp).2.trans_le (min_le_left _ _))⟩)
  refine ⟨hGraph, hF, hM, hA, fun p hp => ?_⟩
  let q := datum S p
  have hRad : radialScalar q := spherical_is_radial _
  have hScalar : ScalarOnly (toEnergy units q) := scalarOnly_spherical_energy _
  have hSmooth : SmoothEnergy (toEnergy units q) := stage_radialData_smoothEnergy S (amplitude_valid S p)
  obtain ⟨τ', hSolve, hMass, _, _⟩ :=
    hSelected t hL hRad hScalar hSmooth (hY p) ((hNear p hp).2.trans_le (min_le_right _ _))
  obtain ⟨_, _, _, _, _, hLaw⟩ := hValid
  have hInstalled := (hLaw _ (hNear p hp).1).2.2.2.2.1
  exact hMass.trans_eq (regularSolve_radial_observables_eq hInstalled hSolve hScalar hRad).2.1.symm

/-- Choose a width and ADM floor at each depth for both references.
On an admitted chart at an actual activation date, these choices
supply the qualitative geometry required by the ratio price. -/
theorem regularHeatScheduledTube_activation_observables (a : QG.Canonical.BH.Pair J) :
    ∃ ε lower : ℕ → Bool → ℝ, (∀ n i, 0 < ε n i ∧ 0 < lower n i) ∧
      ∀ {s : Schedule} {j : ℕ} (S : Stage s j), S.valid →
      ∀ {R₀ : ℝ}, 0 < R₀ → ∀ γ : regularHeatScheduledTubeActivationIndex s R₀ j,
        (a.ref γ.val.2.1).evolution.launch 8 + γ.val.2.2 ∈
          regularHeatScheduledTubeSlab a (s.m j) γ.val.2.1 →
        ∀ {X ρ : ℝ},
        let I := placedCoefficients S (regularHeatScheduledTubeReference a γ) X ρ
        (∀ p ∈ I, amplitude S p ∈ S.tube ∧
          xNorm 6 (dilatedEnergy (γ.val.1 / r j)⁻¹ (toEnergy units (datum S p)) -
            referencePath a γ.val.2.1 γ.val.2.2) < ε (s.m j) γ.val.2.1) →
        MapsTo (fun p => (p, radius S p)) I (I ×ˢ Ioi 0) ∧
        ContDiffOn ℝ 5 (equation (conformalTrace S)) (I ×ˢ Ioi 0) ∧
        ContDiffOn ℝ 4 (adm S) I ∧ ContDiffOn ℝ 4 (area S) (I ×ˢ Ioi 0) ∧
        ∀ p ∈ I, lower (s.m j) γ.val.2.1 ≤ adm S p := by
  have hK (n : ℕ) (i : Bool) : IsCompact (regularHeatScheduledTubeSlab a n i) := isCompact_Icc
  have hNonempty (n : ℕ) (i : Bool) : (regularHeatScheduledTubeSlab a n i).Nonempty := by
    refine ⟨(a.ref i).evolution.launch 8, le_rfl, le_add_of_nonneg_right ?_⟩
    positivity
  choose ε hε lower hLower hObs using fun n i =>
    regularHeatScheduledTube_compact_observables (a.ref i).evolution (hK n i) (hNonempty n i)
  refine ⟨ε, lower, fun n i => ⟨hε n i, hLower n i⟩, ?_⟩
  intro s j S hValid R₀ hR₀ γ hDate X ρ I hNear
  have hw : Amplitude (regularHeatScheduledTubeReference a γ) :=
    NativePlaneLocality.amplitude_native (hR₀.trans_le γ.property.1) j
      ((a.ref γ.val.2.1).evolution.lift _).2.2.1
  exact hObs (s.m j) γ.val.2.1 ⟨_, hDate⟩ S hValid (active_ratio _ _ γ.property.2.1).1
    (isOpen_placedCoefficients S hw X ρ) hNear

end QG.Scalar.Fields
