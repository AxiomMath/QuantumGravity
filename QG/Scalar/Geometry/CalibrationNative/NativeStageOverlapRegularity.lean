import QG.Scalar.Geometry.CalibrationNative.NativeCoefficientPlacedCover
import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedADM
import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedConstraintTrace
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshSmoothCoordinates
import QG.Scalar.Geometry.Radial.Evolution.RadialSolveOverlap

/-! Smoothness of the original fitted symbol from physical agreement on the
overlap of regular radial solves. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.NativeCoefficientPlacedCover

open QG.ScalarModel QG.Canonical QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (Schedule active r units)
open QG.Canonical.BH.RegularFlow (coordinates)
open NativeAperture NativeRadialRatio NativeMeshSmooth Dirichlet
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private dilatedEnergy_scalarOnly from QG.Scalar.Geometry.Radial.Evolution.RadialPhaseSixStagePlacement

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- On the open order-six overlap, stage validity supplies the installed
regular radial solve. The selected transported solve agrees in the
three quantities needed by the ratio: ADM mass, positive-radius
conformal trace and angular curvature. The radius is the original
stage's outer root. -/
theorem continuation_native_ratio_contDiffAt_of_inverse_overlap
    (A : Canonical.BH.Continuation g J) (t : ℝ) (k : ℕ) {b : ℝ} (hb : 0 < b)
    {B : ℕ → ℝ} (chart : onBranch (A.y t) (A.a t) 6 b B (A.solve t)) :
    ∃ ε > (0 : ℝ), ∀ {s : Schedule} {j : ℕ} (S : Stage s j), S.valid →
      ∀ {L : ℝ}, L ∈ Icc (1 / 4 : ℝ) 4 → ∀ {I : Set (Coeff S)}, IsOpen I →
        (∀ p ∈ I, amplitude S p ∈ S.tube ∧
          xNorm 6 (dilatedEnergy L⁻¹ (toEnergy units (datum S p)) - A.y t) < ε) →
        ∀ p ∈ I, ContDiffAt ℝ (↑k + 1) (ratio S) p := by
  obtain ⟨r₁, hr₁, hADM⟩ := continuation_selected_native_ADM_plane A t (k + 2) hb chart
  obtain ⟨r₂, hr₂, hTraces⟩ := continuation_selected_native_trace_plane_order A t (k + 2) hb chart
  obtain ⟨r₃, hr₃, hSelected⟩ := continuation_selected_radialSolve_of_inverse_overlap A t hb chart
  refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), ?_⟩
  intro s j S hValid L hL I hI hChart
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num) hL.1
  have hLi : L⁻¹ ∈ Icc (1 / 4 : ℝ) 4 := by
    constructor
    · rw [← one_div, le_div_iff₀ hLp]
      linarith [hL.2]
    · rw [← one_div, div_le_iff₀ hLp]
      linarith [hL.1]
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
    ⟨fun m => (dilatedEnergy_X_active hLi (hSmooth p m)).1,
      dilatedEnergy_scalarOnly (inv_ne_zero hLp.ne') (hScalar p)⟩
  have hAperture (p : Coeff S) (hp : p ∈ I) : 0 < aperture S p :=
    hl.trans_le (hLaw _ (hChart p hp).1).2.2.2.1
  have hCoordinates : ContDiffOn ℝ (k + 2 : ℕ) (fun p => coordinates 6 (Y p)) I := fun p hp =>
    (mesh_coordinates_contDiffAt S p (hAperture p hp) (inv_pos.mpr hLp) 6 (k + 2)).contDiffWithinAt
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
  have hAdm : ContDiffOn ℝ (k + 2 : ℕ) (adm S) I := by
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
  have hConformal : ContDiffOn ℝ (k + 2 : ℕ) (Function.uncurry (conformalTrace S)) (I ×ˢ Ioi 0) :=
    hTrace.congr fun p hp => (hAgree p.1 hp.1).1 (mem_Ici.mpr (mem_Ioi.mp hp.2).le)
  have hCurv : ContDiffOn ℝ (↑k + 1) (curvatureTrace S) (I ×ˢ Ioi 0) :=
    (hCurvature.of_le (by exact_mod_cast Nat.le_succ (k + 1))).congr
      fun p hp => (hAgree p.1 hp.1).2.2 hp.2
  intro p hp
  have hReg : ∀ᶠ c in 𝓝 p,
      regularSolve (datum S c) (S.solve (datum S c)) (conformalTrace S c) ∧ 0 < adm S c :=
    Filter.Eventually.mono (hI.mem_nhds hp) fun c hc => hInstalled c hc
  have hRadius : 0 < radius S p :=
    (regularSolve_outerSixSphere (hInstalled p hp).1 (hInstalled p hp).2).1.1.1
  have hN : I ×ˢ Ioi (0 : ℝ) ∈ 𝓝 (p, radius S p) :=
    (hI.prod isOpen_Ioi).mem_nhds ⟨hp, hRadius⟩
  have hn : ((k + 2 : ℕ) : ℕ∞ω) = ↑k + 2 := by exact_mod_cast rfl
  have hm := hAdm.contDiffAt (hI.mem_nhds hp)
  have hψ := hConformal.contDiffAt hN
  rw [hn] at hm hψ
  exact (ratio_contDiffAt_and_norm_le S p k (hAperture p hp) hReg hm hψ
    (hCurv.contDiffAt hN)).1

/-- On the common native mesh and its fixed probes, the placed
coefficient neighborhood is an inverse-dilated chart at every
sufficiently late active stage. If the installed stage is valid there
and its tube contains these placed coefficients, the original fitted
integral has the prescribed order on the original annular germ. -/
theorem continuation_native_fitted_contDiffAt_of_placed_tube
    (A : Canonical.BH.Continuation g J) (t : ℝ) (k : ℕ) {b : ℝ} (hb : 0 < b)
    {B : ℕ → ℝ} (chart : onBranch (A.y t) (A.a t) 6 b B (A.solve t))
    {s : Schedule} (S : ∀ j, Stage s j) {j₁ : ℕ}
    (hProject : ∀ j ≥ j₁, ∀ z, Amplitude z →
      scalar ((S j).project z) = scalar (nativeRadialPhysicalProject s j z))
    {N : ℕ} (probe : Fin N → Amp) {e : ℝ} (he : 0 < e)
    (hProbe : ∀ i, Annular (probe i) ∧ scalar (probe i) = probe i ∧ radialScalar (probe i))
    (hPower : ∀ L ∈ Icc (1 / 4 : ℝ) 4,
      4 * e ≤ probePower probe (L • dilate L (toAmp units (A.y t)))) :
    let T (j : ℕ) := stageWithNativeProbes (S j) (S 0) probe he hProbe
    ∃ c > (0 : ℝ), ∃ H ≥ (0 : ℝ), ∀ n (v : Fin n → Amp), (∀ i, Annular (v i)) →
      ∀ᶠ R in atTop, ∀ j, active R j →
        (T j).valid →
        (∀ u ∈ placedCoefficients (T j) (native R j (A.y t)) H (c / s.band j ^ (7 : ℕ)),
          amplitude (T j) u ∈ (T j).tube) →
        ContDiffAt ℝ (↑k + 1) (fun p => (T j).fitted (NativePlaneLocality.nativePlane R j (A.y t) v p)) 0 := by
  obtain ⟨ε, hε, hRatio⟩ := continuation_native_ratio_contDiffAt_of_inverse_overlap A t k hb chart
  obtain ⟨c, hc, H, hH, hCover⟩ :=
    continuation_native_activeCoefficients_placedCover A t S hProject hε probe he hProbe hPower
  let T (j : ℕ) := stageWithNativeProbes (S j) (S 0) probe he hProbe
  refine ⟨c, hc, H, hH, fun n v hv => ?_⟩
  filter_upwards [hCover n v hv] with R hR j hActive hValid hTube
  have hL := active_ratio R j hActive
  have hRpos : 0 < R := by
    have hr : 0 < r j := by unfold r; positivity
    linarith [hActive.2]
  obtain ⟨d, hd, hOpen, hCompact, hSubset, hChart⟩ := hR j hActive
  rw [show (↑k + 1 : ℕ∞ω) = ↑(k + 1 : ℕ) by exact_mod_cast rfl]
  apply NativeRatioExtension.fitted_contDiffAt_of_ratio (T j) hRpos (A.lift t).2.2.1 hv
    hValid (k + 1) hd hCompact
  · intro p hp a ha
    let u := NativeRatioExtension.coefficients (T j)
      (DS.translate a (NativePlaneLocality.nativePlane R j (A.y t) v p))
    have hu := hSubset (subset_closure ⟨p, hp, a, ha, rfl⟩ : u ∈
      closure (NativeRatioExtension.activeCoefficients (T j) (R := R) (A.y t) v d))
    have h : amplitude (T j) u ∈ (T j).tube := hTube u hu
    simpa only [u, NativeRatioExtension.coefficients_project] using h
  · intro u hu
    have h := hRatio (T j) hValid hL hOpen
      (fun p hp => ⟨hTube p hp, (hChart p hp).2.2⟩) u (hSubset hu)
    simpa only [Nat.cast_succ] using h

end QG.Scalar.Geometry.NativeCoefficientPlacedCover
