import QG.Scalar.Measurements.Survey.Rim.PilotRimGrid
import QG.Scalar.Measurements.Survey.Rim.PilotGrazingInstalledArm

/-! The stationary registered arm with the common pilot design and tolerance. -/

noncomputable section
open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open Canonical Canonical.Stations Canonical.PilotSettings Canonical.StationSources QG.Scalar.Laboratory.NativePilotAdmission
open QG.Scalar.Barriers (modes)
open ScalarModel.Stations (frequency)

set_option autoImplicit false
set_option maxHeartbeats 1800000

open private grazingScheduleBase from QG.Scalar.Measurements.Survey.Rim.PilotGrazingInstalledArm

/-- Keep the stationary grid row and its literal tensor under the chosen
schedule, with the arm support fitted on every member of the prior. -/
theorem SeedPilotAnnulus.pilot_installedRimArm {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    {B : SeedBox e hχ b τ center}
    (J : SeedPilotAnnulus B) (hτ : 0 < τ)
    {C₀ : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse modes (B.D θ) true C₀)
    {I : Band} (hI : I.B ≤ 7*b/8) (D : Design) (κ : Fin 6 → ℝ) (hκ : ∀ i, 0 < κ i)
    {d Dmax satBound : ℝ} (hd : d < J.lo/2) (hD : 2*b < Dmax)
    (hSat : ∀ s, |D.saturation s| ≤ satBound)
    (hOffset : ∀ i : Fin 6, i.val < 2 → ∀ j,
      satBound * |pilotChosenPulse_train.weight j| ≤ D.offset i) :
    let P := B.prior hτ V I hI
    let χrim : ContDiffBump (0 : Space3) :=
      ⟨J.lo/4,J.lo/2,by linarith [J.posRadius],by linarith [J.posRadius]⟩
    ∃ ε : ℕ → ℝ, (∀ N, 0 < ε N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) ε ∧
      ∀ᶠ N : ℕ in atTop,
      ∀ {t₀ C separation M : ℝ}, t₀ ≤ J.T/2 → 3*D.depth ≤ C*b →
      ∀ {ξ : ℝ}, ε N ≤ ξ → ∀ {O : Fin 6 → ℝ} {hO : ∀ i, 0 ≤ O i},
      ∀ (A : PilotChosenSchedule (stationPilotDesign D O hO C) κ N t₀ C)
        (R : PilotChosenBands N C d Dmax separation (fun i => κ i * frequency N i) M)
        (disk : Fin 5) (i : Fin 6), i.val < 2 →
      let y : Space3 := (b - D.depth/N) • (P.disks disk).center
      let K : ℝ := κ i * frequency N i
      let r : ℝ := D.depth/(8*N)
      J.lo ≤ ‖y‖ ∧ ‖y‖ ≤ b ∧ b-‖y‖ ≤ C/(N:ℝ) ∧
      ∃ (p : Space3) (hr : 0 < r)
        (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y r, χrim.rOut < ‖q‖),
        let f := pilotRimNormalize (pilotRimTensor χrim y p hr K hAnn)
        ‖p‖ = K ∧ ⟪y,p⟫_ℝ = 0 ∧ flat (f,0) (f,0) = 1 ∧ tensorSite f ⊆ closedBall y r ∧
        ∀ L > (0:ℝ), ∀ prediction : P.box, ∃ row : PilotChosenGridArm w L A R disk ξ i prediction,
          row.launch = (y,p) ∧ row.site = .rim f y p ∧
          ∀ β : P.box, Flight P disk row.arm N C β row.site := by
  intro P χrim
  obtain ⟨ε, hε, hRapid, grid⟩ := J.eventually_rimGrid (w := w) hτ V hI D κ hκ hd hD hSat hOffset
  refine ⟨ε, hε, hRapid, (grid.and (J.eventually_rimSite hτ V hI D κ hκ)).mono ?_⟩
  rintro N ⟨gridAt, siteAt⟩
  intro t₀ C separation M ht₀ hDepthCap ξ hξ O hO A R disk i hi y K r
  let base := grazingScheduleBase A
  obtain ⟨_, _, _, hLo, hHi, hDepth, _, _, fits⟩ := siteAt.2 ht₀ hDepthCap base disk i hi
  obtain ⟨p, f, ⟨hr, hAnn, hf⟩, hp, hTan, hFlat, hSupport, rows⟩ :=
    gridAt ht₀ hDepthCap base R disk i hi
  refine ⟨hLo.le, hHi.le, hDepth, p, hr, hAnn, ?_⟩
  dsimp only
  rw [← hf]
  refine ⟨hp, hTan, hFlat, hSupport, ?_⟩
  intro L hL prediction
  obtain ⟨row, hLaunch, hSite, _, _⟩ := rows L hL prediction
  change row.site = .rim f y p at hSite
  let installed : PilotChosenGridArm w L A R disk ξ i prediction :=
    { arm := row.arm
      launch := row.launch
      site := row.site
      start_eq := row.start_eq
      stop_eq := row.stop_eq
      window := by
        have hWindow := window_mono hξ row.window
        unfold Window at hWindow ⊢
        rw [hSite] at hWindow ⊢
        exact hWindow
      sample_eq := row.sample_eq
      weights_eq := row.weights_eq
      rimOffset := by
        intro hj
        simpa only [stationPilotDesign, ite_eq_left hj] using row.rimOffset hj
      grazingSmooth := row.grazingSmooth
      grazingOffset := by rw [hSite]; trivial }
  refine ⟨installed, hLaunch, hSite, ?_⟩
  intro β
  change Flight P disk row.arm N C β row.site
  rw [hSite]
  change StationPlacement.fits (P.D β.val) P.collar (Ioc 0 (P.D β.val).rim)
    (P.disks disk) (C*b/N) (tsupport row.arm.h) (fun _ => tensorSite f)
  have hWindow := row.window
  unfold Window at hWindow
  rw [hSite] at hWindow
  obtain ⟨_, _, _, _, _, _, _, _, _, hPulse, _⟩ := hWindow
  have hDuration : row.arm.stop - row.arm.start = pilotChosenRimDuration D N i K := by
    rw [row.stop_eq, row.start_eq, base.rimStop i hi, add_sub_cancel_left]
  rw [hPulse, hDuration, row.start_eq]
  exact (fits pilotChosenPulse_shape f hSupport β).2

end QG.Scalar.Measurements.Stations
