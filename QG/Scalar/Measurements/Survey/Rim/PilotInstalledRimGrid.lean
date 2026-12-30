import QG.Scalar.Measurements.Survey.Rim.PilotInstalledDesign
import QG.Scalar.Measurements.Survey.Rim.PilotRimInstalledArm

/-! The finite stationary axes and their registered pilot rows. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Metric Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical
open QG.Canonical.Stations QG.Canonical.PilotSettings QG.Canonical.StationSources
open QG.Scalar.Laboratory.NativePilotAdmission
open QG.Scalar.Barriers (modes)
open QG.ScalarModel.Stations (frequency)
open scoped Classical InnerProductSpace Interval

set_option autoImplicit false

/-- The stationary axes are fixed by the disk and rim index before the
dilation and prediction, and all actual supports fit the prior collar. -/
theorem SeedPilotAnnulus.installedRimGrid {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    {B : SeedBox e hχ b τ center} (J : SeedPilotAnnulus B) (hτ : 0 < τ)
    {C₀ : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse modes (B.D θ) true C₀)
    {I : Band} (hI : I.B ≤ 7*b/8) (κ : Fin 6 → ℝ) (hκ : ∀ i, 0 < κ i)
    {d Dmax : ℝ} (hd : d < J.lo/2) (hD : 2*b < Dmax) (K lower : ℝ) :
    let P := B.prior hτ V I hI
    let χrim : ContDiffBump (0 : Space3) :=
      ⟨J.lo/4,J.lo/2,by linarith [J.posRadius],by linarith [J.posRadius]⟩
    ∃ R ≥ (1:ℝ), lower ≤ R ∧ ∃ D : Design, D.depth = 1 ∧ D.grazingSine = 1 ∧
    (∀ i, D.rimX i = 1) ∧ (∀ i, D.bump i = D.bump 0) ∧
    (∀ i, (2*J.M)*D.width i ≤ D.depth/16) ∧
    (∀ i, D.width i ≤ 1/(1024*(|J.M|+1))) ∧
    (∀ t, |D.saturation t| ≤ D.saturationRadius+1) ∧
    2*(K*R)^2*(∫ t in (0:ℝ)..1, |pilotChosenPulse t|) ≤ D.saturationRadius-1 ∧
    ∃ ε : ℕ → ℝ, (∀ N, 0 < ε N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) ε ∧
    ∀ᶠ N : ℕ in atTop,
    ∀ {t₀ C M : ℝ}, t₀ ≤ J.T/2 → 3*D.depth ≤ C*b →
    ∀ {ξ : ℝ}, ε N ≤ ξ → ∀ {O : Fin 6 → ℝ} {hO : ∀ i, 0 ≤ O i},
    ∀ (A : PilotChosenSchedule (stationPilotDesign D O hO C) κ N t₀ C)
      (Z : PilotChosenBands N C d Dmax 2 (fun i => κ i * frequency N i) M),
    ∃ axes : Set Amp, axes.Finite ∧ (∀ a ∈ axes, Amplitude a ∧ normAmp a ≤ R) ∧
    ∀ L > (0:ℝ), ∀ (disk : Fin 5) (i : Fin 6), i.val < 2 → ∀ θ : P.box,
    ∃ row : PilotChosenGridArm w L A Z disk ξ i θ,
      row.arm.axis row.arm.start ∈ axes ∧ (∀ β : P.box, Flight P disk row.arm N C β row.site) ∧
      ∃ (y p : Space3), J.lo ≤ ‖y‖ ∧ ‖y‖ ≤ b ∧ b-‖y‖ ≤ C/(N:ℝ) ∧
        ‖p‖ = κ i * frequency N i ∧ ⟪y,p⟫_ℝ = 0 ∧
        ∃ (hr : 0 < D.depth/(8*(N:ℝ)))
          (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y (D.depth/(8*(N:ℝ))),
            χrim.rOut < ‖q‖),
          row.site = .rim (pilotRimNormalize (pilotRimTensor χrim y p hr (κ i*frequency N i) hAnn)) y p := by
  intro P χrim
  obtain ⟨R, hR, hLower, D, hDepth, hSine, hRimX, hBump, hWidth, hNarrow, hSat, hOffset, hBudget, axesAt⟩ :=
    J.installedDesign κ hκ K lower
  obtain ⟨ε, hε, hRapid, armsAt⟩ :=
    J.pilot_installedRimArm (w := w) hτ V hI D κ hκ hd hD hSat hOffset
  refine ⟨R, hR, hLower, D, hDepth, hSine, hRimX, hBump, hWidth, hNarrow, hSat, hBudget, ε, hε, hRapid, ?_⟩
  filter_upwards [axesAt, armsAt] with N axisAt armAt
  intro t₀ C M ht₀ hDepthCap ξ hξ O hO A Z
  let Rim := Fin 5 × {i : Fin 6 // i.val < 2}
  let y (j : Rim) : Space3 := (b - D.depth/N) • (P.disks j.1).center
  have arms (j : Rim) := armAt ht₀ hDepthCap hξ A Z j.1 j.2.val j.2.property
  dsimp only at arms
  choose hLo hHi hDepthBound p hr hAnn hp hTan _ _ rows using arms
  let f (j : Rim) := pilotRimNormalize (pilotRimTensor χrim (y j) (p j) (hr j)
    (κ j.2.val * frequency N j.2.val) (hAnn j))
  let axis (j : Rim) : Amp := pilotChosenRimAxis c j.2.val (κ j.2.val * frequency N j.2.val) (f j)
  refine ⟨range axis, finite_range axis, ?_, ?_⟩
  · rintro a ⟨j, rfl⟩
    exact axisAt j.2.val j.2.property (y j) (p j) (hLo j) (hHi j) (hp j) (hTan j) (hr j) (hAnn j)
  · intro L hL disk i hi θ
    let j : Rim := (disk, ⟨i, hi⟩)
    obtain ⟨row, _, hSite, hFlight⟩ := rows j L hL θ
    change row.site = .rim (f j) (y j) (p j) at hSite
    have hWindow := row.window
    unfold Window at hWindow
    rw [hSite] at hWindow
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hAxis, _⟩ := hWindow
    exact ⟨row, ⟨j, (hAxis row.arm.start).symm⟩, hFlight,
      y j, p j, hLo j, hHi j, hDepthBound j, hp j, hTan j, hr j, hAnn j, hSite⟩

end QG.Scalar.Measurements.Stations
