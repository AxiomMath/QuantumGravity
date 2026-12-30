import QG.Scalar.Measurements.Survey.Rim.PilotChosenSchedule
import QG.Scalar.Measurements.Survey.Rim.PilotChosenWindowGrazing
import QG.Scalar.Measurements.Survey.Rim.PilotChosenPulseTrain

/-! Literal arm rows at the common dates, before the finite prediction table. -/

noncomputable section
open Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical Canonical.Stations Canonical.StationSources PilotSettings
open ScalarModel.Stations (frequency levels ray)
open QG.Scalar.Laboratory.NativePilotAdmission (pilotRegisterSample pilotEndpointNumberCut grazingQuadratureVector)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H}
  {D : Design} {κ : Fin 6 → ℝ} {N : ℕ} {t₀ L C d d' separation M ε : ℝ}

/-- Offset estimate at the installed number cut on both bumps. -/
def pilotSiteOffset (site : PilotSite w) (C off : ℝ) : Prop :=
  match site with
  | .rim _ _ _ => True
  | .grazing _ _ u date E => ∀ side t, t ∈ bumpDates u (date side) →
      2 * ‖grazingQuadratureVector ((E side).coefficients t)‖ * Real.sqrt C ≤ off

/-- The arm and its actual site at one prediction. Every row retains the
sample and the pricing data from its registered constructor. -/
structure PilotChosenGridArm (w : Field x) (L : ℝ) (A : PilotChosenSchedule D κ N t₀ C)
    (B : PilotChosenBands N C d d' separation (fun i => κ i * frequency N i) M)
    (disk : Fin 5) (ε : ℝ) (i : Fin 6) (prediction : P.box) where
  arm : Arm w L
  launch : Space3 × Space3
  site : PilotSite w
  start_eq : arm.start = A.start i
  stop_eq : arm.stop = A.stop i
  window : Window P disk N C (κ i * frequency N i) ε pilotChosenPulse D i arm
    prediction launch site (B.bands i)
  sample_eq : arm.sample = pilotRegisterSample
  weights_eq : ∀ j : Fin arm.P, arm.weights j = pilotRegisterSample ((j.val : ℝ) / arm.P) /
    Real.sqrt (∑ k : Fin arm.P, pilotRegisterSample ((k.val : ℝ) / arm.P)^2)
  rimOffset : i.val < 2 → stationRimOffset arm pilotChosenPulse_train (D.offset i)
  grazingSmooth : 2 ≤ i.val → ∀ j, ContDiff ℝ 1 (arm.H j)
  grazingOffset : pilotSiteOffset site C (D.offset i)

variable (A : PilotChosenSchedule D κ N t₀ C)
  (B : PilotChosenBands N C d d' separation (fun i => κ i * frequency N i) M)
  (disk : Fin 5)

local notation "K" => fun i : Fin 6 => κ i * frequency N i

/-- At a rim grid point the registered switch uses the chosen pulse and
the scheduled dates. The remaining inputs are the stationary geometric site. -/
theorem exists_pilotChosenRimGridArm (hL : 0 < L) (i : Fin 6) (hi : i.val < 2)
    (prediction : P.box) (launch : Space3 × Space3) (f : TT) (y p : Space3)
    {satBound : ℝ} (hSat : ∀ s, |D.saturation s| ≤ satBound)
    (hOffset : ∀ j, satBound * |pilotChosenPulse_train.weight j| ≤ D.offset i)
    (hflat : flat (f,0) (f,0) = 1) (hTensor : tensorSite f ⊆ Metric.ball y (C/N))
    (hy : ‖y‖ < b) (hDepth : b - ‖y‖ ≤ C/N)
    (hDir : StationPlacement.direction y ∈ (P.disks disk).region)
    (hp : ‖p‖ = K i) (htan : ⟪y,p⟫_ℝ = 0)
    (hFreq : frequencyTail ε (pairedCarriers p (K i/4)) (pilotChosenRimAxis c i (K i) f))
    (hAngular : angularTail H ε (B.bands i) (pilotChosenRimAxis c i (K i) f))
    (hFits :
      let G := P.D prediction.val
      let τ := pilotChosenRimDuration D N i (K i)
      StationPlacement.fits G G.domain (Ioc 0 G.rim) (P.disks disk) (C*b/N)
        (tsupport (fun t => pilotChosenPulse ((t-A.start i)/τ)/τ)) (fun _ => tensorSite f)) :
    ∃ row : PilotChosenGridArm w L A B disk ε i prediction,
      row.launch = launch ∧ row.site = .rim f y p := by
  obtain ⟨a, haStart, haStop, hWin, _, hLiteral, hSample, hWeights, _, _⟩ :=
    exists_pilotChosenRimWindow (w := w) hL B D i hi disk prediction launch f y p
      (A.start i) ε pilotChosenPulse_shape pilotChosenPulse_train hSat hOffset (A.rimFactor _)
      hflat hTensor hy hDepth hDir hp htan hFreq hAngular hFits
  exact ⟨⟨a, launch, .rim f y p, haStart, haStop.trans (A.rimStop i hi).symm, hWin,
    hSample, hWeights, fun _ => hLiteral, fun h => False.elim (by omega), trivial⟩, rfl, rfl⟩

/-- At a grazing grid point, the same two input banks become the installed
site with the canonical number cuts. Dates and support gaps are furnished
by the schedule. -/
theorem exists_pilotChosenGrazingGridArm (hL : 0 < L) (i : Fin 6) (hi : 2 ≤ i.val)
    (prediction : P.box) (y p : ℝ → Space3) (E : Bool → BumpFrame w)
    (hRay : ray (P.D prediction.val).g 0 (A.stop i) y p)
    (hDepth : b - ‖y 0‖ = D.depth/N)
    (hNorm : ‖p 0‖ = K i) (hInward : ⟪y 0,p 0⟫_ℝ < 0)
    (hSine : 1-(⟪y 0,p 0⟫_ℝ/(‖y 0‖*K i))^2 = D.grazingSine^2/N)
    (hDisk : ∃ η > (0:ℝ), ∀ t ∈ Icc (A.start i) (A.stop i),
      K i/C ≤ ‖p t‖ ∧ ‖p t‖ ≤ C*K i ∧
      Metric.ball (StationPlacement.direction (y t)) η ⊆ (P.disks disk).region)
    (hSize : ∀ side, 0 < (E side).n ∧ ((E side).n : ℝ) ≤ C*(N:ℝ)^(3/4:ℝ))
    (hFrame : ∀ side j, (E side).frame.q j = dilate L ((E side).q (K i) j) ∧
      (E side).frame.p j = dilate L ((E side).p (K i) j))
    (hTails : ∀ side j,
      let G := P.D prediction.val
      let date := pilotChosenGrazingDate t₀ i side
      tensorSite ((E side).tensor j) ⊆ Metric.ball (y date) (C/N) ∧
      frequencyTail ε (pairedCarriers (p date) (C*K i/N)) ((E side).q (K i) j) ∧
      frequencyTail ε (pairedCarriers (p date) (C*K i/N)) ((E side).p (K i) j) ∧
      angularTail H ε (B.bands i) ((E side).q (K i) j) ∧
      angularTail H ε (B.bands i) ((E side).p (K i) j) ∧
      StationPlacement.fits G G.domain (Ioc 0 G.rim) (P.disks disk) (C*b/N)
        (bumpDates (D.endBump N i) date) (fun _ => tensorSite ((E side).tensor j)))
    (coefficients : (side : Bool) → ℝ → Fin (E side).n → Bool → ℝ)
    (hMatch : ∀ side t, t ∈ bumpDates (D.endBump N i) (pilotChosenGrazingDate t₀ i side) →
      (E side).coefficients t = coefficients side t)
    (hRegular : ∀ side t, t ∈ bumpDates (D.endBump N i) (pilotChosenGrazingDate t₀ i side) →
      ContDiffAt ℝ 1 (coefficients side) t)
    (hOffset : ∀ side t, t ∈ bumpDates (D.endBump N i) (pilotChosenGrazingDate t₀ i side) →
      2 * ‖grazingQuadratureVector ((E side).coefficients t)‖ * Real.sqrt C ≤ D.offset i) :
    let F := fun side => pilotEndpointNumberCut (E side) (C * levels N i (K i))
    ∃ row : PilotChosenGridArm w L A B disk ε i prediction,
      row.launch = (y 0,p 0) ∧
      row.site = .grazing y p (D.endBump N i) (pilotChosenGrazingDate t₀ i) F := by
  dsimp only
  obtain ⟨a, haStart, haStop, hWin, _, hSmooth, hSample, hWeights⟩ :=
    exists_pilotChosenGrazingWindow hL A.constant_pos B D i hi disk prediction y p
      (A.start i) (A.stop i) ε pilotChosenPulse E (pilotChosenGrazingDate t₀ i)
      (A.dateGap i hi) (A.dateInside i hi) (A.bumpInside i hi) (A.bumpApart i hi)
      (A.width i) hRay hDepth A.depth hNorm hInward hSine A.sine hDisk hSize hFrame hTails
      coefficients hMatch hRegular hOffset
  exact ⟨⟨a, (y 0,p 0), _, haStart, haStop, hWin, hSample, hWeights,
    fun h => False.elim (by omega), fun _ => hSmooth, hOffset⟩, rfl, rfl⟩

end QG.Scalar.Measurements.Stations
