import QG.Scalar.BlackHoles.Records.Release.ReleasedVacuumAnchor
import QG.Scalar.BlackHoles.Records.Release.ReleasedOpticalTravelInstalled

/-! Use the existing recoil and physical flight at the redated working age
when the explicitly chosen windows agree with the installed windows. -/

noncomputable section

open MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.ScalarModel.Null
open QG.Boson QG.Oscillator QG.Witness QG.Recognition
open QG.Canonical.ReleasedColumn QG.Canonical.BH.Driven QG.Canonical.OldPrompt
open QG.Canonical.Aperture (Optics massRange)
open QG.Canonical.TrainTransfer
open QG.Scalar.Barriers

namespace QG.Scalar.Records

open private MeasuredModes from QG.Scalar.BlackHoles.Records.Release.ReleasedTrainMeasuredComparison

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System field f J F}
variable {R : ℝ} (I : QG.Canonical.BH.Inputs B) (hR : 0 < R)

abbrev InstalledWindowEquations
    (optical : ∀ l, QG.Canonical.BH.valid B.clock.s l → Optics B.travel l) : Prop :=
  ∀ l hl, (optical l hl).shut = apertureShut l ∧
    (optical l hl).stage = apertureStage l ∧ (optical l hl).η = apertureStep 1 2

variable (optical : ∀ l, QG.Canonical.BH.valid B.clock.s l → Optics B.travel l)
variable (hInstalled : InstalledWindowEquations I.released.optical)
variable (hExplicit : InstalledWindowEquations optical)

/-- The explicit optics can index the same physical row whenever the
installed family supplies the three window equations. -/
def releasedRow_atExplicitWindows {l : Tag} (hl : QG.Canonical.BH.valid B.clock.s l)
    (readout : Front.Readout) :=
  releasedRow_onEqualOptics (I.released.row R hR l hl readout)
    (releasedOptics_eq_of_windows
      ((hInstalled l hl).1.trans (hExplicit l hl).1.symm)
      ((hInstalled l hl).2.1.trans (hExplicit l hl).2.1.symm)
      ((hInstalled l hl).2.2.trans (hExplicit l hl).2.2.symm))

/-- The retained phase and free modulator act on the same full Hilbert column. -/
theorem releasedRow_atExplicitWindows_modulated {l : Tag} (hl : QG.Canonical.BH.valid B.clock.s l)
    (readout : Front.Readout) :
    (releasedRow_atExplicitWindows I hR optical hInstalled hExplicit hl readout).modulated =
      (I.released.row R hR l hl readout).modulated :=
  (releasedRow_onEqualOptics_data _ _).2.2.2

/-- The native recoil window and the Fourier kernel use the same free vacuum
column at every real age. The only restriction on the scalar envelope is
the original Lebesgue L² condition of `Recoil.fourier`. -/
theorem releasedRow_atExplicitWindows_launch {l : Tag} (hl : QG.Canonical.BH.valid B.clock.s l)
    (readout : Front.Readout) (p : ℝ → ℂ) (hp : MemLp p 2 volume) (a D : ℝ) :
    let recoil := I.rows R hR l hl readout
    let row := releasedRow_atExplicitWindows I hR optical hInstalled hExplicit hl readout
    recoil.launch p a D = hardTransform recoil.g (fun u => p u • row.modulated u x.o) a D := by
  intro recoil row
  rw [recoil.fourier p hp]
  congr 1
  funext u
  rw [row.vacuumModulated]

/-- Apply the retyped row to the positive arrival at its measured age.
The chart keeps the original selection, success, and clock gates. -/
def releaseArrival_atExplicitWindows (v : x.H.E) (z : ReleaseIndex) : x.H.E :=
  if hz : z ∈ releaseWorkingChart B R then
    let l := (redatedReleaseLabel R z).1
    let P := I.released.placement R
    if 3 * Δ B.clock.s l.1 < clockSpeed B.clock.s l.1 * z.2.1 ∧ selected l ∧ z.1.2.1 = true then
      let entered := QG.Canonical.BH.analysed B.clock B.Y.Z l.1 (total l) l.2.2.1
        (I.released.line R (loadTime R) v l.1) z.2.1
      let residual := I.released.spatial.read l.1 (total l) l.2.2.1 (I.read.vac entered) (z.1,z.2.2)
      let row := releasedRow_atExplicitWindows I hR optical hInstalled hExplicit hz.1 z.1.2.2
      (P.travel l.1).regroup (P.residual.pair residual
        (row.modulated z.2.1 (I.released.incident.raw z.2.2 x.o)))
    else 0
  else 0

/-- Pointwise equality on the original age and centre space, with zero
extension away from the measurable working chart. -/
theorem releaseArrival_atExplicitWindows_eq (v : x.H.E) :
    releaseArrival_atExplicitWindows I hR optical hInstalled hExplicit v =
      (releaseWorkingChart B R).indicator (arrivalReleasedSection I R hR (loadTime R) v) := by
  funext z
  rcases z with ⟨q,u,X⟩
  let z : ReleaseIndex := (q,u,X)
  by_cases hz : z ∈ releaseWorkingChart B R
  · rw [releaseArrival_atExplicitWindows, dite_eq_left hz, indicator_of_mem hz]
    dsimp only [Prod.fst, Prod.snd]
    by_cases hg : 3 * Δ B.clock.s (redatedReleaseLabel R (q,u,X)).1.1 <
        clockSpeed B.clock.s (redatedReleaseLabel R (q,u,X)).1.1 * u ∧
        selected (redatedReleaseLabel R (q,u,X)).1 ∧ q.2.1 = true
    · rw [ite_eq_left hg, releasedRow_atExplicitWindows_modulated]
      exact (arrivalReleasedSection_on_admission I hR (loadTime R) v q u X hz.1
        hg.1 hg.2.1 hg.2.2).symm
    · rw [ite_eq_right hg]
      unfold arrivalReleasedSection incidentTransferInput
      dsimp only [z, Prod.fst, Prod.snd]
      have hGate : ¬ (QG.Canonical.BH.valid B.clock.s (atAge q (loadTime R) u X) ∧
          3 * Δ B.clock.s (atAge q (loadTime R) u X).1 <
          clockSpeed B.clock.s (atAge q (loadTime R) u X).1 * u ∧
          selected (atAge q (loadTime R) u X) ∧ q.2.1 = true) := fun h => hg h.2
      rw [ite_eq_right hGate, map_zero]
  · rw [releaseArrival_atExplicitWindows, dite_eq_right hz, indicator_of_notMem hz]

/-- Squared-column mass agrees as a measure on the native label, age and
centre coordinates. Every measurable restriction or pushforward then has
the same measure. -/
theorem releaseArrival_atExplicitWindows_measure (v : x.H.E) :
    ((I.released.placement R).labelMeasure.prod volume : Measure ReleaseIndex).withDensity
      (fun z => ENNReal.ofReal (‖releaseArrival_atExplicitWindows I hR optical hInstalled hExplicit v z‖ ^ 2)) =
    (((I.released.placement R).labelMeasure.prod volume : Measure ReleaseIndex).withDensity
      (fun z => ENNReal.ofReal (‖arrivalReleasedSection I R hR (loadTime R) v z‖ ^ 2))).restrict
        (releaseWorkingChart B R) := by
  rw [releaseArrival_atExplicitWindows_eq, restrict_withDensity measurableSet_releaseWorkingChart,
    ← withDensity_indicator measurableSet_releaseWorkingChart]
  congr 1
  funext z
  by_cases hz : z ∈ releaseWorkingChart B R
  · simp [hz]
  · simp [hz]

variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M₀ : Body.Assignment f p} {A₀ : QG.Canonical.BH.Occupation B}
variable {h : R ≥ A₀.first} {ε C δ : ℝ} {Q : Plan M₀ A₀ i h d ε C δ} {s : Q.Settings}

/-- The exact capped coefficient uses the installed adjoint Fourier kernel
on the same native measure. This equality includes its occupation multiplier. -/
theorem releaseArrival_atExplicitWindows_capped (V : Run Q s)
    (U : Unitary (Register (MeasuredModes (Q := Q))) (Register (MeasuredModes (Q := Q))))
    (v : x.H.E) (m : ℕ) (hTransfer : I.released.transfers R hR (loadTime R) v m)
    (a : JoinOldRemovalIndex V) (j : MeasuredModes (Q := Q)) :
    let g := releaseArrival_atExplicitWindows I hR optical hInstalled hExplicit v
    let μ : Measure ReleaseIndex := (I.released.placement R).labelMeasure.prod volume
    ∃ hg : MemLp g 2 μ,
      (U.symm (releasedCappedRemoval V U I (I.released.fourier R true (hg.toLp g)) a)).ofLp j =
        (Real.sqrt ((a.2.2.2.val j : ℝ) + 1) : ℂ) *
          ∫ z in releaseWorkingChart B R,
            ⟪releasedCappedKernel V U I a j z, arrivalReleasedSection I R hR (loadTime R) v z⟫_ℂ ∂μ := by
  dsimp only
  rw [releaseArrival_atExplicitWindows_eq]
  obtain ⟨hg, _⟩ := transfer_target_eq_releasedSection I R hR (loadTime R) v m hTransfer
  have hcut := hg.indicator (measurableSet_releaseWorkingChart (B := B) (R := R)).nullMeasurableSet
  refine ⟨hcut, (releasedCappedRemoval_section_entry V U I hcut a j).trans ?_⟩
  congr 1
  rw [← integral_indicator measurableSet_releaseWorkingChart]
  congr 1
  funext z
  by_cases hz : z ∈ releaseWorkingChart B R
  · simp [hz]
  · simp [hz]

/-- The explicit installed windows supply the measurable optical inputs
to the original finite-train score comparison on the full release law. -/
theorem releasedCappedRemoval_trainPrefix_measurable_of_installed_windows
    (V : Run Q s)
    (U : Unitary (Register (MeasuredModes (Q := Q))) (Register (MeasuredModes (Q := Q))))
    (S₀ : Op (Register (MeasuredModes (Q := Q))))
    (v : x.H.E) (m : ℕ) (hTransfer : I.released.transfers R hR (loadTime R) v m)
    (Γ : Shear c) (β : WhiteBasis) (reset : Reset x Q.oldTrain.wave) (L : Iso x.H reset.carrier)
    (hReady : ∀ j ≥ B.clock.s.floor, ∀ e ∈ massRange j,
      statRate (B.designs.design e) ∈ Ioo (0 : ℝ) 0.0001 ∧
      discrepancy (B.designs.design e) (0.0001 * statRate (B.designs.design e)))
    (hWindows : InstalledWindowEquations I.released.optical) :
    ReleasedArrivalSchwartzComparison V U S₀ I hR v Γ (releaseInstalledSectors x) β reset L
      (releaseWorkingAmplitude I hR) := by
  obtain ⟨hCoord, hAttenuation⟩ :=
    releaseOpticalCoefficients_measurable_of_installed_explicit (R := R) I hReady hWindows
  exact releasedCappedRemoval_trainPrefix_measurable_of_optical_coordinates I V U S₀ hR v m
    hTransfer Γ β reset L hCoord hAttenuation

end QG.Scalar.Records
