import QG.Scalar.BlackHoles.Records.Release.ReleasedOpticalTravelInstalled
import QG.Scalar.BlackHoles.Records.Release.ReleasedArrivalComparison
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureEvolution
import QG.Scalar.BlackHoles.Barriers.Apertures.IncidentReturnCoordinates
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedTransfer

/-! The analytic and physical estimates for the original installed release. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.ScalarModel.Null QG.ScalarModel.RecordTape
open QG.Boson QG.Oscillator QG.Witness QG.Recognition
open QG.Canonical.Aperture (Family massRange)
open QG.Canonical.OldPrompt QG.Canonical.BH.Driven QG.Canonical.TrainTransfer
open QG.Canonical.ReleasedColumn QG.Canonical.IncidentCalibration
open QG.Scalar.Barriers

namespace QG.Scalar.Records

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System field f J F}

private abbrev releaseMeasure (I : QG.Canonical.BH.Inputs B) (R : ℝ) :
    Measure ReleaseIndex := (I.released.placement R).labelMeasure.prod volume

/-- One threshold for the design family works on every admitted dyad
and mass of the original schedule once its floor is above the threshold. -/
theorem aperture_rate_ready_at_schedule_floor (E : Family F) :
    ∃ n : ℕ, ∀ s : Schedule, n ≤ s.floor → ∀ j ≥ s.floor, ∀ e ∈ massRange j,
      statRate (E.design e) ∈ Ioo (0 : ℝ) 0.0001 ∧
      discrepancy (E.design e) (0.0001 * statRate (E.design e)) := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp (aperture_rate_ready E)
  exact ⟨n, fun _ hs j hj => hn j (hs.trans hj)⟩

/-- The installed release field preserves square integrability of the
literal admitted input on its original label, age and centre law. -/
theorem arrivalReleasedSection_memLp_of_incidentInput (I : QG.Canonical.BH.Inputs B)
    {R : ℝ} (hR : 0 < R) (t : ℝ) (v : x.H.E)
    (hInput : MemLp (incidentTransferInput I R t v) 2 (releaseMeasure I R)) :
    MemLp (arrivalReleasedSection I R hR t v) 2 (releaseMeasure I R) :=
  (I.released.releasedField R hR t true).apply_memLp hInput

open TerminalDecoder in
/-- The return chart supplies the admitted input's square integrability
from the moving vacuum corner on the original measure. -/
theorem incidentTransferInput_memLp_of_diagonal_vacuumCorner
    {I : QG.Canonical.BH.Inputs B} {T : TerminalDecoder I} {R t : ℝ}
    (C : T.ReturnChart R t) (v : x.H.E)
    (hMeasure : ∀ j,
      (I.released.placement R).labelMeasure = (I.released.placement (r j)).labelMeasure)
    (hCorner : ∀ᵐ z ∂releaseMeasure I R, z ∈ incidentReturnAdmission B t →
      let l := labelAt t z
      let w := QG.Canonical.BH.analysed B.clock B.Y.Z l.1 (BH.total l) l.2.2.1 (I.released.line R t v l.1) z.2.1
      I.released.spatial.split.right.pull (QG.ScalarModel.outer x.o x.o)
        (I.released.spatial.full l.1 (BH.total l) l.2.2.1 w (z.1, z.2.2)) =
      I.released.spatial.split.pair
        (I.released.spatial.read l.1 (BH.total l) l.2.2.1 (I.read.vac w) (z.1, z.2.2)) x.o) :
    MemLp (incidentTransferInput I R t v) 2 (releaseMeasure I R) := by
  obtain ⟨hInput, _⟩ :=
    incidentReturn_projection C v (incidentReturnAgreement_of_diagonal_vacuumCorner C v hMeasure hCorner)
  exact hInput

variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M₀ : Body.Assignment f p} {A₀ : QG.Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A₀.first} {ε C δ : ℝ} {Q : Plan M₀ A₀ i h d ε C δ}
variable {s : Q.Settings}

private abbrev MeasuredModes := ↥(joinOnlyPart Q)

/-- The full native train comparison needs only square integrability of
the installed arrival and measurability of the actual right Weyl amplitude. -/
theorem releasedCappedRemoval_trainPrefix_measurable_of_memLp
    (V : Run Q s)
    (U : Unitary (Register (MeasuredModes (Q := Q))) (Register (MeasuredModes (Q := Q))))
    (S₀ : Op (Register (MeasuredModes (Q := Q)))) (I : QG.Canonical.BH.Inputs B)
    (hR : 0 < R) (v : x.H.E)
    (hActual : MemLp (arrivalReleasedSection I R hR (loadTime R) v) 2 (releaseMeasure I R))
    (Γ : Shear c) (S : Sectors x.H) (β : WhiteBasis)
    (reset : Reset x Q.oldTrain.wave) (L : Iso x.H reset.carrier)
    (a : ReleaseIndex → Amp) (ha : ∀ z, Amplitude (a z))
    (hAmp : AEStronglyMeasurable (fun z => ampLp (a z)) (releaseMeasure I R)) :
    ReleasedArrivalSchwartzComparison V U S₀ I hR v Γ S β reset L a := by
  unfold ReleasedArrivalSchwartzComparison
  intro μ P actual bare
  obtain ⟨g, hg, hChart, hError, hm, hLimit⟩ :=
    releasedTrain_measurable_weyl_comparison μ P S a ha hAmp actual hActual
  refine ⟨hActual, g, hg, hChart, hError, ?_⟩
  intro model
  refine ⟨hm, hLimit, ?_⟩
  intro N error
  have hBound n : error n ≤ (‖S₀‖ ^ 2 * V.oldReceipt.cap) *
      ‖(hm n).toLp (model n) - hActual.toLp actual‖ ^ 2 :=
    releasedCappedRemoval_trainPrefix_difference_le V U S₀ I Γ S β reset L (N n)
      actual hActual (model n) (hm n)
  have hDiff : Tendsto (fun n => (hm n).toLp (model n) - hActual.toLp actual) atTop (𝓝 0) := by
    simpa only [sub_self] using hLimit.sub (tendsto_const_nhds (x := hActual.toLp actual))
  have hPrice : Tendsto (fun n => (‖S₀‖ ^ 2 * V.oldReceipt.cap) *
      ‖(hm n).toLp (model n) - hActual.toLp actual‖ ^ 2) atTop (𝓝 0) := by
    simpa using (hDiff.norm.pow 2).const_mul (‖S₀‖ ^ 2 * (V.oldReceipt.cap : ℝ))
  exact ⟨hBound, squeeze_zero (fun n => Finset.sum_nonneg fun _ _ => sq_nonneg _) hBound hPrice⟩

/-- The design-family threshold depends only on the original design
family. At an adequate original schedule floor the installed windows
and the square-integrable literal incident input give the full native
Schwartz comparison with its original prefix-uniform capped bound. -/
theorem releasedCappedRemoval_trainPrefix_of_installed_incidentInput
    (I : QG.Canonical.BH.Inputs B)
    (hFloor : (aperture_rate_ready_at_schedule_floor B.designs).choose ≤ B.clock.s.floor)
    (V : Run Q s)
    (U : Unitary (Register (MeasuredModes (Q := Q))) (Register (MeasuredModes (Q := Q))))
    (S₀ : Op (Register (MeasuredModes (Q := Q)))) (hR : 0 < R) (v : x.H.E)
    (Γ : Shear c) (β : WhiteBasis) (reset : Reset x Q.oldTrain.wave) (L : Iso x.H reset.carrier)
    (hWindows : ∀ l (hl : QG.Canonical.BH.valid B.clock.s l),
      (I.released.optical l hl).shut = apertureShut l ∧
      (I.released.optical l hl).stage = apertureStage l ∧
      (I.released.optical l hl).η = apertureStep 1 2)
    (hInput : MemLp (incidentTransferInput I R (loadTime R) v) 2 (releaseMeasure I R)) :
    ReleasedArrivalSchwartzComparison V U S₀ I hR v Γ (releaseInstalledSectors x) β reset L
      (releaseWorkingAmplitude I hR) := by
  have hReady := (aperture_rate_ready_at_schedule_floor B.designs).choose_spec B.clock.s hFloor
  let : MeasurableSpace RealFrameAmbient := borel (RealFrameAmbient : Type)
  let : BorelSpace RealFrameAmbient := ⟨rfl⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : SecondCountableTopology RealFrameAmbient := Lp.SecondCountableTopology
  exact releasedCappedRemoval_trainPrefix_measurable_of_memLp V U S₀ I hR v
    (arrivalReleasedSection_memLp_of_incidentInput I hR (loadTime R) v hInput)
    Γ (releaseInstalledSectors x) β reset L _ (releaseWorkingAmplitude_valid I hR)
    (releaseWorkingAmplitude_measurable_of_installed_explicit I hR
      hReady hWindows).aestronglyMeasurable

/-- The four paid terms in the original stopped-output test, with the
target the whole installed transform of the admitted input. -/
def InstalledReleaseBudget (I : QG.Canonical.BH.Inputs B) {R : ℝ}
    (hR : 0 < R) (t : ℝ) (v : x.H.E) (m : ℕ)
    (hInput : MemLp (incidentTransferInput I R t v) 2 (releaseMeasure I R)) : Prop :=
  let P := I.released.placement R
  let stopped := f.stopped.symm v
  let p := P.output.read (P.working stopped)
  let target := I.released.whole R hR t true (hInput.toLp (incidentTransferInput I R t v))
  let μ := P.labelMeasure.prod (volume : Measure (ℝ × ℝ × Space3))
  (∫⁻ z in incidentGoodSet, ENNReal.ofReal (‖p z - target z‖ ^ 2) ∂μ) +
    (∫⁻ z in incidentGoodSetᶜ, ENNReal.ofReal (‖p z‖ ^ 2) ∂μ) +
    (∫⁻ z in incidentGoodSetᶜ, ENNReal.ofReal (‖target z‖ ^ 2) ∂μ) +
    ENNReal.ofReal (‖stopped - P.working stopped‖ ^ 2) ≤ ENNReal.ofReal ((R ^ m)⁻¹)

/-- Once the admitted input is square-integrable, the physical transfer
certificate is equivalent to its original four-term budget. -/
theorem installedTransfers_iff_budget (I : QG.Canonical.BH.Inputs B)
    (hR : 0 < R) (t : ℝ) (v : x.H.E) (m : ℕ)
    (hInput : MemLp (incidentTransferInput I R t v) 2 (releaseMeasure I R)) :
    I.released.transfers R hR t v m ↔ InstalledReleaseBudget I hR t v m hInput :=
  ⟨transfer_budget_of_incidentInput R hR t v m hInput,
    transfers_of_incidentInput I R hR t v m hInput⟩

/-- The occupied basis tests alone give the certificate at the original
load time for every coherent unit-ball letter. -/
theorem arrival_releasedTransfers_eventually_of_columns (I : QG.Canonical.BH.Inputs B)
    (A : QG.Canonical.BH.Occupation B) (hColumns : QG.Scalar.Binding.OccupiedReleaseColumns I A)
    (i : Bool) (m : ℕ) :
    ∀ᶠ R in atTop, ∀ h : R ≥ A.first, ∀ v : Letters.E, ‖v‖ ≤ 1 →
      I.released.transfers R ((zero_lt_one.trans A.floor).trans_le h)
        (loadTime R) (arrival A i R h v) m := by
  have hTests := hColumns i (2 * (m + 2)) 1 (by norm_num)
  filter_upwards [hTests, B.Y.active 1 (by norm_num), eventually_ge_atTop (2 : ℝ)] with R ht ha hLarge
  intro h v hv
  have hOne : 1 ≤ R := (by norm_num : (1 : ℝ) ≤ 2).trans hLarge
  have hstart : QG.Canonical.BH.startTime B R ≤ R ^ (2 : ℕ) := by
    exact (le_abs_self _).trans (by
      simpa only [QG.Canonical.BH.startTime, id_eq, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
        using ha)
  have hload : QG.Canonical.BH.startTime B R ≤ loadTime R :=
    hstart.trans ((pow_le_pow_right₀ hOne (by decide : (2 : ℕ) ≤ 3)).trans
      (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hOne) _) (by norm_num : (1 : ℝ) ≤ 120)))
  obtain ⟨⟨L⟩, hT⟩ := ht h (loadTime R)
    ⟨hload, mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (zero_le_one.trans hOne) _)⟩
  exact L.transfers_of_columns ((zero_lt_one.trans A.floor).trans_le h) hLarge m hT v hv

/-- On the original placement law the compact-transfer target equals
the whole Fourier transform of the literal admitted input. -/
theorem transfer_target_eq_whole_incidentInput (I : QG.Canonical.BH.Inputs B)
    (hR : 0 < R) (t : ℝ) (v : x.H.E) (m : ℕ)
    (hInput : MemLp (incidentTransferInput I R t v) 2 (releaseMeasure I R))
    (hTransfer : I.released.transfers R hR t v m) :
    (Classical.choose_spec hTransfer).1.toLp (Classical.choose hTransfer) =
      I.released.whole R hR t true (hInput.toLp (incidentTransferInput I R t v)) := by
  obtain ⟨hActual, hTarget⟩ := transfer_target_eq_releasedSection I R hR t v m hTransfer
  rw [hTarget]
  apply congrArg (I.released.fourier R true)
  apply Lp.ext
  exact hActual.coeFn_toLp.trans
    ((I.released.releasedField R hR t true).lift_section hInput).symm

/-- The original physical capped read is compared directly with the
whole installed target. The four-term budget is the physical input to
the weighted square bound. -/
theorem receiptCappedRemoval_weighted_of_installed_budget (V : Run Q s)
    (U : Unitary (Register (MeasuredModes (Q := Q))) (Register (MeasuredModes (Q := Q))))
    (S : Op (Register (MeasuredModes (Q := Q)))) (I : QG.Canonical.BH.Inputs B)
    (hR : 0 < R) (m : ℕ) (v : Letters.E)
    (hInput : MemLp (incidentTransferInput I R (loadTime R) (arrival A₀ i R h v)) 2 (releaseMeasure I R))
    (hBudget : InstalledReleaseBudget I hR (loadTime R) (arrival A₀ i R h v) m hInput) :
    let P := I.released.placement R
    let read := QG.Scalar.Binding.coefficientIso P.output
    let input := incidentTransferInput I R (loadTime R) (arrival A₀ i R h v)
    let target := I.released.whole R hR (loadTime R) true (hInput.toLp input)
    (∑ a, ‖S (joinRemovalFrom V U (receiptCappedPhysicalArrivalDigits V (arrival A₀ i R h v)) a -
        receiptCappedRemovalFromTests V U (fun k j =>
          ⟪read (f.stopped.symm (receiptCappedRemovedModeTest V U k j)), target⟫_ℂ) a)‖ ^ 2) ≤
      (‖S‖ ^ 2 * V.oldReceipt.cap) * (3 * (R ^ m)⁻¹) := by
  dsimp only
  let hTransfer := (installedTransfers_iff_budget I hR (loadTime R) (arrival A₀ i R h v) m hInput).2 hBudget
  have hTarget := transfer_target_eq_whole_incidentInput I hR (loadTime R)
    (arrival A₀ i R h v) m hInput hTransfer
  have hRead := receiptCappedRemoval_weighted_of_canonicalRelease V U S I hR m v hTransfer
  dsimp only [releasedArrivalTarget] at hRead
  rw [← hTarget]
  exact hRead

end QG.Scalar.Records
