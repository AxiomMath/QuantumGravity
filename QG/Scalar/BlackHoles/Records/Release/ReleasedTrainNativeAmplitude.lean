import QG.Scalar.BlackHoles.Records.Release.ReleasedTrainLawLp

/-! The exact redated travelling amplitude on the measurable working
chart, extended by zero away from the chart. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.ScalarModel.Null QG.ScalarModel.RecordTape
open QG.Boson QG.Oscillator QG.Witness QG.Recognition
open QG.Canonical.OldPrompt QG.Canonical.ReleasedColumn QG.Canonical.BH.Driven
open QG.Canonical.TrainTransfer

namespace QG.Scalar.Records

open private releaseValid_mass_pos from QG.Scalar.BlackHoles.Records.Release.ReleasedWorkingAge
open private MeasuredModes nativeReleaseMeasure from QG.Scalar.BlackHoles.Records.Release.ReleasedTrainMeasuredComparison

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System field f J F}
variable {R : ℝ}

abbrev redatedReleaseLabel (R : ℝ) (z : ReleaseIndex) := joinRedatedFine z.1 R z.2.1 z.2.2

/-- In physical frequency, the band test depends only on the dyadic label.
The proof of equivalence uses the actual positive mass. -/
def releaseScheduledBand (R : ℝ) (j : ℕ) : Prop :=
  ∀ k : ℝ, r j * k ∈ plateau (r j) 16 → outerBand R k

theorem releaseScheduledBand_iff (I : QG.Canonical.BH.Inputs B) (hR : 0 < R)
    (z : ReleaseIndex) (hl : QG.Canonical.BH.valid B.clock.s (redatedReleaseLabel R z).1) :
    releaseScheduledBand R z.1.1.1 ↔
      (I.released.row R hR (redatedReleaseLabel R z).1 hl z.1.2.2).flight.travelBand ⊆
        {k | outerBand R (k / M (redatedReleaseLabel R z).1)} := by
  let l := (redatedReleaseLabel R z).1
  have hm : 0 < M l := releaseValid_mass_pos hl
  rw [(I.released.row R hR l hl z.1.2.2).flight.chart]
  constructor
  · intro h k hk
    exact h (k / M l) hk
  · intro h k hk
    have hq : M l * k / M l = k := mul_div_cancel_left₀ k hm.ne'
    have hIn : QG.Canonical.Aperture.chartBand l (M l * k) := by
      change r l.1 * (M l * k / M l) ∈ plateau (r l.1) 16
      rw [hq]
      exact hk
    exact hq ▸ h hIn

/-- The part of the original release law where the redated travelling
factorization and its scheduled band apply. -/
def releaseWorkingChart (B : QG.Canonical.BH.System field f J F) (R : ℝ) : Set ReleaseIndex :=
  {z | QG.Canonical.BH.valid B.clock.s (redatedReleaseLabel R z).1 ∧
    z ∈ releaseWorkingAges ∧ releaseScheduledBand R z.1.1.1}

theorem measurableSet_releaseWorkingChart : MeasurableSet (releaseWorkingChart B R) := by
  have hj : Measurable (fun z : ReleaseIndex => z.1.1.1) :=
    measurable_fst.comp (measurable_fst.comp measurable_fst)
  have hm : Measurable (fun z : ReleaseIndex => BH.total z.1.1) := by unfold BH.total; fun_prop
  have hf : Measurable (fun z : ReleaseIndex => z.1.1.2.2.1) := by fun_prop
  have hMassRange : MeasurableSet {z : ReleaseIndex | BH.total z.1.1 ∈ QG.Canonical.Aperture.massRange z.1.1.1} := by
    unfold QG.Canonical.Aperture.massRange
    exact (measurableSet_le (measurable_const.mul ((measurable_of_countable r).comp hj)) hm).inter
      (measurableSet_le hm (measurable_const.mul ((measurable_of_countable r).comp hj)))
  exact (((measurableSet_le measurable_const hj).inter
    (hMassRange.inter (hf measurableSet_Icc))).inter
      (measurableSet_releaseWorkingAges.inter (hj (({j | releaseScheduledBand R j} : Set ℕ).to_countable.measurableSet))))

def releaseWorkingAmplitude (I : QG.Canonical.BH.Inputs B) (hR : 0 < R) (z : ReleaseIndex) : Amp :=
  if hz : z ∈ releaseWorkingChart B R then travelling I R hR (redatedReleaseLabel R z) hz.1 else 0

theorem releaseWorkingAmplitude_eq (I : QG.Canonical.BH.Inputs B) (hR : 0 < R) (z : ReleaseIndex)
    (hl : QG.Canonical.BH.valid B.clock.s (redatedReleaseLabel R z).1) (hu : z ∈ releaseWorkingAges)
    (hband : (I.released.row R hR (redatedReleaseLabel R z).1 hl z.1.2.2).flight.travelBand ⊆
      {k | outerBand R (k / M (redatedReleaseLabel R z).1)}) :
    releaseWorkingAmplitude I hR z = travelling I R hR (redatedReleaseLabel R z) hl := by
  rw [releaseWorkingAmplitude, dite_eq_left (show z ∈ releaseWorkingChart B R from
    ⟨hl, hu, (releaseScheduledBand_iff I hR z hl).mpr hband⟩)]

theorem releaseWorkingAmplitude_valid (I : QG.Canonical.BH.Inputs B) (hR : 0 < R) (z : ReleaseIndex) :
    Amplitude (releaseWorkingAmplitude I hR z) := by
  by_cases hz : z ∈ releaseWorkingChart B R
  · rw [releaseWorkingAmplitude, dite_eq_left hz]
    let q' := redatedReleaseLabel R z
    have hAge : joinAge R q'.1 = z.2.1 := by
      simp [q', joinRedatedFine, joinAge, ScalarModel.BH.shift, atAge]
    apply releasedTravelling_valid I hR q' hz.1
    · rw [hAge]
      exact (mem_releaseWorkingAges_iff (loadTime R) z).mp hz.2.1
    · exact (releaseScheduledBand_iff I hR z hz.1).mp hz.2.2
  · simpa only [releaseWorkingAmplitude, dite_eq_right hz] using zero_amplitude

/-- Exact representatives on the measurable working chart can be extended
to the full original release law. Borel measurability of the raw components
on the chart is enough, and requires no premise about amplitude agreement. -/
theorem releaseWorkingAmplitude_measurable_ampLp (I : QG.Canonical.BH.Inputs B) (hR : 0 < R)
    (hComp : ∀ i, Measurable (fun p : releaseWorkingChart B R × Space3 =>
      travelling I R hR (redatedReleaseLabel R p.1.1) p.1.2.1 p.2 i)) :
    @Measurable ReleaseIndex RealFrameAmbient _ (borel _) (fun z => ampLp (releaseWorkingAmplitude I hR z)) := by
  apply releaseAmp_measurable_ampLp (releaseWorkingAmplitude_valid I hR)
  intro i
  let chart : Set (ReleaseIndex × Space3) := Prod.fst ⁻¹' releaseWorkingChart B R
  have hChart : MeasurableSet chart := measurable_fst measurableSet_releaseWorkingChart
  have hm : Measurable (fun p : chart => ((⟨p.1.1, p.2⟩ : releaseWorkingChart B R), p.1.2)) :=
    ((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
      (measurable_snd.comp measurable_subtype_coe)
  let z : (chartᶜ : Set (ReleaseIndex × Space3)) → ℂ := fun _ => 0
  have hz : Measurable z := measurable_const
  convert ((hComp i).comp hm).dite (s := chart) hz hChart using 1
  funext p
  by_cases hp : p ∈ chart
  · simp [releaseWorkingAmplitude, show p.1 ∈ releaseWorkingChart B R from hp, hp]
  · simp [releaseWorkingAmplitude, show p.1 ∉ releaseWorkingChart B R from hp, hp, z]

/-- The sector coordinates already carried by the installed Fock space. -/
def releaseInstalledSectors (x : Realized c) : Sectors x.H :=
  ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩

theorem releaseInstalledSectors_expVec (x : Realized c) {a : Amp} (ha : Amplitude a) :
    x.F.expVec a = (releaseInstalledSectors x).expVec a :=
  (releaseInstalledSectors x).ext fun n =>
    (x.F.exponential a ha n).trans ((releaseInstalledSectors x).exponential ha n).symm

/-- The installed ordinary Weyl law identifies the displacement on all
vectors. Agreement of the other Fock structure fields is unnecessary. -/
theorem releaseInstalledSectors_displacement (x : Realized c) {a : Amp} (ha : Amplitude a) :
    x.F.D a = (releaseInstalledSectors x).displacement a := by
  let S := releaseInstalledSectors x
  apply unitaryOnTotal S.total
  rintro ⟨g, hg⟩
  change x.F.D a (S.expVec g) = S.displacement a (S.expVec g)
  rw [S.ordinary ha hg, ← releaseInstalledSectors_expVec x hg,
    x.F.ordinary a g ha hg, releaseInstalledSectors_expVec x (amplitude_add ha hg)]
  rfl

/-- The approximation uses the exact redated right Weyl on every valid
working row in the scheduled band. -/
theorem releaseWorkingAmplitude_rightWeyl (I : QG.Canonical.BH.Inputs B) (hR : 0 < R) (z : ReleaseIndex)
    (hl : QG.Canonical.BH.valid B.clock.s (redatedReleaseLabel R z).1) (hu : z ∈ releaseWorkingAges)
    (hband : (I.released.row R hR (redatedReleaseLabel R z).1 hl z.1.2.2).flight.travelBand ⊆
      {k | outerBand R (k / M (redatedReleaseLabel R z).1)}) (w : x.H.E) :
    releasedRightWeyl (I.released.placement R).residual (releaseInstalledSectors x)
        (releaseWorkingAmplitude I hR z) w =
      (I.released.placement R).residual.right.pull
        (unitaryOp (x.F.D (travelling I R hR (redatedReleaseLabel R z) hl))) w := by
  rw [releasedRightWeyl_apply, ← releaseInstalledSectors_displacement x (releaseWorkingAmplitude_valid I hR z),
    releaseWorkingAmplitude_eq I hR z hl hu hband]

variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M₀ : Body.Assignment f p} {A₀ : QG.Canonical.BH.Occupation B}
variable {h : R ≥ A₀.first} {ε C δ : ℝ} {Q : Plan M₀ A₀ i h d ε C δ} {s : Q.Settings}

theorem releasedCappedRemoval_trainPrefix_measurable_installedAmplitude
    (V : Run Q s) (U : Unitary (Register (MeasuredModes (Q := Q))) (Register (MeasuredModes (Q := Q))))
    (S₀ : Op (Register (MeasuredModes (Q := Q)))) (I : QG.Canonical.BH.Inputs B)
    (hR : 0 < R) (v : x.H.E) (m : ℕ) (hTransfer : I.released.transfers R hR (loadTime R) v m)
    (Γ : Shear c) (β : WhiteBasis)
    (reset : Reset x Q.oldTrain.wave) (L : Iso x.H reset.carrier)
    (hComp : ∀ i, Measurable (fun p : releaseWorkingChart B R × Space3 =>
      travelling I R hR (redatedReleaseLabel R p.1.1) p.1.2.1 p.2 i)) :
    ReleasedArrivalSchwartzComparison V U S₀ I hR v Γ (releaseInstalledSectors x) β reset L
      (releaseWorkingAmplitude I hR) := by
  let : MeasurableSpace RealFrameAmbient := borel (RealFrameAmbient : Type)
  let : BorelSpace RealFrameAmbient := ⟨rfl⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : SecondCountableTopology RealFrameAmbient := Lp.SecondCountableTopology
  exact releasedCappedRemoval_trainPrefix_measurable_arrival V U S₀ I hR v m hTransfer
    Γ (releaseInstalledSectors x) β reset L _ (releaseWorkingAmplitude_valid I hR)
      (releaseWorkingAmplitude_measurable_ampLp I hR hComp).aestronglyMeasurable

end QG.Scalar.Records
