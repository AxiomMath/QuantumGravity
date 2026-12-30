import QG.Scalar.BlackHoles.Records.Release.ReleasedTrainLawRepresentative
import QG.Scalar.BlackHoles.Records.Release.ReleasedTrainNativeAmplitude

/-! Measurable representatives through canonical optical analysis and the
radial lift of the transmitted working wave. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology FourierTransform InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.ScalarModel.Null QG.ScalarModel.RecordTape
open QG.Boson QG.Canonical.OldPrompt QG.Canonical.ReleasedColumn
open QG.Canonical.BH.Driven QG.Canonical.TrainTransfer
open QG.Witness QG.Recognition

namespace QG.Scalar.Records

open private angularWave scale scale_quasi from QG.Canonical.BlackHoles.OpticalFourier
open private releaseValid_mass_pos from QG.Scalar.BlackHoles.Records.Release.ReleasedWorkingAge
open private MeasuredModes from QG.Scalar.BlackHoles.Records.Release.ReleasedTrainMeasuredComparison

theorem releaseOpticalAnalysis_exists_jointRepresentative {Z : Type*} [MeasurableSpace Z]
    {f : Z → Wave} (hf : Measurable (Function.uncurry f)) (hf₂ : ∀ z, MemLp (f z) 2 volume) :
    ∃ g : Z → Wave, Measurable (Function.uncurry g) ∧
      ∀ z, g z =ᵐ[volume] QG.Canonical.OpticalFourier.analysis (f z) := by
  let W := ↥(Lp ℂ 2 (volume : Measure ℝ))
  let : MeasurableSpace W := borel W
  let : BorelSpace W := ⟨rfl⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : SecondCountableTopology W := Lp.SecondCountableTopology
  let A (z : Z) : W := (Lp.fourierTransformₗᵢ ℝ ℂ).symm ((hf₂ z).toLp (f z))
  have hA : Measurable A := (Lp.fourierTransformₗᵢ ℝ ℂ).symm.continuous.measurable.comp
    (releaseKernel_measurable_toLp hf hf₂)
  obtain ⟨a, ha, he⟩ := releaseKernel_exists_jointRepresentative hA
  refine ⟨fun z k => (Real.sqrt scale)⁻¹ • a z (k / scale), ?_, fun z => ?_⟩
  · exact (ha.comp (measurable_fst.prodMk (measurable_snd.div_const scale))).const_smul
      (Real.sqrt scale)⁻¹
  · rw [QG.Canonical.OpticalFourier.analysis, dite_eq_left (hf₂ z)]
    filter_upwards [scale_quasi.ae (he z)] with k hk
    exact congrArg ((Real.sqrt scale)⁻¹ • ·) hk

private theorem release_radial_ae {p : ℝ → Prop} (h : ∀ᵐ k ∂(volume : Measure ℝ), p k) :
    ∀ᵐ k ∂(volume : Measure Space3), p ‖k‖ := by
  let μ : Measure Space3 := volume
  have hPositive : ∀ᵐ k : Ioi (0 : ℝ) ∂(volume : Measure ℝ).comap Subtype.val, p k :=
    (ae_restrict_iff_subtype measurableSet_Ioi).mp (ae_restrict_of_ae h)
  have hRad : ∀ᵐ k : Ioi (0 : ℝ) ∂Measure.volumeIoiPow (Module.finrank ℝ Space3 - 1), p k :=
    (withDensity_absolutelyContinuous _ _).ae_le hPositive
  have hProd := (Measure.quasiMeasurePreserving_snd (μ := μ.toSphere)).ae hRad
  have hSphere := μ.measurePreserving_homeomorphUnitSphereProd.quasiMeasurePreserving.ae hProd
  have hRest : ∀ᵐ k ∂μ.restrict ({0} : Set Space3)ᶜ, p ‖k‖ :=
    (ae_restrict_iff_subtype (measurableSet_singleton (0 : Space3)).compl).mpr
      (hSphere.mono fun k hk => by simpa only [homeomorphUnitSphereProd_apply_snd_coe] using hk)
  rwa [restrict_compl_singleton] at hRest

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System field f J F}
variable {R : ℝ} (I : QG.Canonical.BH.Inputs B) (hR : 0 < R)

def releaseOpticalTransmitted (z : releaseWorkingChart B R) : Wave :=
  let l := (redatedReleaseLabel R z.1).1
  let pulse := (Real.sqrt (M l * BH.total l * prompt l)) • QG.Canonical.BH.Front.pulse I.profile l z.1.1.2.2
  fun t => (QG.Canonical.Aperture.optics (I.released.optical l z.2.1)
    (z.1.2.1 / M l) (QG.Canonical.OpticalFourier.synthesis pulse) t).1

include hR in
theorem releaseOpticalTransmitted_memLp (z : releaseWorkingChart B R) :
    MemLp (releaseOpticalTransmitted I z) 2 volume := by
  let l := (redatedReleaseLabel R z.1).1
  let G := (I.released.row R hR l z.2.1 z.1.1.2.2).flight
  have hWorking := (mem_releaseWorkingAges_iff (loadTime R) z.1).mp z.2.2.1
  exact (G.opticalDomain z.1.2.1 hWorking _ (QG.Canonical.OpticalFourier.synthesis_memLp
    ((I.released.promptSquare l z.2.1 z.1.1.2.2).const_smul _))).1

private def releaseRadialAmplitude (g : releaseWorkingChart B R → Wave)
    (z : releaseWorkingChart B R) : Amp :=
  let l := (redatedReleaseLabel R z.1).1
  atJoin c R l (radialMode (c := c) B.H (M l) monopole
    (frequencyCut {k | QG.Canonical.Aperture.chartBand l k} (g z)))

private theorem releaseRadialAmplitude_measurable (g : releaseWorkingChart B R → Wave)
    (hg : Measurable (Function.uncurry g)) (a : Component) :
    Measurable (fun p : releaseWorkingChart B R × Space3 => releaseRadialAmplitude g p.1 p.2 a) := by
  let P := releaseWorkingChart B R × Space3
  let z : P → ReleaseIndex := fun p => p.1.1
  let j : P → ℕ := fun p => (z p).1.1.1
  let m : P → ℝ := fun p => M (z p).1.1
  let K : P → Space3 := fun p => length c (m p) • p.2
  have hz : Measurable z := measurable_subtype_coe.comp measurable_fst
  have hj : Measurable j := (measurable_of_countable (fun q : ℕ => q)).comp
    (measurable_fst.comp (measurable_fst.comp (measurable_fst.comp hz)))
  have hm : Measurable m := by
    apply (show Measurable (fun q : ReleaseIndex => M q.1.1) from by unfold M BH.total prompt; fun_prop).comp hz
  have hL : Measurable (fun p => length c (m p)) := hm.mul_const c.length
  have hK : Measurable K := hL.smul measurable_snd
  have hRj : Measurable (fun p => r (j p)) := (measurable_of_countable r).comp hj
  have hBand : MeasurableSet {p : P | r (j p) * (‖K p‖ / m p) ∈ plateau (r (j p)) 16} := by
    let q : P → ℝ := fun p => r (j p) * (‖K p‖ / m p)
    have hq : Measurable q := hRj.mul (hK.norm.div hm)
    exact (measurableSet_le ((measurable_of_countable (fun j : ℕ => (growth (r j)) ^ (-(16 : ℤ)))).comp hj) hq).inter
      (measurableSet_le hq ((measurable_of_countable (fun j : ℕ => (growth (r j)) ^ (16 : ℕ))).comp hj))
  have hWave : Measurable (fun p : P => g p.1 ‖K p‖) := hg.comp (measurable_fst.prodMk hK.norm)
  have hMask : Measurable (fun p : P => (frequencyCut
      {k | QG.Canonical.Aperture.chartBand (redatedReleaseLabel R (z p)).1 k} (g p.1)) ‖K p‖) := by
    convert hWave.indicator hBand using 1
    funext p
    rfl
  let W (n : Space3) : ℝ := angularFiber B.H monopole n a
  have hW : Measurable W := measurable_of_continuousOn_compl_singleton 0
    (QG.Scalar.Evaporation.angularFiber_continuousOn B.H monopole a)
  have hAng : Measurable (fun p : P => (W (‖K p‖⁻¹ • K p) : ℂ)) :=
    (hW.comp (hK.norm.inv.smul hK)).complex_ofReal
  have hAngle : Measurable (fun p : P => -(⟪(z p).2.2, c.length • p.2⟫_ℝ +
      (z p).2.1 * frequency c p.2)) := by
    have hCentre : Measurable (fun p : P => (z p).2.2) := measurable_snd.comp (measurable_snd.comp hz)
    have hAge : Measurable (fun p : P => (z p).2.1) := measurable_fst.comp (measurable_snd.comp hz)
    have hFreq : Measurable (fun p : P => frequency c p.2) := measurable_snd.norm.const_mul c.length
    exact ((hCentre.inner (measurable_snd.const_smul c.length)).add (hAge.mul hFreq)).neg
  have hPhase : Measurable (fun p : P => cis (-(⟪(z p).2.2,c.length • p.2⟫_ℝ +
      (z p).2.1 * frequency c p.2))) := by
    apply (show Continuous cis from by unfold cis; fun_prop).measurable.comp hAngle
  have hAge (z : releaseWorkingChart B R) : joinAge R (redatedReleaseLabel R z.1).1 = z.1.2.1 := by
    simp [joinRedatedFine, joinAge, ScalarModel.BH.shift, atAge]
  simp_rw [releaseRadialAmplitude, atJoin_phase, hAge, radialMode, dilate, mode]
  exact hPhase.mul ((hL.pow_const _).complex_ofReal.mul
    ((hMask.mul hAng).div hK.norm.complex_ofReal))

private theorem releaseTravelling_eq_radial (z : releaseWorkingChart B R) :
    travelling I R hR (redatedReleaseLabel R z.1) z.2.1 =
      releaseRadialAmplitude (fun z => QG.Canonical.OpticalFourier.analysis (releaseOpticalTransmitted I z)) z := by
  have hAge : joinAge R (redatedReleaseLabel R z.1).1 = z.1.2.1 := by
    simp [joinRedatedFine, joinAge, ScalarModel.BH.shift, atAge]
  have hWorking := (mem_releaseWorkingAges_iff (loadTime R) z.1).mp z.2.2.1
  rw [travelling_on I R hR z.2.1 (hAge.symm ▸ hWorking)]
  dsimp only
  rw [hAge]
  let l : Tag := (redatedReleaseLabel R z.1).1
  have hl : QG.Canonical.BH.valid B.clock.s l := z.2.1
  let G := (I.released.row R hR l hl z.1.1.2.2).flight
  let pulse := (Real.sqrt (M l * BH.total l * prompt l)) •
    QG.Canonical.BH.Front.pulse I.profile l z.1.1.2.2
  change atJoin c R l (armMode (c := c) B.H monopole l
    (promptWaves (I.released.optical l hl) G.travelBand z.1.2.1 pulse) 0) = _
  rw [G.chart]
  rfl

private theorem releaseRadialAmplitude_congr {g h : releaseWorkingChart B R → Wave}
    (z : releaseWorkingChart B R) (he : g z =ᵐ[volume] h z) :
    releaseRadialAmplitude g z =ᵐ[volume] releaseRadialAmplitude h z := by
  let l := (redatedReleaseLabel R z.1).1
  have hL : 0 < length c (M l) :=
    mul_pos (releaseValid_mass_pos z.2.1) (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum))
  have hScale := Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne'
  filter_upwards [hScale.ae (release_radial_ae he)] with k hk
  funext a
  simp only [releaseRadialAmplitude, atJoin_phase, radialMode, dilate, mode]
  have hEq : frequencyCut {k | QG.Canonical.Aperture.chartBand l k} (g z) ‖length c (M l) • k‖ =
      frequencyCut {k | QG.Canonical.Aperture.chartBand l k} (h z) ‖length c (M l) • k‖ := by
    by_cases hB : QG.Canonical.Aperture.chartBand l ‖length c (M l) • k‖ <;> simp [frequencyCut, hB, hk]
  rw [hEq]

/-- A jointly Borel representative of the actual transmitted time wave
supplies the momentum L² measurability, with no independent matching
condition on the travelling amplitude. -/
theorem releaseWorkingAmplitude_measurable_of_optical_transmitted
    {T : releaseWorkingChart B R → Wave} (hT : Measurable (Function.uncurry T))
    (hRep : ∀ z, T z =ᵐ[volume] releaseOpticalTransmitted I z) :
    @Measurable ReleaseIndex RealFrameAmbient _ (borel _) (fun z => ampLp (releaseWorkingAmplitude I hR z)) := by
  have hT₂ (z : releaseWorkingChart B R) : MemLp (T z) 2 volume :=
    (releaseOpticalTransmitted_memLp I hR z).ae_eq (hRep z).symm
  obtain ⟨g, hg, he⟩ := releaseOpticalAnalysis_exists_jointRepresentative hT hT₂
  have hWave (z : releaseWorkingChart B R) : g z =ᵐ[volume]
      QG.Canonical.OpticalFourier.analysis (releaseOpticalTransmitted I z) := by
    have hCongr := MemLp.toLp_congr (hT₂ z) (releaseOpticalTransmitted_memLp I hR z) (hRep z)
    rw [QG.Canonical.OpticalFourier.analysis, dite_eq_left (releaseOpticalTransmitted_memLp I hR z)]
    simpa only [QG.Canonical.OpticalFourier.analysis, dite_eq_left (hT₂ z), hCongr] using he z
  have hEq (z : releaseWorkingChart B R) : releaseRadialAmplitude g z =ᵐ[volume]
      releaseWorkingAmplitude I hR z := by
    rw [releaseWorkingAmplitude, dite_eq_left z.2, releaseTravelling_eq_radial I hR z]
    exact releaseRadialAmplitude_congr z (hWave z)
  have hVal (z : releaseWorkingChart B R) : Amplitude (releaseRadialAmplitude g z) := by
    have hNative := releaseWorkingAmplitude_valid I hR z
    refine ⟨fun i => (hNative.1 i).ae_eq ((hEq z).mono fun k hk => congrFun hk.symm i), ?_⟩
    filter_upwards [hNative.2, hEq z] with k hk he using he.symm ▸ hk
  let : MeasurableSpace RealFrameAmbient := borel (RealFrameAmbient : Type)
  have hA : Measurable (fun z : releaseWorkingChart B R => ampLp (releaseWorkingAmplitude I hR z)) := by
    convert releaseAmp_measurable_ampLp hVal (releaseRadialAmplitude_measurable g hg) using 1
    funext z
    exact ampLp_congr (releaseWorkingAmplitude_valid I hR z) (hVal z) (hEq z).symm
  apply measurable_of_restrict_of_restrict_compl measurableSet_releaseWorkingChart hA
  let outside := ↥((releaseWorkingChart B R)ᶜ : Set ReleaseIndex)
  have hOutside : (fun z : outside => ampLp (releaseWorkingAmplitude I hR z)) =
      fun _ => (0 : RealFrameAmbient) := by
    funext z
    rw [releaseWorkingAmplitude, dite_eq_right z.2, ampLp_zero]
  change Measurable (fun z : outside => ampLp (releaseWorkingAmplitude I hR z))
  rw [hOutside]
  exact measurable_const

open QG.Oscillator

variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M₀ : Body.Assignment f p} {A₀ : QG.Canonical.BH.Occupation B}
variable {h : R ≥ A₀.first} {ε C δ : ℝ} {Q : Plan M₀ A₀ i h d ε C δ} {s : Q.Settings}

/-- The installed capped read converges once the actual transmitted
optical time wave has a jointly Borel fibrewise representative. -/
theorem releasedCappedRemoval_trainPrefix_measurable_of_optical_transmitted
    (V : Run Q s) (U : Unitary (Register (MeasuredModes (Q := Q))) (Register (MeasuredModes (Q := Q))))
    (S₀ : Op (Register (MeasuredModes (Q := Q))))
    (v : x.H.E) (m : ℕ) (hTransfer : I.released.transfers R hR (loadTime R) v m)
    (Γ : Shear c) (β : WhiteBasis) (reset : Reset x Q.oldTrain.wave) (L : Iso x.H reset.carrier)
    {T : releaseWorkingChart B R → Wave} (hT : Measurable (Function.uncurry T))
    (hRep : ∀ z, T z =ᵐ[volume] releaseOpticalTransmitted I z) :
    ReleasedArrivalSchwartzComparison V U S₀ I hR v Γ (releaseInstalledSectors x) β reset L
      (releaseWorkingAmplitude I hR) := by
  let : MeasurableSpace RealFrameAmbient := borel (RealFrameAmbient : Type)
  let : BorelSpace RealFrameAmbient := ⟨rfl⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : SecondCountableTopology RealFrameAmbient := Lp.SecondCountableTopology
  exact releasedCappedRemoval_trainPrefix_measurable_arrival V U S₀ I hR v m hTransfer
    Γ (releaseInstalledSectors x) β reset L _ (releaseWorkingAmplitude_valid I hR)
      (releaseWorkingAmplitude_measurable_of_optical_transmitted I hR hT hRep).aestronglyMeasurable

end QG.Scalar.Records
