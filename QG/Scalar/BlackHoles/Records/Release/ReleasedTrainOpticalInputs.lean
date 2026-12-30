import QG.Scalar.BlackHoles.Records.Release.ReleasedTrainOpticalLaw
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The finite installed prompt profiles supply their own joint measurability.
The remaining optical inputs are the transmitted coordinate and attenuation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology FourierTransform
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.ScalarModel.Null QG.ScalarModel.RecordTape
open QG.Canonical.OldPrompt QG.Canonical.ReleasedColumn

namespace QG.Scalar.Records

open private angularWave scale scale_quasi from QG.Canonical.BlackHoles.OpticalFourier
open private MeasuredModes from QG.Scalar.BlackHoles.Records.Release.ReleasedTrainMeasuredComparison

private theorem measurable_finiteWave_operation {Z : Type*} [MeasurableSpace Z]
    {g : Z → Wave} (hg : ∀ k, Measurable fun z => g z k) (hfin : (range g).Finite)
    (F : Wave → Wave) (hF : ∀ w, Measurable (F w)) :
    Measurable (fun p : Z × ℝ => F (g p.1) p.2) := by
  let : Finite (range g) := hfin.to_subtype
  let : MeasurableSpace (range g) := ⊤
  let : MeasurableSingletonClass (range g) := ⟨fun _ => trivial⟩
  let G (z : Z) : range g := ⟨g z, mem_range_self z⟩
  have hG : Measurable G := by
    apply measurable_to_countable'
    intro w
    have hSep (v : range g) : ∃ k : ℝ, v.1 k = w.1 k → v = w := by
      by_cases h : v = w
      · exact ⟨0, fun _ => h⟩
      · have hne : v.1 ≠ w.1 := fun he => h (Subtype.ext he)
        obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
        exact ⟨k, fun he => (hk he).elim⟩
    let k (v : range g) := (hSep v).choose
    have he : G ⁻¹' {w} = ⋂ v : range g, {z | g z (k v) = w.1 (k v)} := by
      ext z
      simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_ofPred_eq]
      constructor
      · intro he v
        exact congrArg (fun u : range g => u.1 (k v)) he
      · intro he
        exact (hSep (G z)).choose_spec (he (G z))
    rw [he]
    exact MeasurableSet.iInter fun v => measurableSet_eq_fun (hg (k v)) measurable_const
  have hEval : Measurable (fun p : range g × ℝ => F p.1.1 p.2) :=
    measurable_from_prod_countable_right fun w => hF w.1
  exact hEval.comp ((hG.comp measurable_fst).prodMk measurable_snd)

private theorem synthesis_measurable (w : Wave) :
    Measurable (QG.Canonical.OpticalFourier.synthesis w) := by
  rw [QG.Canonical.OpticalFourier.synthesis]
  split
  · exact ((Lp.stronglyMeasurable _).measurable.comp (measurable_id.div_const scale)).const_smul
      (Real.sqrt scale)⁻¹
  · exact measurable_const

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System field f J F}
variable {R : ℝ} (I : QG.Canonical.BH.Inputs B)

set_option maxHeartbeats 1000000 in
/-- The synthesis of the installed unweighted prompt is jointly Borel. -/
theorem releaseOpticalPromptSynthesis_measurable :
    Measurable (fun p : releaseWorkingChart B R × ℝ =>
      QG.Canonical.OpticalFourier.synthesis
        (QG.Canonical.BH.Front.pulse I.profile (redatedReleaseLabel R p.1.1).1 p.1.1.1.2.2) p.2) := by
  let E := ℝ × ScalarModel.BH.Front.Readout
  have hEval (j : ℕ) : Measurable (fun p : E × ℝ =>
      QG.Canonical.OpticalFourier.synthesis (I.profile.pick j p.1.1 p.1.2) p.2) :=
    measurable_finiteWave_operation (I.profile.measurable j)
      (by
        convert I.profile.finite j using 1
        ext w
        change (∃ p : E, I.profile.pick j p.1 p.2 = w) ↔ (∃ u z, w = I.profile.pick j u z)
        constructor
        · rintro ⟨⟨u, z⟩, hw⟩
          exact ⟨u, z, hw.symm⟩
        · rintro ⟨u, z, hw⟩
          exact ⟨(u, z), hw.symm⟩)
      _ synthesis_measurable
  have he : Measurable (fun p : ℕ × (E × ℝ) =>
      QG.Canonical.OpticalFourier.synthesis (I.profile.pick p.1 p.2.1.1 p.2.1.2) p.2.2) :=
    measurable_from_prod_countable_right hEval
  let Z := releaseWorkingChart B R × ℝ
  let z : Z → ReleaseIndex := fun p => p.1.1
  let j : Z → ℕ := fun p => (z p).1.1.1
  have hz : Measurable z := measurable_subtype_coe.comp measurable_fst
  have hj : Measurable j := measurable_fst.comp (measurable_fst.comp (measurable_fst.comp hz))
  have hm : Measurable (fun p => M (z p).1.1) :=
    (show Measurable (fun q : ReleaseIndex => M q.1.1) from by unfold M BH.total prompt; fun_prop).comp hz
  have hr : Measurable (fun p => r (j p)) := (measurable_of_countable r).comp hj
  have hRead : Measurable (fun p => (z p).1.2.2) := measurable_snd.comp (measurable_snd.comp
    (measurable_fst.comp hz))
  have hRescale : Measurable (fun p : Z => (Real.sqrt 2 / r (j p)) • (z p).1.2.2) :=
    (measurable_const.div hr).smul hRead
  have hArgs := (hm.div hr).prodMk hRescale
  exact he.comp (hj.prodMk (hArgs.prodMk measurable_snd))

private theorem synthesis_const_smul_ae (a : ℝ) {g : Wave} (hg : MemLp g 2 volume) :
    QG.Canonical.OpticalFourier.synthesis (a • g) =ᵐ[volume]
      a • QG.Canonical.OpticalFourier.synthesis g := by
  rw [QG.Canonical.OpticalFourier.synthesis, dite_eq_left (hg.const_smul a),
    QG.Canonical.OpticalFourier.synthesis, dite_eq_left hg, MemLp.toLp_const_smul]
  let A := Lp.fourierTransformₗᵢ ℝ ℂ
  change angularWave (A (a • hg.toLp g)) =ᵐ[volume] a • angularWave (A (hg.toLp g))
  rw [LinearMapClass.map_smul_of_tower A a]
  filter_upwards [scale_quasi.ae (Lp.coeFn_smul a (A (hg.toLp g)))] with t ht
  change (Real.sqrt scale)⁻¹ • (a • A (hg.toLp g)) (t / scale) =
    a • ((Real.sqrt scale)⁻¹ • A (hg.toLp g) (t / scale))
  rw [ht, Pi.smul_apply]
  exact smul_comm (Real.sqrt scale)⁻¹ a _

private theorem optics_transmitted_congr {s : Schedule} {E : QG.Canonical.Aperture.Family F}
    {b : QG.Canonical.Aperture.Travel E s} {l : Tag}
    (y : QG.Canonical.Aperture.Optics b l) {u : ℝ} (hLoss : QG.Canonical.Aperture.lossless y)
    (hu : workingAge l u) (hDomain : opticalSquare y u) {g h : Wave}
    (hg : MemLp g 2 volume) (hh : MemLp h 2 volume) (he : g =ᵐ[volume] h) :
    (fun t => (QG.Canonical.Aperture.optics y (u / M l) g t).1) =ᵐ[volume]
      (fun t => (QG.Canonical.Aperture.optics y (u / M l) h t).1) := by
  let f := g - h
  have hf : MemLp f 2 volume := hg.sub hh
  obtain ⟨h₁, h₂⟩ := hDomain f hf
  have hZero : (∫ t, ‖f t‖ ^ 2) = 0 := by
    calc
      (∫ t, ‖f t‖ ^ 2) = ∫ _ : ℝ, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards [he] with t ht
        simp [f, ht]
      _ = 0 := integral_zero _ _
  have hNonneg (t : ℝ) : 0 ≤ ‖(QG.Canonical.Aperture.optics y (u / M l) f t).1‖ ^ 2 +
      ‖(QG.Canonical.Aperture.optics y (u / M l) f t).2‖ ^ 2 := by positivity
  have hInt := (integral_eq_zero_iff_of_nonneg hNonneg
    ((h₁.integrable_norm_pow (by decide : 2 ≠ 0)).add
      (h₂.integrable_norm_pow (by decide : 2 ≠ 0)))).mp (((hLoss _ hu).2 f hf).trans hZero)
  filter_upwards [hInt] with t ht
  change ‖(QG.Canonical.Aperture.optics y (u / M l) f t).1‖ ^ 2 +
    ‖(QG.Canonical.Aperture.optics y (u / M l) f t).2‖ ^ 2 = 0 at ht
  have hFst : (QG.Canonical.Aperture.optics y (u / M l) f t).1 = 0 := by
    apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖(QG.Canonical.Aperture.optics y (u / M l) f t).2‖]
  apply sub_eq_zero.mp
  simpa only [QG.Canonical.Aperture.optics, f, Pi.sub_apply, smul_sub] using hFst

private theorem measurable_deriv_of_sections {Z : Type*} [MeasurableSpace Z] {g : Z → ℝ → ℝ}
    (hg : Measurable g.uncurry) (hd : ∀ z, Differentiable ℝ (g z)) :
    Measurable (fun p : Z × ℝ => deriv (g p.1) p.2) := by
  let δ (n : ℕ) : ℝ := 1 / (n + 1)
  have hδ : Tendsto δ atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall fun n => show δ n ≠ 0 by dsimp [δ]; positivity
  refine measurable_of_tendsto_metrizable
    (f := fun n (p : Z × ℝ) => (δ n)⁻¹ • (g p.1 (p.2 + δ n) - g p.1 p.2)) ?_ ?_
  · intro n
    exact ((hg.comp (measurable_fst.prodMk (measurable_snd.add_const (δ n)))).sub hg).const_smul (δ n)⁻¹
  · exact tendsto_pi_nhds.mpr fun p => ((hd p.1 p.2).hasDerivAt.tendsto_slope_zero).comp hδ

/-- The literal optical time coordinate at the redated working label. -/
def releaseOpticalCoordinate (z : releaseWorkingChart B R) : ℝ → ℝ :=
  let l := (redatedReleaseLabel R z.1).1
  (I.released.optical l z.2.1).coordinate (z.1.2.1 / M l)

/-- The cosine multiplier for the transmitted arm, before the coordinate Jacobian. -/
def releaseOpticalAttenuation (z : releaseWorkingChart B R) (t : ℝ) : ℝ :=
  let l := (redatedReleaseLabel R z.1).1
  let y := I.released.optical l z.2.1
  let U := z.1.2.1 / M l
  Real.cos (y.stage (U - t) * Real.arctan
    (y.η (U / (M l) ^ (3 / 2 : ℝ)) * Real.sqrt (QG.Canonical.Aperture.lossRate B.travel l U t)))

set_option maxHeartbeats 1600000 in
/-- The original finite profile supplies the prompt. A jointly Borel coordinate
and attenuation give a jointly Borel representative of the actual transmitted wave. -/
theorem releaseOpticalTransmitted_exists_jointRepresentative (hR : 0 < R)
    (hCoord : Measurable (Function.uncurry (releaseOpticalCoordinate (R := R) I)))
    (hLoss : Measurable (Function.uncurry (releaseOpticalAttenuation (R := R) I))) :
    ∃ T : releaseWorkingChart B R → Wave, Measurable T.uncurry ∧
      ∀ z, T z =ᵐ[volume] releaseOpticalTransmitted I z := by
  let l (z : releaseWorkingChart B R) := (redatedReleaseLabel R z.1).1
  let a (z : releaseWorkingChart B R) := Real.sqrt (M (l z) * BH.total (l z) * prompt (l z))
  let g (z : releaseWorkingChart B R) := QG.Canonical.BH.Front.pulse I.profile (l z) z.1.1.2.2
  let t₀ := releaseOpticalCoordinate (R := R) I
  let C := releaseOpticalAttenuation (R := R) I
  have hWork (z : releaseWorkingChart B R) : workingAge (l z) z.1.2.1 :=
    (mem_releaseWorkingAges_iff (loadTime R) z.1).mp z.2.2.1
  have hDeriv (z : releaseWorkingChart B R) : Differentiable ℝ (t₀ z) :=
    fun t => differentiableAt_of_deriv_ne_zero
      (((I.released.lossless (l z) z.2.1) _ (hWork z)).1 t).ne'
  let T (z : releaseWorkingChart B R) (t : ℝ) := C z t • Real.sqrt (deriv (t₀ z) t) •
    (a z • QG.Canonical.OpticalFourier.synthesis (g z) (t₀ z t))
  refine ⟨T, ?_, fun z => ?_⟩
  · have hA : Measurable a := by
      apply (show Measurable (fun q : ReleaseIndex =>
        Real.sqrt (M q.1.1 * BH.total q.1.1 * prompt q.1.1)) from by unfold M BH.total prompt; fun_prop).comp
      exact measurable_subtype_coe
    have hPulse := (releaseOpticalPromptSynthesis_measurable (R := R) I).comp
      (measurable_fst.prodMk hCoord)
    exact hLoss.smul ((measurable_deriv_of_sections hCoord hDeriv).sqrt.smul
      ((hA.comp measurable_fst).smul hPulse))
  · let y := I.released.optical (l z) z.2.1
    let w₁ := a z • QG.Canonical.OpticalFourier.synthesis (g z)
    let w₂ := QG.Canonical.OpticalFourier.synthesis (a z • g z)
    have hg : MemLp (g z) 2 volume := I.released.promptSquare (l z) z.2.1 z.1.1.2.2
    have h₁ : MemLp w₁ 2 volume := (QG.Canonical.OpticalFourier.synthesis_memLp hg).const_smul (a z)
    have h₂ : MemLp w₂ 2 volume := QG.Canonical.OpticalFourier.synthesis_memLp (hg.const_smul (a z))
    have hw : w₁ =ᵐ[volume] w₂ := (synthesis_const_smul_ae (a z) hg).symm
    have hDomain : opticalSquare y z.1.2.1 :=
      (I.released.row R hR (l z) z.2.1 z.1.1.2.2).flight.opticalDomain _ (hWork z)
    have hEq := optics_transmitted_congr y (I.released.lossless (l z) z.2.1) (hWork z) hDomain h₁ h₂ hw
    exact hEq

open QG.Boson QG.Oscillator QG.Witness QG.Recognition QG.Canonical.TrainTransfer
open QG.Canonical.BH.Driven

/-- Borel measurability of the exact redated momentum L² class from the
coordinate and attenuation of the installed optics. -/
theorem releaseWorkingAmplitude_measurable_of_optical_coordinates (hR : 0 < R)
    (hCoord : Measurable (Function.uncurry (releaseOpticalCoordinate (R := R) I)))
    (hLoss : Measurable (Function.uncurry (releaseOpticalAttenuation (R := R) I))) :
    @Measurable ReleaseIndex RealFrameAmbient _ (borel _) (fun z => ampLp (releaseWorkingAmplitude I hR z)) := by
  obtain ⟨_, hT, hRep⟩ := releaseOpticalTransmitted_exists_jointRepresentative I hR hCoord hLoss
  exact releaseWorkingAmplitude_measurable_of_optical_transmitted I hR hT hRep

variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M₀ : Body.Assignment f p} {A₀ : QG.Canonical.BH.Occupation B}
variable {h : R ≥ A₀.first} {ε C δ : ℝ} {Q : Plan M₀ A₀ i h d ε C δ} {s : Q.Settings}

/-- The full capped comparison from Borel measurability of the two installed
optical coefficient functions on the valid working chart. -/
theorem releasedCappedRemoval_trainPrefix_measurable_of_optical_coordinates
    (V : Run Q s) (U : Unitary (Register (MeasuredModes (Q := Q))) (Register (MeasuredModes (Q := Q))))
    (S₀ : Op (Register (MeasuredModes (Q := Q))))
    (hR : 0 < R) (v : x.H.E) (m : ℕ) (hTransfer : I.released.transfers R hR (loadTime R) v m)
    (Γ : Shear c) (β : WhiteBasis) (reset : Reset x Q.oldTrain.wave) (L : Iso x.H reset.carrier)
    (hCoord : Measurable (Function.uncurry (releaseOpticalCoordinate (R := R) I)))
    (hLoss : Measurable (Function.uncurry (releaseOpticalAttenuation (R := R) I))) :
    ReleasedArrivalSchwartzComparison V U S₀ I hR v Γ (releaseInstalledSectors x) β reset L
      (releaseWorkingAmplitude I hR) := by
  obtain ⟨_, hT, hRep⟩ := releaseOpticalTransmitted_exists_jointRepresentative I hR hCoord hLoss
  exact releasedCappedRemoval_trainPrefix_measurable_of_optical_transmitted I hR V U S₀ v m
    hTransfer Γ β reset L hT hRep

end QG.Scalar.Records
