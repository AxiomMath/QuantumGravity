import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftHorizontal

/-! Positive optical coordinates give the exact canonical packet flight at any normalized age. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Boson
open QG.Canonical.OpticalFourier (analysis_memLp synthesis_memLp)
open QG.Canonical.ReleasedColumn
open scoped Classical FourierTransform ENNReal InnerProductSpace ComplexConjugate

namespace QG.Scalar.Barriers

open private apertureWaveEnergy_toLp integrate_energy_pair aperture_release_store_energy
  from QG.Scalar.BlackHoles.Barriers.Apertures.ApertureFlightEnergy
open private flightWaveLp wave_toLp_inner
  from QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftGram

local notation "WaveL2" => Lp ℂ 2 (volume : Measure ℝ)

set_option maxHeartbeats 200000

variable {F : Barrier} {E : QG.Canonical.Aperture.Family F} {s : Schedule}
  {b : QG.Canonical.Aperture.Travel E s} {l : Tag}

private theorem opticalEnergyAt (y : QG.Canonical.Aperture.Optics b l) {U : ℝ}
    (hpos : ∀ v, 0 < deriv (y.coordinate U) v) (g : Wave) :
    (∫ v, ‖(QG.Canonical.Aperture.optics y U g v).1‖^2 +
      ‖(QG.Canonical.Aperture.optics y U g v).2‖^2) = apertureWaveEnergy g := by
  have hdiff (v : ℝ) : DifferentiableAt ℝ (y.coordinate U) v :=
    differentiableAt_of_deriv_ne_zero (hpos v).ne'
  have hcont : Continuous (y.coordinate U) := continuous_iff_continuousAt.mpr
    (fun v => (hdiff v).continuousAt)
  have hsurj := aperture_coordinate_surjective y hcont
  have hmono := (strictMono_of_deriv_pos hpos).monotone
  have hsubst := integral_image_eq_integral_deriv_smul_of_monotoneOn
    (s := univ) MeasurableSet.univ (fun v _ => (hdiff v).hasDerivAt.hasDerivWithinAt)
      (hmono.monotoneOn univ) (fun v => ‖g v‖^2)
  rw [image_univ, hsurj.range_eq, setIntegral_univ, setIntegral_univ] at hsubst
  rw [apertureWaveEnergy, hsubst]
  exact integral_congr_ae (Eventually.of_forall (fun v => aperture_optics_norm y g (hpos v).le))

private theorem flightEnergyAt (L : QG.Canonical.BH.Labelled E l)
    (y : QG.Canonical.Aperture.Optics b l) {D T : Set ℝ}
    (hD : MeasurableSet D) (hT : MeasurableSet T)
    {u : ℝ} (hpos : ∀ v, 0 < deriv (y.coordinate (u/M l)) v) {g : Wave} (hg : MemLp g 2 volume) :
    (∑ a : Fin 5, apertureWaveEnergy (flightWaves L y D T u g a)) = apertureWaveEnergy g := by
  let f := releaseWave L u g
  let v := QG.Canonical.OpticalFourier.synthesis (frequencyCut D f)
  let p := fun x => (QG.Canonical.Aperture.optics y (u/M l) v x).1
  let q := fun x => (QG.Canonical.Aperture.optics y (u/M l) v x).2
  have hf : MemLp f 2 volume := QG.Canonical.ReleasedColumn.releaseWave_memLp L u hg
  have hv : MemLp v 2 volume := synthesis_memLp (hf.indicator hD.nullMeasurableSet)
  obtain ⟨hp, hq⟩ := aperture_optical_memLp y hpos hv
  have hpq : apertureWaveEnergy p + apertureWaveEnergy q = apertureWaveEnergy v :=
    (integrate_energy_pair hp hq).trans (opticalEnergyAt y hpos v)
  rw [Fin.sum_univ_five]
  change apertureWaveEnergy (frequencyCut T (QG.Canonical.OpticalFourier.analysis p)) + apertureWaveEnergy (QG.Canonical.OpticalFourier.analysis q) +
    apertureWaveEnergy (frequencyCut Tᶜ (QG.Canonical.OpticalFourier.analysis p)) + apertureWaveEnergy (frequencyCut Dᶜ f) +
    apertureWaveEnergy (storeWave L u g) = _
  calc
    _ = (apertureWaveEnergy (frequencyCut T (QG.Canonical.OpticalFourier.analysis p)) +
        apertureWaveEnergy (frequencyCut Tᶜ (QG.Canonical.OpticalFourier.analysis p))) + apertureWaveEnergy (QG.Canonical.OpticalFourier.analysis q) +
        apertureWaveEnergy (frequencyCut Dᶜ f) + apertureWaveEnergy (storeWave L u g) := by ring
    _ = _ := by
      rw [aperture_mask_energy (analysis_memLp hp) hT, aperture_analysis_energy hp,
        aperture_analysis_energy hq, hpq]
      have hvE : apertureWaveEnergy v = apertureWaveEnergy (frequencyCut D f) :=
        aperture_synthesis_energy (hf.indicator hD.nullMeasurableSet)
      rw [hvE, aperture_mask_energy hf hD]
      exact aperture_release_store_energy L u hg

/-- The complex-linear five-port transfer on the radial (L^2) space. -/
private def flightWaveAt (L : QG.Canonical.BH.Labelled E l)
    (y : QG.Canonical.Aperture.Optics b l) {D T : Set ℝ}
    (hD : MeasurableSet D) (hT : MeasurableSet T)
    {u : ℝ} (hp : ∀ v, 0 < deriv (y.coordinate (u/M l)) v) : WaveL2 →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin 5 => WaveL2) where
  toLinearMap := flightWaveLp L y hD hT hp
  norm_map' f := by
    let A := flightWaveLp L y hD hT hp
    change ‖A f‖ = ‖f‖
    have he := flightEnergyAt L y hD hT hp (Lp.memLp f)
    simp only [apertureWaveEnergy_toLp (flightWaves_memLp L y hD hT
      (aperture_opticalSquare y hp) (Lp.memLp f) _),
      apertureWaveEnergy_toLp (Lp.memLp f), Lp.toLp_coeFn] at he
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    exact he

private theorem flightWaveAt_apply (L : QG.Canonical.BH.Labelled E l)
    (y : QG.Canonical.Aperture.Optics b l) {D T : Set ℝ}
    (hD : MeasurableSet D) (hT : MeasurableSet T)
    {u : ℝ} (hp : ∀ v, 0 < deriv (y.coordinate (u/M l)) v) {f : Wave} (hf : MemLp f 2 volume) (a : Fin 5) :
    (flightWaveAt L y hD hT hp (hf.toLp f)) a =
      (flightWaves_memLp L y hD hT (aperture_opticalSquare y hp) hf a).toLp
        (flightWaves L y D T u f a) := by
  let k := hf.toLp f
  have hk' : (k : Wave) =ᵐ[volume] (1 : ℂ) • f + (0 : ℂ) • f := by
    simpa only [one_smul, zero_smul, add_zero] using hf.coeFn_toLp
  change (flightWaves_memLp L y hD hT (aperture_opticalSquare y hp)
    (Lp.memLp k) a).toLp (flightWaves L y D T u k a) = _
  apply MemLp.toLp_congr
  simpa only [one_smul, zero_smul, add_zero] using aperture_flightWaves_combination L y hD T
    hp hf hf (Lp.memLp k) hk' a

/-- Preservation of the full complex Gram form for arbitrary radial inputs. -/
private theorem flightWavePairAt (L : QG.Canonical.BH.Labelled E l)
    (y : QG.Canonical.Aperture.Optics b l) {D T : Set ℝ}
    (hD : MeasurableSet D) (hT : MeasurableSet T)
    {u : ℝ} (hp : ∀ v, 0 < deriv (y.coordinate (u/M l)) v) {f g : Wave} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (∑ a : Fin 5, ∫ x, conj (flightWaves L y D T u f a x) * flightWaves L y D T u g a x) =
      ∫ x, conj (f x) * g x := by
  have he := (flightWaveAt L y hD hT hp).inner_map_map (hf.toLp f) (hg.toLp g)
  simpa only [PiLp.inner_apply, flightWaveAt_apply, wave_toLp_inner] using he

/-- Tested incident modes and their actual output tuples have identical complex Gram forms. -/
private theorem flightArmPairAt {c : Constants} (H : Harmonics) (i j : ModeIndex)
    (L : QG.Canonical.BH.Labelled E l) (y : QG.Canonical.Aperture.Optics b l)
    (hM : 0 < M l) {D T : Set ℝ} (hD : MeasurableSet D) (hT : MeasurableSet T)
    (hTpos : T ⊆ Ioi (0 : ℝ))
    {u : ℝ} (hp : ∀ v, 0 < deriv (y.coordinate (u/M l)) v) {f g : Wave} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hgpos : ∀ k, k ∉ Ioi (0 : ℝ) → g k = 0) :
    (∑ a : Fin 5, pairAmp
      (armMode (c := c) H i l (flightWaves L y D T u f) a)
      (armMode (c := c) H j l (flightWaves L y D T u g) a)) = pairAmp (mode H i f) (mode H j g) := by
  simp only [aperture_armMode_pair H i j hM, QG.Scalar.Evaporation.mode_pair]
  by_cases hij : i = j
  · simp only [hij, ite_true]
    have hfull (p q : Wave) (hq : ∀ k, k ∉ Ioi (0 : ℝ) → q k = 0) :
        waveGram p q = ∫ x, conj (p x) * q x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun k hk => by simp [hq k hk])
    rw [hfull f g hgpos, ← flightWavePairAt L y hD hT hp hf hg]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs with ha
    · subst a
      apply hfull
      intro k hk
      have hkt : k ∉ T := fun hs => hk (hTpos hs)
      simp [flightWaves, frequencyCut, hkt]
    · rfl
  · simp [hij]


namespace ApertureCoherentLift

open private packet_memLp packet_zero_off_positive from QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLift
open private fock_displacement_congr from QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftHorizontal

private theorem armModeAt_valid {c : Constants} (H : Harmonics) (L : QG.Canonical.BH.Labelled E l)
    (y : QG.Canonical.Aperture.Optics b l) (hM : 0 < M l) {D T : Set ℝ}
    (hD : MeasurableSet D) (hT : MeasurableSet T) {u : ℝ}
    (hp : ∀ v, 0 < deriv (y.coordinate (u/M l)) v) (p : Packet E l D) (a : Fin 5) :
    Amplitude (armMode (c := c) H p.val.1 l (flightWaves L y D T u p.val.2) a) :=
  aperture_armMode_valid H p.val.1 hM
    (flightWaves_memLp L y hD hT (aperture_opticalSquare y hp) (packet_memLp p)) a

private def outputPointAt {c : Constants} (H : Harmonics) (L : QG.Canonical.BH.Labelled E l)
    (y : QG.Canonical.Aperture.Optics b l) (hM : 0 < M l)
    {D T : Set ℝ} (hD : MeasurableSet D) (hT : MeasurableSet T)
    {u : ℝ} (hp : ∀ v, 0 < deriv (y.coordinate (u/M l)) v) (p : Packet E l D) :
    FiveArms :=
  WithLp.toLp 2 fun a =>
    point (armModeAt_valid (c := c) H L y hM hD hT hp p a)

private theorem packetGramAt {c : Constants} (H : Harmonics) (L : QG.Canonical.BH.Labelled E l)
    (y : QG.Canonical.Aperture.Optics b l) (hM : 0 < M l)
    {D T : Set ℝ} (hD : MeasurableSet D) (hT : MeasurableSet T) (hpos : T ⊆ Ioi (0 : ℝ))
    {u : ℝ} (hp : ∀ v, 0 < deriv (y.coordinate (u/M l)) v) :
    Matrix.gram ℂ (incidentPoint H : Packet E l D → OneParticle) =
      Matrix.gram ℂ (outputPointAt (c := c) H L y hM hD hT hp) := by
  ext p q
  simp only [Matrix.gram_apply, incidentPoint, outputPointAt, PiLp.inner_apply, point_inner]
  exact (flightArmPairAt (c := c) H p.val.1 q.val.1 L y hM hD hT hpos hp
    (packet_memLp p) (packet_memLp q) (packet_zero_off_positive q)).symm

/-- The unique continuous linear isometry on the tested one-particle closure. -/
def flightAtPositive {c : Constants} (H : Harmonics) (L : QG.Canonical.BH.Labelled E l)
    (y : QG.Canonical.Aperture.Optics b l) (hM : 0 < M l)
    {D T : Set ℝ} (hD : MeasurableSet D) (hT : MeasurableSet T) (hpos : T ⊆ Ioi (0 : ℝ))
    {u : ℝ} (hp : ∀ v, 0 < deriv (y.coordinate (u/M l)) v) :
    Tested H l E D →ₗᵢ[ℂ] FiveArms :=
  closedSpanIsometry (packetGramAt (c := c) H L y hM hD hT hpos hp)

private theorem flightAtPositive_column {c : Constants} (H : Harmonics) (L : QG.Canonical.BH.Labelled E l)
    (y : QG.Canonical.Aperture.Optics b l) (hM : 0 < M l)
    {D T : Set ℝ} (hD : MeasurableSet D) (hT : MeasurableSet T) (hpos : T ⊆ Ioi (0 : ℝ))
    {u : ℝ} (hp : ∀ v, 0 < deriv (y.coordinate (u/M l)) v) (p : Packet E l D) :
    flightAtPositive (c := c) H L y hM hD hT hpos hp (column (incidentPoint H) p) =
      outputPointAt (c := c) H L y hM hD hT hp p :=
  closedSpanIsometry_column (packetGramAt (c := c) H L y hM hD hT hpos hp) p

/-- At every age with positive coordinate derivative, the isometry realizes the literal five-arm Weyl word. -/
theorem flightAtPositive_outputWeyl {c : Constants} {x : Realized c}
    {arms : Fin 5 → Channel x.H x.H} (H : Harmonics) (L : QG.Canonical.BH.Labelled E l)
    (y : QG.Canonical.Aperture.Optics b l) (hM : 0 < M l) {D T : Set ℝ}
    (hD : MeasurableSet D) (hT : MeasurableSet T) (hpos : T ⊆ Ioi (0 : ℝ))
    {u : ℝ} (hp : ∀ v, 0 < deriv (y.coordinate (u/M l)) v) (p : Packet E l D) :
    (List.ofFn fun a => (arms a).pull (unitaryOp (x.F.D (frameRep
      (flightAtPositive (c := c) H L y hM hD hT hpos hp (column (incidentPoint H) p) a))))).prod =
      outputWeyl H L y D T arms u p.val := by
  rw [flightAtPositive_column]
  unfold outputWeyl
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext a
  have ha := armModeAt_valid (c := c) H L y hM hD hT hp p a
  exact congrArg (fun U => (arms a).pull (unitaryOp U))
    (fock_displacement_congr x.F (rep_valid (point ha)) ha (frameRep_ampLp ha))

end ApertureCoherentLift
end QG.Scalar.Barriers
