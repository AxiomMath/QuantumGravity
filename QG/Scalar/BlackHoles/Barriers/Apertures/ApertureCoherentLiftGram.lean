import QG.Scalar.BlackHoles.Barriers.Apertures.AperturePortNormDomain
import QG.Boson.AmpSpace

/-! The complex Gram form of the actual sharply masked five-port transfer. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.Canonical.ReleasedColumn
open QG.Canonical.OpticalFourier (synthesis_memLp analysis_memLp)
open scoped Classical ComplexConjugate FourierTransform InnerProductSpace

namespace QG.Scalar.Barriers

local notation "WaveL2" => (ℝ →₂[volume] ℂ)

open private angularWave scale scale_quasi from QG.Canonical.BlackHoles.OpticalFourier
open private releaseAngle_continuous from QG.Canonical.BlackHoles.ReleasedColumn
open private aperture_coordinate_quasiMeasurePreserving from QG.Scalar.BlackHoles.Barriers.Apertures.ApertureOpticalSquare
open private apertureWaveEnergy_toLp from QG.Scalar.BlackHoles.Barriers.Apertures.ApertureFlightEnergy

private theorem wave_toLp_combination {f g h : Wave} {z w : ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hh : MemLp h 2 volume)
    (he : h =ᵐ[volume] z • f + w • g) :
    hh.toLp h = z • hf.toLp f + w • hg.toLp g :=
  hh.toLp_congr ((hf.const_smul z).add (hg.const_smul w)) he

private theorem fourier_combination (A : WaveL2 ≃ₗᵢ[ℂ] WaveL2)
    {f g h : Wave} {z w : ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hh : MemLp h 2 volume) (he : h =ᵐ[volume] z • f + w • g) :
    angularWave (A (hh.toLp h)) =ᵐ[volume]
      z • angularWave (A (hf.toLp f)) + w • angularWave (A (hg.toLp g)) := by
  rw [wave_toLp_combination hf hg hh he, map_add, map_smul, map_smul]
  let x := A (hf.toLp f)
  let y := A (hg.toLp g)
  filter_upwards [scale_quasi.ae (Lp.coeFn_add (z • x) (w • y)),
    scale_quasi.ae (Lp.coeFn_smul z x), scale_quasi.ae (Lp.coeFn_smul w y)] with t ht hx hy
  change (Real.sqrt scale)⁻¹ • (z • x + w • y : WaveL2) (t / scale) =
    z • ((Real.sqrt scale)⁻¹ • x (t / scale)) + w • ((Real.sqrt scale)⁻¹ • y (t / scale))
  change (z • x + w • y : WaveL2) (t / scale) =
    (z • x : WaveL2) (t / scale) + (w • y : WaveL2) (t / scale) at ht
  change (z • x : WaveL2) (t / scale) = z • x (t / scale) at hx
  change (w • y : WaveL2) (t / scale) = w • y (t / scale) at hy
  rw [ht, hx, hy, smul_add, smul_comm ((Real.sqrt scale)⁻¹) z,
    smul_comm ((Real.sqrt scale)⁻¹) w]

private theorem synthesis_combination {f g h : Wave} {z w : ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hh : MemLp h 2 volume)
    (he : h =ᵐ[volume] z • f + w • g) :
    QG.Canonical.OpticalFourier.synthesis h =ᵐ[volume]
      z • QG.Canonical.OpticalFourier.synthesis f + w • QG.Canonical.OpticalFourier.synthesis g := by
  simp only [QG.Canonical.OpticalFourier.synthesis, dite_eq_left hf, dite_eq_left hg,
    dite_eq_left hh]
  exact fourier_combination (Lp.fourierTransformₗᵢ ℝ ℂ) hf hg hh he

private theorem analysis_combination {f g h : Wave} {z w : ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hh : MemLp h 2 volume)
    (he : h =ᵐ[volume] z • f + w • g) :
    analysis h =ᵐ[volume] z • analysis f + w • analysis g := by
  simp only [analysis, QG.Canonical.OpticalFourier.analysis, dite_eq_left hf, dite_eq_left hg,
    dite_eq_left hh]
  exact fourier_combination (Lp.fourierTransformₗᵢ ℝ ℂ).symm hf hg hh he

private theorem window_combination (m : ℝ → ℝ) {f g h : Wave} {z w : ℂ}
    (he : h =ᵐ[volume] z • f + w • g) :
    (fun v => m v • h v) =ᵐ[volume] z • (fun v => m v • f v) + w • (fun v => m v • g v) := by
  filter_upwards [he] with v hv
  change h v = z • f v + w • g v at hv
  change m v • h v = z • (m v • f v) + w • (m v • g v)
  rw [hv, smul_add, smul_comm (m v) z, smul_comm (m v) w]

private theorem mask_combination (D : Set ℝ) {f g h : Wave} {z w : ℂ}
    (he : h =ᵐ[volume] z • f + w • g) :
    frequencyCut D h =ᵐ[volume] z • frequencyCut D f + w • frequencyCut D g := by
  filter_upwards [he] with v hv
  by_cases hD : v ∈ D <;> simp [frequencyCut, hD, hv]

variable {F : Barrier} {E : QG.Canonical.Aperture.Family F} {l : Tag} {s : Schedule}
  {b : QG.Canonical.Aperture.Travel E s}

private theorem optics_combination (y : QG.Canonical.Aperture.Optics b l) {U : ℝ}
    (hp : ∀ v, 0 < deriv (y.coordinate U) v) {f g h : Wave} {z w : ℂ}
    (he : h =ᵐ[volume] z • f + w • g) :
    (fun v => (QG.Canonical.Aperture.optics y U h v).1) =ᵐ[volume]
      z • (fun v => (QG.Canonical.Aperture.optics y U f v).1) +
      w • (fun v => (QG.Canonical.Aperture.optics y U g v).1) ∧
    (fun v => (QG.Canonical.Aperture.optics y U h v).2) =ᵐ[volume]
      z • (fun v => (QG.Canonical.Aperture.optics y U f v).2) +
      w • (fun v => (QG.Canonical.Aperture.optics y U g v).2) := by
  let m (v : ℝ) := y.stage (U-v) * Real.arctan
    (y.η (U/(M l)^(3/2:ℝ)) * Real.sqrt (QG.Canonical.Aperture.lossRate b l U v))
  have hc : (fun v => h (y.coordinate U v)) =ᵐ[volume]
      z • (fun v => f (y.coordinate U v)) + w • (fun v => g (y.coordinate U v)) :=
    (aperture_coordinate_quasiMeasurePreserving y hp).ae he
  have hr := window_combination (fun v => Real.sqrt (deriv (y.coordinate U) v)) hc
  exact ⟨window_combination (fun v => Real.cos (m v)) hr,
    window_combination (fun v => Real.sin (m v)) hr⟩

private theorem release_combination (L : QG.Canonical.BH.Labelled E l) (u : ℝ)
    {f g h : Wave} {z w : ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hh : MemLp h 2 volume) (he : h =ᵐ[volume] z • f + w • g) :
    releaseWave L u h =ᵐ[volume] z • releaseWave L u f + w • releaseWave L u g := by
  let m := fun v => Real.sin (QG.Canonical.BH.releaseAngle L.A L.law.p (u/M l) v)
  let K := fun k : Wave => fun v => m v • QG.Canonical.OpticalFourier.synthesis k v
  have hK {k : Wave} (hk : MemLp k 2 volume) : MemLp (K k) 2 volume :=
    QG.Canonical.OpticalFourier.window_memLp
      (Real.continuous_sin.comp (releaseAngle_continuous L u)) (fun _ => Real.abs_sin_le_one _)
      (synthesis_memLp hk)
  exact analysis_combination (hK hf) (hK hg) (hK hh)
    (window_combination m (synthesis_combination hf hg hh he))

/-- The five actual wave representatives are complex linear modulo Lebesgue-null sets. -/
theorem aperture_flightWaves_combination (L : QG.Canonical.BH.Labelled E l)
    (y : QG.Canonical.Aperture.Optics b l) {D : Set ℝ} (hD : MeasurableSet D) (T : Set ℝ)
    {u : ℝ} (hp : ∀ v, 0 < deriv (y.coordinate (u/M l)) v)
    {f g h : Wave} {z w : ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hh : MemLp h 2 volume) (he : h =ᵐ[volume] z • f + w • g) (a : Fin 5) :
    flightWaves L y D T u h a =ᵐ[volume]
      z • flightWaves L y D T u f a + w • flightWaves L y D T u g a := by
  let K := fun k => frequencyCut D (releaseWave L u k)
  have hK {k : Wave} (hk : MemLp k 2 volume) : MemLp (K k) 2 volume :=
    (releaseWave_memLp L u hk).indicator hD.nullMeasurableSet
  have hr := release_combination L u hf hg hh he
  have hv := synthesis_combination (hK hf) (hK hg) (hK hh) (mask_combination D hr)
  have ho := optics_combination y hp hv
  have hm {k : Wave} (hk : MemLp k 2 volume) :=
    aperture_optical_memLp y hp (synthesis_memLp (hK hk))
  have hT := analysis_combination (hm hf).1 (hm hg).1 (hm hh).1 ho.1
  have hLoss := analysis_combination (hm hf).2 (hm hg).2 (hm hh).2 ho.2
  fin_cases a
  · exact mask_combination T hT
  · exact hLoss
  · exact mask_combination Tᶜ hT
  · exact mask_combination Dᶜ hr
  · exact window_combination (fun v => Real.cos (QG.Canonical.BH.releaseAngle L.A L.law.p (u/M l) v))
      (synthesis_combination hf hg hh he)

private def flightWaveLp (L : QG.Canonical.BH.Labelled E l)
    (y : QG.Canonical.Aperture.Optics b l) {D T : Set ℝ}
    (hD : MeasurableSet D) (hT : MeasurableSet T) {u : ℝ}
    (hp : ∀ v, 0 < deriv (y.coordinate (u/M l)) v) :
    WaveL2 →ₗ[ℂ] PiLp 2 (fun _ : Fin 5 => WaveL2) where
  toFun f := WithLp.toLp 2 fun a =>
    (flightWaves_memLp L y hD hT (aperture_opticalSquare y hp) (Lp.memLp f) a).toLp
      (flightWaves L y D T u f a)
  map_add' f g := by
    apply WithLp.ofLp_injective 2
    funext a
    simp only [WithLp.ofLp_add, Pi.add_apply]
    have he : ((f + g : WaveL2) : Wave) =ᵐ[volume] (1 : ℂ) • (f : Wave) + (1 : ℂ) • (g : Wave) := by
      simpa only [one_smul] using Lp.coeFn_add f g
    simpa only [one_smul] using wave_toLp_combination
      (flightWaves_memLp L y hD hT (aperture_opticalSquare y hp) (Lp.memLp f) a)
      (flightWaves_memLp L y hD hT (aperture_opticalSquare y hp) (Lp.memLp g) a)
      (flightWaves_memLp L y hD hT (aperture_opticalSquare y hp) (Lp.memLp (f + g)) a)
      (aperture_flightWaves_combination L y hD T hp (Lp.memLp f) (Lp.memLp g) (Lp.memLp (f + g)) he a)
  map_smul' z f := by
    apply WithLp.ofLp_injective 2
    funext a
    simp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply]
    have he : ((z • f : WaveL2) : Wave) =ᵐ[volume] z • (f : Wave) + (0 : ℂ) • (f : Wave) := by
      simpa only [zero_smul, add_zero] using Lp.coeFn_smul z f
    simpa only [zero_smul, add_zero] using wave_toLp_combination
      (flightWaves_memLp L y hD hT (aperture_opticalSquare y hp) (Lp.memLp f) a)
      (flightWaves_memLp L y hD hT (aperture_opticalSquare y hp) (Lp.memLp f) a)
      (flightWaves_memLp L y hD hT (aperture_opticalSquare y hp) (Lp.memLp (z • f)) a)
      (aperture_flightWaves_combination L y hD T hp (Lp.memLp f) (Lp.memLp f) (Lp.memLp (z • f)) he a)

/-- The complex-linear five-port transfer on the radial (L^2) space. -/
def apertureFlightWaveIsometry (L : QG.Canonical.BH.Labelled E l)
    (y : QG.Canonical.Aperture.Optics b l) {D T : Set ℝ}
    (hD : MeasurableSet D) (hT : MeasurableSet T) (hy : QG.Canonical.Aperture.lossless y)
    {u : ℝ} (hu : workingAge l u) : WaveL2 →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin 5 => WaveL2) where
  toLinearMap := flightWaveLp L y hD hT (hy (u/M l) hu).1
  norm_map' f := by
    let A := flightWaveLp L y hD hT (hy (u/M l) hu).1
    change ‖A f‖ = ‖f‖
    have he := aperture_flight_energy L y hD hT hy hu (Lp.memLp f)
    simp only [apertureWaveEnergy_toLp (flightWaves_memLp L y hD hT
      (aperture_opticalSquare y (hy (u/M l) hu).1) (Lp.memLp f) _),
      apertureWaveEnergy_toLp (Lp.memLp f), Lp.toLp_coeFn] at he
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    exact he

private theorem wave_toLp_inner {f g : Wave} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ x, conj (f x) * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [RCLike.inner_apply', hx, hy]

theorem apertureFlightWaveIsometry_apply (L : QG.Canonical.BH.Labelled E l)
    (y : QG.Canonical.Aperture.Optics b l) {D T : Set ℝ}
    (hD : MeasurableSet D) (hT : MeasurableSet T) (hy : QG.Canonical.Aperture.lossless y)
    {u : ℝ} (hu : workingAge l u) {f : Wave} (hf : MemLp f 2 volume) (a : Fin 5) :
    (apertureFlightWaveIsometry L y hD hT hy hu (hf.toLp f)) a =
      (flightWaves_memLp L y hD hT (aperture_opticalSquare y (hy (u/M l) hu).1) hf a).toLp
        (flightWaves L y D T u f a) := by
  let k := hf.toLp f
  have hk' : (k : Wave) =ᵐ[volume] (1 : ℂ) • f + (0 : ℂ) • f := by
    simpa only [one_smul, zero_smul, add_zero] using hf.coeFn_toLp
  change (flightWaves_memLp L y hD hT (aperture_opticalSquare y (hy (u/M l) hu).1)
    (Lp.memLp k) a).toLp (flightWaves L y D T u k a) = _
  apply MemLp.toLp_congr
  simpa only [one_smul, zero_smul, add_zero] using aperture_flightWaves_combination L y hD T
    (hy (u/M l) hu).1 hf hf (Lp.memLp k) hk' a

/-- Preservation of the full complex Gram form for arbitrary radial inputs. -/
theorem aperture_flight_wave_pair (L : QG.Canonical.BH.Labelled E l)
    (y : QG.Canonical.Aperture.Optics b l) {D T : Set ℝ}
    (hD : MeasurableSet D) (hT : MeasurableSet T) (hy : QG.Canonical.Aperture.lossless y)
    {u : ℝ} (hu : workingAge l u) {f g : Wave} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (∑ a : Fin 5, ∫ x, conj (flightWaves L y D T u f a x) * flightWaves L y D T u g a x) =
      ∫ x, conj (f x) * g x := by
  have he := (apertureFlightWaveIsometry L y hD hT hy hu).inner_map_map (hf.toLp f) (hg.toLp g)
  simpa only [PiLp.inner_apply, apertureFlightWaveIsometry_apply, wave_toLp_inner] using he

/-- Tested incident modes and their actual output tuples have identical complex Gram forms. -/
theorem aperture_flight_armMode_pair {c : Constants} (H : Harmonics) (i j : ModeIndex)
    (L : QG.Canonical.BH.Labelled E l) (y : QG.Canonical.Aperture.Optics b l)
    (hM : 0 < M l) {D T : Set ℝ} (hD : MeasurableSet D) (hT : MeasurableSet T)
    (hTpos : T ⊆ Ioi (0 : ℝ)) (hy : QG.Canonical.Aperture.lossless y)
    {u : ℝ} (hu : workingAge l u) {f g : Wave} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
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
    rw [hfull f g hgpos, ← aperture_flight_wave_pair L y hD hT hy hu hf hg]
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

end QG.Scalar.Barriers
