import QG.Scalar.Measurements.Area.Traces.Modes

/-! The marked flat inverse on one smooth compact positive-ray coefficient. -/

noncomputable section

open MeasureTheory Set Filter QG.ScalarModel QG.ScalarModel.Null
open QG.Scalar.Measurements.Area.Cone QG.Scalar.Laboratory QG.Boson
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open private radialWave radialWave_memLp radialEnergyWeight energyWave_memLp
  coefficientLp coefficientLp_ae synth rep synth_pair synth_energy_ae synth_energy_integral
  radialWave_inner modeAmp_mem from QG.Scalar.Measurements.Area.Traces.Modes
open private dialScreen_valid from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private amplitude_congr norm_congr from QG.Scalar.Geometry.Flow.Composition
open private compact_iteratedDeriv from QG.Scalar.Measurements.Area.Modular.AreaInverse

set_option autoImplicit false
set_option maxHeartbeats 1100000

/-- Every compact subset of the positive ray lies in an open positive band. -/
theorem stationFlatMode_band {K : Set ℝ} (hK : IsCompact K) (hp : K ⊆ Ioi 0) :
    ∃ J : Band, K ⊆ J.range := by
  let S := insert 1 K
  have hS : IsCompact S := hK.insert 1
  have hne : S.Nonempty := ⟨1, mem_insert _ _⟩
  obtain ⟨a, ha⟩ := hS.exists_isLeast hne
  obtain ⟨b, hb⟩ := hS.exists_isGreatest hne
  have ha₀ : 0 < a := by
    rcases ha.1 with ha₁ | haK
    · rw [ha₁]
      norm_num
    · exact hp haK
  have hab : a ≤ b := ha.2 hb.1
  let l := a/2
  let u := b+1
  let J : Band := ⟨(l+u)/2, (u-l)/2, by dsimp only [l, u]; constructor <;> linarith⟩
  have hL : J.A = l := by dsimp [J, Band.A]; ring
  have hU : J.B = u := by dsimp [J, Band.B]; ring
  refine ⟨J, fun r hr => ?_⟩
  have hrS : r ∈ S := mem_insert_of_mem _ hr
  change r ∈ Ioo J.A J.B
  rw [hL, hU]
  exact ⟨by dsimp only [l]; linarith [ha.2 hrS], by dsimp only [u]; linarith [hb.2 hrS]⟩

private def stationFlatMode_profile (j : ModeIndex) (f : ℝ → ℝ) : Profile :=
  fun q => if q = j then f else 0

private theorem stationFlatMode_smoothList (j : ModeIndex) {J : Band} {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ J.range) :
    smoothList (stationFlatMode_profile j f) J.range := by
  refine ⟨⟨tsupport f, hc, hs, ?_⟩, ?_, ?_⟩
  · intro q
    by_cases h : q = j <;> simp [stationFlatMode_profile, h]
  · intro q n
    by_cases h : q = j
    · simpa only [stationFlatMode_profile, h, ite_true] using
        hf.of_le (by simp : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    · simpa only [stationFlatMode_profile, h, ite_false, Pi.zero_def] using
        (contDiff_zero_fun : ContDiff ℝ (n : ℕ∞ω) (fun _ : ℝ => (0 : ℝ)))
  · intro n m
    rw [tsum_eq_single j]
    · simp only [stationFlatMode_profile, ite_true]
      have hi : Integrable (fun r => (iteratedDeriv n f r)^2) := by
        apply ((hf.continuous_iteratedDeriv n (by simp)).pow 2).integrable_of_hasCompactSupport
        simpa only [pow_two] using
          (compact_iteratedDeriv hc n).mul_right (f' := iteratedDeriv n f)
      exact (hi.const_mul (((j.degree : ℝ)+1)^m)).lintegral_lt_top
    · intro q hq
      simp [stationFlatMode_profile, hq]

private theorem stationFlatMode_frequency (k : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0) :
    let W : ℝ → ℝ := fun ξ => ξ^2 * ‖transform1 (lowerAll k f) ξ‖^2
    Integrable W ∧ (∫ ξ in Ioi (0 : ℝ), W ξ) = degreeEnergy k f / 2 := by
  obtain ⟨J, hJ⟩ := stationFlatMode_band hc hs
  let j : ModeIndex := ⟨.scalar, k, 0, fun h => (h rfl).elim⟩
  have hSmooth := stationFlatMode_smoothList j (J := J) hf hc hJ
  have hTransform : transformShape (stationFlatMode_profile j f) j = f := by
    simp [transformShape, stationFlatMode_profile, show j.type = .scalar from rfl]
  have h := transformed_lowerAll_frequency_energy hSmooth j
  dsimp only at h
  rw [flatCone_modeEnergy, hTransform] at h
  exact h

private theorem stationFlatMode_energyRep (c : Constants) (I : Band) (j : ModeIndex) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0) :
    let u := lowerAll j.degree f
    ∃ v : AreaRadialLp,
      ((v : Ioi (0 : ℝ) → ℂ) =ᵐ[areaRadialMeasure]
        fun p => (radialEnergyWeight c p.val : ℂ) * radialWave c u p.val) ∧
      rep (synth (2*I.center) j v) =ᵐ[volume] toEnergy c (modeAmp c I j f) := by
  intro u
  have hg := (gramData_of_smooth_compact hf hc).lowerAll j.degree
  have hE := energyWave_memLp c hg.integrable (stationFlatMode_frequency j.degree hf hc hs).1.integrableOn
  let v := hE.toLp _
  refine ⟨v, hE.coeFn_toLp, ?_⟩
  apply synth_energy_ae
  filter_upwards [hE.coeFn_toLp, coefficientLp_ae c j (radialWave_memLp c hg)] with p hv hu
  change v p = _
  rw [hv, hu]
  rfl

/-- The Cartesian single-mode representative satisfies the amplitude predicate. -/
theorem stationFlatMode_amplitude (c : Constants) (I : Band) (j : ModeIndex) (f : ℝ → ℝ) :
    Amplitude (modeAmp c I j f) :=
  modeAmp_mem c I j f

/-- A smooth compact positive-ray coefficient has a valid energy representative. -/
theorem stationFlatMode_energy_amplitude (c : Constants) (I : Band) (j : ModeIndex) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0) :
    Amplitude (toEnergy c (modeAmp c I j f)) := by
  obtain ⟨v, _, hv⟩ := stationFlatMode_energyRep c I j hf hc hs
  exact amplitude_congr hv (dialScreen_valid (synth (2*I.center) j v))

/-- The squared energy norm is half the exact radial degree energy. -/
theorem stationFlatMode_energy (c : Constants) (I : Band) (j : ModeIndex) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0) :
    normAmp (toEnergy c (modeAmp c I j f))^2 = degreeEnergy j.degree f / 2 := by
  obtain ⟨v, hv, hE⟩ := stationFlatMode_energyRep c I j hf hc hs
  rw [← norm_congr hE, synth_energy_integral c _ _ hv, (stationFlatMode_frequency j.degree hf hc hs).2]

/-- Different mode labels are orthogonal. The pairing within one mode
is the positive-ray Fourier Gram with the physical normalization. -/
theorem stationFlatMode_pair (c : Constants) (I : Band) (i j : ModeIndex) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    pairAmp (modeAmp c I i f) (modeAmp c I j g) =
      if i = j then 2 * radialGram f g / c.hbar else 0 := by
  unfold modeAmp modeScreen
  rw [synth_pair]
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    have hfD := gramData_of_smooth_compact hf hfc
    have hgD := gramData_of_smooth_compact hg hgc
    have hfLp : MemLp (modeCoefficient c i f) 2 areaRadialMeasure := radialWave_memLp c (hfD.lowerAll i.degree)
    have hgLp : MemLp (modeCoefficient c i g) 2 areaRadialMeasure := radialWave_memLp c (hgD.lowerAll i.degree)
    unfold coefficientLp
    rw [dite_eq_left hfLp, dite_eq_left hgLp]
    calc
      _ = 2 * radialGram (lowerAll i.degree f) (lowerAll i.degree g) / c.hbar :=
        radialWave_inner c (hfD.lowerAll i.degree) (hgD.lowerAll i.degree)
      _ = _ := by rw [lowerAll_radialGram i.degree hfD hgD]
  · simp [hij]

/-- The energy weight preserves orthogonality between different mode labels. -/
theorem stationFlatMode_energyOrthogonal (c : Constants) (I : Band) {i j : ModeIndex} (hij : i ≠ j)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ Ioi 0)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ Ioi 0) :
    pairAmp (toEnergy c (modeAmp c I i f)) (toEnergy c (modeAmp c I j g)) = 0 := by
  obtain ⟨u, _, hu⟩ := stationFlatMode_energyRep c I i hf hfc hfs
  obtain ⟨v, _, hv⟩ := stationFlatMode_energyRep c I j hg hgc hgs
  rw [← realFrame_pair_congr hu hv, synth_pair, ite_eq_right hij]

end QG.Scalar.Measurements.Stations
