import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatMode

/-! Finite normalized sums of the marked flat inverse. -/

noncomputable section

open MeasureTheory Set Filter QG.ScalarModel QG.ScalarModel.Null QG.Boson
open QG.Scalar.Measurements.Area.Cone QG.Scalar.Laboratory
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open private radialWave radialWave_memLp coefficientLp coefficientLp_ae
  synth rep fourier_realLinear from QG.Scalar.Measurements.Area.Traces.Modes

set_option autoImplicit false
set_option maxHeartbeats 1100000

/-- The marked inverse on finitely many radial coefficients, normalized by `√ℏ`. -/
def stationFlatSum (c : Constants) (I : Band) (s : Finset ModeIndex) (F : Profile) : Amp :=
  Real.sqrt c.hbar • ∑ j ∈ s, modeAmp c I j (F j)

private theorem stationFlatSum_amplitudeSum (s : Finset ModeIndex) (u : ModeIndex → Amp)
    (hu : ∀ j ∈ s, Amplitude (u j)) : Amplitude (∑ j ∈ s, u j) :=
  Finset.sum_induction _ Amplitude (fun _ _ => amplitude_add) zero_amplitude hu

private theorem stationFlatSum_ampLpSum (s : Finset ModeIndex) (u : ModeIndex → Amp)
    (hu : ∀ j ∈ s, Amplitude (u j)) :
    ampLp (∑ j ∈ s, u j) = ∑ j ∈ s, ampLp (u j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    have ht : ∀ j ∈ t, Amplitude (u j) := fun j hj => hu j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      ampLp_add (hu i (Finset.mem_insert_self ..)) (stationFlatSum_amplitudeSum t u ht), ih ht]

theorem stationFlatSum_amplitude (c : Constants) (I : Band) (s : Finset ModeIndex) (F : Profile) :
    Amplitude (stationFlatSum c I s F) := by
  unfold stationFlatSum
  exact amplitude_smul (Real.sqrt c.hbar : ℂ)
    (stationFlatSum_amplitudeSum s _ fun j _ => stationFlatMode_amplitude c I j (F j))

private def stationFlatSum_energyMap (c : Constants) : Amp →ₗ[ℝ] Amp where
  toFun := toEnergy c
  map_add' f g := by
    funext k
    simp only [toEnergy, weightedAmp, Pi.add_apply, smul_add]
  map_smul' a f := by
    funext k
    simp only [toEnergy, weightedAmp, Pi.smul_apply, RingHom.id_apply]
    exact smul_comm _ _ _

/-- The energy weight acts on each mode separately. -/
theorem stationFlatSum_toEnergy (c : Constants) (I : Band) (s : Finset ModeIndex) (F : Profile) :
    toEnergy c (stationFlatSum c I s F) =
      Real.sqrt c.hbar • ∑ j ∈ s, toEnergy c (modeAmp c I j (F j)) := by
  change stationFlatSum_energyMap c (Real.sqrt c.hbar • ∑ j ∈ s, modeAmp c I j (F j)) = _
  rw [map_smul, map_sum]
  rfl

theorem stationFlatSum_energy_amplitude (c : Constants) (I : Band) (s : Finset ModeIndex)
    {F : Profile} (hF : ∀ j ∈ s, ContDiff ℝ ∞ (F j))
    (hFc : ∀ j ∈ s, HasCompactSupport (F j)) (hFs : ∀ j ∈ s, tsupport (F j) ⊆ Ioi 0) :
    Amplitude (toEnergy c (stationFlatSum c I s F)) := by
  rw [stationFlatSum_toEnergy]
  exact amplitude_smul (Real.sqrt c.hbar : ℂ)
    (stationFlatSum_amplitudeSum s _ fun j hj =>
      stationFlatMode_energy_amplitude c I j (hF j hj) (hFc j hj) (hFs j hj))

private theorem stationFlatSum_modeLinear (c : Constants) (I : Band) (j : ModeIndex)
    (a : ℝ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    modeAmp c I j (a • f + g) =ᵐ[volume] a • modeAmp c I j f + modeAmp c I j g := by
  have hfD := gramData_of_smooth_compact hf hfc
  have hgD := gramData_of_smooth_compact hg hgc
  have hA : MemLp (modeCoefficient c j f) 2 areaRadialMeasure :=
    radialWave_memLp c (hfD.lowerAll j.degree)
  have hB : MemLp (modeCoefficient c j g) 2 areaRadialMeasure :=
    radialWave_memLp c (hgD.lowerAll j.degree)
  have hLower : lowerAll j.degree (a • f + g) =
      a • lowerAll j.degree f + lowerAll j.degree g := by
    obtain ⟨M, hM⟩ := hfD.bound
    obtain ⟨N, hN⟩ := hgD.bound
    rw [lowerAll_add _ (hfD.continuous.const_smul a) hgD.continuous
      (fun r => by simpa only [Pi.smul_apply, norm_smul] using
        mul_le_mul_of_nonneg_left (hM r) (norm_nonneg a)) hN, lowerAll_smul]
  have hCoeff : modeCoefficient c j (a • f + g) =
      (a : ℂ) • modeCoefficient c j f + modeCoefficient c j g := by
    funext p
    simp only [modeCoefficient, hLower, radialWave,
      fourier_realLinear a (hfD.lowerAll j.degree).integrable (hgD.lowerAll j.degree).integrable,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hC : MemLp (modeCoefficient c j (a • f + g)) 2 areaRadialMeasure :=
    hCoeff.symm ▸ (hA.const_smul (a : ℂ)).add hB
  have hLp : coefficientLp c j (a • f + g) =
      (a : ℂ) • coefficientLp c j f + coefficientLp c j g := by
    apply Lp.ext
    filter_upwards [coefficientLp_ae c j hC, coefficientLp_ae c j hA, coefficientLp_ae c j hB,
      Lp.coeFn_smul (a : ℂ) (coefficientLp c j f),
      Lp.coeFn_add ((a : ℂ) • coefficientLp c j f) (coefficientLp c j g)] with p hc ha hb hs hsum
    rw [hc, hCoeff, hsum]
    simp only [Pi.add_apply, Pi.smul_apply, hs, ha, hb]
  unfold modeAmp modeScreen synth rep
  rw [hLp, lp.single_add, lp.single_smul, map_add, map_smul]
  filter_upwards [frameRep_add ((a : ℂ) • ((areaEnclosureScreenCoordinates (2*I.center)).symm
      (lp.single 2 j (coefficientLp c j f)) : RealFrameAmbient))
      ((areaEnclosureScreenCoordinates (2*I.center)).symm
        (lp.single 2 j (coefficientLp c j g)) : RealFrameAmbient),
    frameRep_smul (a : ℂ) ((areaEnclosureScreenCoordinates (2*I.center)).symm
      (lp.single 2 j (coefficientLp c j f)) : RealFrameAmbient)] with k h₁ h₂
  simp only [Submodule.coe_add, Submodule.coe_smul, h₁]
  simp only [Pi.add_apply, h₂, Pi.smul_apply]
  congr 1

/-- Real affine linearity on the finite smooth compact coefficient family. -/
theorem stationFlatSum_realLinear (c : Constants) (I : Band) (s : Finset ModeIndex) (a : ℝ)
    {F G : Profile} (hF : ∀ j ∈ s, ContDiff ℝ ∞ (F j))
    (hFc : ∀ j ∈ s, HasCompactSupport (F j)) (hG : ∀ j ∈ s, ContDiff ℝ ∞ (G j))
    (hGc : ∀ j ∈ s, HasCompactSupport (G j)) :
    stationFlatSum c I s (a • F + G) =ᵐ[volume]
      a • stationFlatSum c I s F + stationFlatSum c I s G := by
  have h : ∀ᵐ k : Space3 ∂volume, ∀ j ∈ s,
      modeAmp c I j (a • F j + G j) k = (a • modeAmp c I j (F j) + modeAmp c I j (G j)) k :=
    (s.eventually_all).2 fun j hj => stationFlatSum_modeLinear c I j a
      (hF j hj) (hFc j hj) (hG j hj) (hGc j hj)
  filter_upwards [h] with k hk
  simp only [stationFlatSum, Pi.add_apply, Pi.smul_apply, Finset.sum_apply]
  rw [Finset.sum_congr rfl hk]
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib,
    ← Finset.smul_sum, smul_add, smul_comm (Real.sqrt c.hbar) a]

private theorem stationFlatSum_zero_ae (c : Constants) (I : Band) (s : Finset ModeIndex) :
    stationFlatSum c I s 0 =ᵐ[volume] 0 := by
  have hSmooth : ∀ j ∈ s, ContDiff ℝ ∞ ((0 : Profile) j) := by
    intro j _
    simpa only [Pi.zero_apply, Pi.zero_def] using
      (contDiff_zero_fun : ContDiff ℝ (∞ : ℕ∞ω) (fun _ : ℝ => (0 : ℝ)))
  have hCompact : ∀ j ∈ s, HasCompactSupport ((0 : Profile) j) := by
    intro j _
    simpa only [Pi.zero_apply] using (HasCompactSupport.zero : HasCompactSupport (0 : ℝ → ℝ))
  have h := stationFlatSum_realLinear c I s 1 hSmooth hCompact hSmooth hCompact
  simp only [one_smul, add_zero] at h
  filter_upwards [h] with k hk
  exact left_eq_add.mp hk

theorem stationFlatSum_smul (c : Constants) (I : Band) (s : Finset ModeIndex) (a : ℝ)
    {F : Profile} (hF : ∀ j ∈ s, ContDiff ℝ ∞ (F j))
    (hFc : ∀ j ∈ s, HasCompactSupport (F j)) :
    stationFlatSum c I s (a • F) =ᵐ[volume] a • stationFlatSum c I s F := by
  have hSmooth : ∀ j ∈ s, ContDiff ℝ ∞ ((0 : Profile) j) := by
    intro j _
    simpa only [Pi.zero_apply, Pi.zero_def] using
      (contDiff_zero_fun : ContDiff ℝ (∞ : ℕ∞ω) (fun _ : ℝ => (0 : ℝ)))
  have hCompact : ∀ j ∈ s, HasCompactSupport ((0 : Profile) j) := by
    intro j _
    simpa only [Pi.zero_apply] using (HasCompactSupport.zero : HasCompactSupport (0 : ℝ → ℝ))
  have h := stationFlatSum_realLinear c I s a hF hFc hSmooth hCompact
  simpa only [add_zero] using h.trans
    (Filter.EventuallyEq.rfl.add (stationFlatSum_zero_ae c I s))

theorem stationFlatSum_sub (c : Constants) (I : Band) (s : Finset ModeIndex)
    {F G : Profile} (hF : ∀ j ∈ s, ContDiff ℝ ∞ (F j))
    (hFc : ∀ j ∈ s, HasCompactSupport (F j)) (hG : ∀ j ∈ s, ContDiff ℝ ∞ (G j))
    (hGc : ∀ j ∈ s, HasCompactSupport (G j)) :
    stationFlatSum c I s (F - G) =ᵐ[volume] stationFlatSum c I s F - stationFlatSum c I s G := by
  simpa only [neg_one_smul, sub_eq_neg_add] using
    stationFlatSum_realLinear c I s (-1) hG hGc hF hFc

/-- The complex pairing with a valid probe is the sum of its modal pairings. -/
theorem stationFlatSum_pair (c : Constants) (I : Band) (s : Finset ModeIndex) (F : Profile)
    {z : Amp} (hz : Amplitude z) :
    pairAmp z (stationFlatSum c I s F) =
      (Real.sqrt c.hbar : ℂ) * ∑ j ∈ s, pairAmp z (modeAmp c I j (F j)) := by
  have h (j : ModeIndex) : Amplitude (modeAmp c I j (F j)) := stationFlatMode_amplitude c I j (F j)
  change pairAmp z ((Real.sqrt c.hbar : ℂ) • ∑ j ∈ s, modeAmp c I j (F j)) = _
  rw [pair_smul_right, ← ampLp_inner hz (stationFlatSum_amplitudeSum s _ fun j _ => h j),
    stationFlatSum_ampLpSum _ _ (fun j _ => h j), inner_sum]
  simp only [ampLp_inner hz (h _)]

private theorem stationFlatSum_normScaled (c : Constants) {u : Amp} (hu : Amplitude u) :
    normAmp (Real.sqrt c.hbar • u) ^ 2 = c.hbar * normAmp u ^ 2 := by
  change normAmp ((Real.sqrt c.hbar : ℂ) • u) ^ 2 = _
  rw [← ampLp_norm (amplitude_smul _ hu), ampLp_smul _ hu, norm_smul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt c.quantum.le, ampLp_norm hu]

private theorem stationFlatSum_normOrthogonal (s : Finset ModeIndex) (u : ModeIndex → Amp)
    (hu : ∀ j ∈ s, Amplitude (u j))
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → pairAmp (u i) (u j) = 0) :
    normAmp (∑ j ∈ s, u j) ^ 2 = ∑ j ∈ s, normAmp (u j) ^ 2 := by
  let v := fun j => ampLp (u j)
  rw [← ampLp_norm (stationFlatSum_amplitudeSum s u hu), stationFlatSum_ampLpSum s u hu]
  change ‖∑ j ∈ s, v j‖ ^ 2 = _
  have hsum : ⟪∑ i ∈ s, v i, ∑ j ∈ s, v j⟫_ℂ = ∑ i ∈ s, ⟪v i, v i⟫_ℂ := by
    simp only [sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_eq_single_of_mem i hi]
    intro j hj hji
    exact (ampLp_inner (hu j hj) (hu i hi)).trans (ho j hj i hi hji)
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), hsum, RCLike.re_to_complex, Complex.re_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact ((norm_sq_eq_re_inner (𝕜 := ℂ) (v i)).symm).trans
    (congrArg (fun x : ℝ => x ^ 2) (ampLp_norm (hu i hi)))

/-- The ordinary square equals the sum of the diagonal positive-ray Fourier Grams. -/
theorem stationFlatSum_norm (c : Constants) (I : Band) (s : Finset ModeIndex) {F : Profile}
    (hF : ∀ j ∈ s, ContDiff ℝ ∞ (F j)) (hFc : ∀ j ∈ s, HasCompactSupport (F j)) :
    normAmp (stationFlatSum c I s F) ^ 2 = ∑ j ∈ s, 2 * (radialGram (F j) (F j)).re := by
  let u := fun j => modeAmp c I j (F j)
  have hu (j : ModeIndex) (_ : j ∈ s) : Amplitude (u j) := stationFlatMode_amplitude c I j (F j)
  change normAmp (Real.sqrt c.hbar • ∑ j ∈ s, u j) ^ 2 = _
  rw [stationFlatSum_normScaled c (stationFlatSum_amplitudeSum s u hu),
    stationFlatSum_normOrthogonal s u hu, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have h := stationFlatMode_pair c I j j (hF j hj) (hFc j hj) (hF j hj) (hFc j hj)
    change pairAmp (u j) (u j) = _ at h
    rw [pair_norm_sq (hu j hj), ite_eq_left rfl] at h
    have hr := congrArg Complex.re h
    simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.div_ofReal_re,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hr
    rw [hr]
    field_simp [c.quantum.ne']
  · intro i hi j hj hij
    change pairAmp (modeAmp c I i (F i)) (modeAmp c I j (F j)) = 0
    rw [stationFlatMode_pair c I i j (hF i hi) (hFc i hi) (hF j hj) (hFc j hj), ite_eq_right hij]

/-- The energy square equals the sum of the radial degree energies times `ℏ/2`. -/
theorem stationFlatSum_energy (c : Constants) (I : Band) (s : Finset ModeIndex) {F : Profile}
    (hF : ∀ j ∈ s, ContDiff ℝ ∞ (F j)) (hFc : ∀ j ∈ s, HasCompactSupport (F j))
    (hFs : ∀ j ∈ s, tsupport (F j) ⊆ Ioi 0) :
    normAmp (toEnergy c (stationFlatSum c I s F)) ^ 2 =
      (c.hbar / 2) * ∑ j ∈ s, degreeEnergy j.degree (F j) := by
  let u := fun j => toEnergy c (modeAmp c I j (F j))
  have hu (j : ModeIndex) (hj : j ∈ s) : Amplitude (u j) :=
    stationFlatMode_energy_amplitude c I j (hF j hj) (hFc j hj) (hFs j hj)
  rw [stationFlatSum_toEnergy]
  change normAmp (Real.sqrt c.hbar • ∑ j ∈ s, u j) ^ 2 = _
  rw [stationFlatSum_normScaled c (stationFlatSum_amplitudeSum s u hu),
    stationFlatSum_normOrthogonal s u hu, Finset.mul_sum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun j hj => ?_
    change c.hbar * normAmp (toEnergy c (modeAmp c I j (F j))) ^ 2 = _
    rw [stationFlatMode_energy c I j (hF j hj) (hFc j hj) (hFs j hj)]
    ring
  · intro i hi j hj hij
    exact stationFlatMode_energyOrthogonal c I hij
      (hF i hi) (hFc i hi) (hFs i hi) (hF j hj) (hFc j hj) (hFs j hj)

end QG.Scalar.Measurements.Stations
