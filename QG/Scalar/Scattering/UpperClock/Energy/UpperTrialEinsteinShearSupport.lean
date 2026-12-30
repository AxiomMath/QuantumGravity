import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear
import QG.Scalar.Geometry.Normalization.Vacuum

/-! A Fourier ball on the two inputs gives a Fourier ball on the uncut
Einstein shear output. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Boson.WhiteSymbol Canonical.BH.RegularFlow
open QG.Scalar.Geometry
open private trialEinsteinStrongSymbol from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear
open private frameCoordinates frameCoordinates_ae coordinates_weighted_ae
  from QG.Scalar.Geometry.Dirichlet.PhaseRiesz

private theorem trialTail_real (R : ℝ) (v : realFrameSpace) :
    RealSection ({k : Space3 | R < ‖k‖}.indicator (frameRep v)) := by
  let U := {k : Space3 | R < ‖k‖}
  have hU : MeasurableSet U := measurableSet_lt measurable_const measurable_norm
  have hv := frameRep_real v
  refine ⟨⟨fun a => ?_, ?_⟩, ?_⟩
  · convert (hv.1.1 a).indicator hU.nullMeasurableSet using 1
    funext k
    change (U.indicator (frameRep v) k) a = U.indicator (fun p => frameRep v p a) k
    by_cases hk : k ∈ U <;> simp [indicator_of_mem, indicator_of_notMem, hk]
  · filter_upwards [hv.1.2] with k hk
    change Screen k (U.indicator (frameRep v) k)
    by_cases hm : k ∈ U
    · simpa only [indicator_of_mem hm] using hk
    · rw [indicator_of_notMem hm]
      exact screen_zero k
  · filter_upwards [hv.2] with k hk
    have hn : -k ∈ U ↔ k ∈ U := by simp [U]
    change realMate (U.indicator (frameRep v)) k = U.indicator (frameRep v) k
    funext a
    by_cases hm : k ∈ U
    · simpa only [realMate, indicator_of_mem hm, indicator_of_mem (hn.mpr hm)]
        using congrFun hk a
    · simp [realMate, indicator_of_notMem hm, indicator_of_notMem (mt hn.mp hm)]

private theorem trialTail_inner (R : ℝ) (w t : realFrameSpace)
    (ht : frameRep t =ᵐ[volume] {k : Space3 | R < ‖k‖}.indicator (frameRep w)) :
    ⟪w, t⟫_ℝ = ⟪t, t⟫_ℝ := by
  rw [realFrame_inner_rep, realFrame_inner_rep, realFrame_pair_congr EventuallyEq.rfl ht,
    realFrame_pair_congr ht ht]
  congr 1
  apply integral_congr_ae
  refine .of_forall fun k => ?_
  by_cases hk : k ∈ {k : Space3 | R < ‖k‖}
  · simp [indicator_of_mem hk]
  · simp [indicator_of_notMem hk]

theorem trialEinsteinStrongRiesz_support (c : Constants) {R S : ℝ} (u v : realFrameSpace)
    (hu : ∀ᵐ k ∂volume, R < ‖k‖ → frameRep u k = 0)
    (hv : ∀ᵐ k ∂volume, S < ‖k‖ → frameRep v k = 0) :
    ∀ᵐ k ∂volume, R + S < ‖k‖ → frameRep (trialEinsteinStrongRiesz c u v) k = 0 := by
  let U := {k : Space3 | R + S < ‖k‖}
  let w := trialEinsteinStrongRiesz c u v
  let f := U.indicator (frameRep w)
  let t := realFrameOfAmp f (trialTail_real (R + S) w)
  have ht : frameRep t =ᵐ[volume] f := realFrameOfAmp_rep _ _
  have hz (a : Spins 3) : (∫ p, spinTriple (a 0) (a 1) (a 2)
      (fun k => trialEinsteinStrongSymbol c k a) (frameRep u) (frameRep v) (frameRep t) p) = 0 := by
    rw [← integral_zero (α := Space3 × Space3) (G := ℂ)]
    apply integral_congr_ae
    filter_upwards [(plane_leg_quasiMeasurePreserving 0).ae hu,
      (plane_leg_quasiMeasurePreserving 1).ae hv,
      (plane_leg_quasiMeasurePreserving 2).ae ht] with p hp hq hr
    change (R < ‖p.1‖ → frameRep u p.1 = 0) at hp
    change (S < ‖p.2‖ → frameRep v p.2 = 0) at hq
    change frameRep t (-p.1 - p.2) = f (-p.1 - p.2) at hr
    by_cases hp' : R < ‖p.1‖
    · simp [spinTriple, hp hp']
    by_cases hq' : S < ‖p.2‖
    · simp [spinTriple, hq hq']
    have hb : ‖-p.1 - p.2‖ ≤ R + S := by
      rw [show -p.1 - p.2 = -(p.1 + p.2) by abel, norm_neg]
      exact (norm_add_le _ _).trans (add_le_add (le_of_not_gt hp') (le_of_not_gt hq'))
    have hn : -p.1 - p.2 ∉ U := not_lt.mpr hb
    have hz : f (-p.1 - p.2) = 0 := indicator_of_notMem hn _
    simp [spinTriple, hr, hz]
  have hwt : ⟪w, t⟫_ℝ = 0 := by
    simp [w, trialEinsteinStrongRiesz_inner, hz]
  have he : t = 0 := by
    rw [trialTail_inner (R + S) w t ht, real_inner_self_eq_norm_sq] at hwt
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hwt)
  have hzero : f =ᵐ[volume] 0 := ht.symm.trans <| he ▸ realFrame_rep_zero
  filter_upwards [hzero] with k hk hk'
  change f k = (0 : Fibre) at hk
  simpa only [f, w, indicator_of_mem (show k ∈ U from hk')] using hk

theorem trialStrongWhiteInput_support {R : ℝ} {y : Amp} (hy : X 2 y)
    (hs : ∀ᵐ k ∂volume, R < ‖k‖ → y k = 0) :
    ∀ᵐ k ∂volume, R < ‖k‖ → frameRep (trialStrongWhiteInput (coordinates 2 y)) k = 0 := by
  rw [trialStrongWhiteInput_coordinates hy]
  filter_upwards [shift_rep hy, hs, (Measure.measurePreserving_neg
    (volume : Measure Space3)).quasiMeasurePreserving.ae hs] with k hk h₁ h₂ hr
  have h₂' := h₂ (show R < ‖-k‖ by simpa only [norm_neg] using hr)
  rw [hk]
  funext a
  simp [shiftAmp, rotateScalar, undoScalar, signAmp, realMate, xWeight, weightedAmp, h₁ hr, h₂']

theorem trialEinsteinInverse_support (c : Constants) {R : ℝ} {y : Amp} (hR : 0 ≤ R)
    (hy : X 2 y) (hs : ∀ᵐ k ∂volume, R < ‖k‖ → y k = 0) :
    ∀ᵐ k ∂volume, R + R < ‖k‖ → trialEinsteinInverse c y k = 0 := by
  let u := trialStrongWhiteInput (coordinates 2 y)
  have hu := trialStrongWhiteInput_support hy hs
  filter_upwards [hs, trialEinsteinStrongRiesz_support c u u hu hu] with k hk hp hr
  have hr' : R < ‖k‖ := by linarith
  funext a
  simp [trialEinsteinInverse, trialEnergyConfiguration, weightedAmp, configuration, undoScalar,
    hk hr', hp hr, u]

theorem trialEinsteinInverse_smoothEnergy (c : Constants) {R : ℝ} {y : Amp} (hR : 0 ≤ R)
    (hy : X 2 y) (hs : ∀ᵐ k ∂volume, R < ‖k‖ → y k = 0) :
    SmoothEnergy (trialEinsteinInverse c y) := by
  let z := trialEinsteinInverse c y
  have hX := (trialEinsteinInverse_coordinates c hy).1
  have hA : Amplitude z := by
    have he : xWeight 0 z = z := by
      funext k
      simp [xWeight, weightedAmp]
    have h₀ := (lower_X (by decide : 0 ≤ 2) hX).1
    change Amplitude (xWeight 0 z) at h₀
    rwa [he] at h₀
  have hz := trialEinsteinInverse_support c hR hy hs
  intro m
  refine ⟨fun a => ?_, ?_⟩
  · refine (hA.1 a).of_le_mul (c := (Real.sqrt (1 + (R + R) ^ 2)) ^ m) ?_ ?_
    · change AEStronglyMeasurable (fun k => bracket k ^ m • z k a) volume
      have hM : Measurable (fun k : Space3 => bracket k ^ m) := by unfold bracket; fun_prop
      exact hM.aestronglyMeasurable.smul (hA.1 a).aestronglyMeasurable
    · filter_upwards [hz] with k hk
      by_cases hle : ‖k‖ ≤ R + R
      · have hB : bracket k ≤ Real.sqrt (1 + (R + R) ^ 2) :=
          Real.sqrt_le_sqrt (by gcongr)
        change ‖bracket k ^ m • z k a‖ ≤ _
        have hb₀ : 0 ≤ bracket k := Real.sqrt_nonneg _
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hb₀ _)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hB _) (norm_nonneg _)
      · simp [xWeight, weightedAmp, z, hk (lt_of_not_ge hle)]
  · filter_upwards [hA.2] with k hk
    change Screen k ((bracket k ^ m : ℝ) • z k)
    have he : ((bracket k ^ m : ℝ) : ℂ) • z k = (bracket k ^ m : ℝ) • z k := by
      funext a
      simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [← he]
    exact screen_smul ((bracket k ^ m : ℝ) : ℂ) hk

private theorem trialStrongChart_norm {z : Amp} (hz : X 2 z) :
    xNorm 2 z ≤ ‖frameCoordinates‖ * ‖coordinates 2 z‖ := by
  have he : ampLp (xWeight 2 z) = frameCoordinates (coordinates 2 z) := by
    apply frameRep_ext
    exact (frameRep_ampLp hz).trans ((frameCoordinates_ae _).trans (coordinates_weighted_ae hz)).symm
  rw [xNorm, ← ampLp_norm hz, he]
  exact frameCoordinates.le_opNorm _

theorem trialEinsteinInverse_eventually_inBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Constants) {r : ℝ} (hr : 0 < r) (L : E →L[ℝ] Phase) (y : E → Amp)
    (h : ∀ᶠ u in 𝓝 0, X 2 (y u) ∧ coordinates 2 (y u) = L u) :
    ∀ᶠ u in 𝓝 0, inBall r (trialEinsteinInverse c (y u)) := by
  let f (u : E) := L u - trialEinsteinStrongShear c (L u) (L u)
  have hF : Continuous f := L.continuous.sub <|
    ((trialEinsteinStrongShear c).continuous.comp L.continuous).clm_apply L.continuous
  have hf : f 0 = 0 := by simp [f]
  have hnorm : Continuous (fun u => ‖frameCoordinates‖ * ‖f u‖) :=
    continuous_const.mul hF.norm
  have hb : ∀ᶠ u in 𝓝 0, ‖frameCoordinates‖ * ‖f u‖ < r := by
    apply hnorm.continuousAt.eventually_lt continuousAt_const
    simpa only [hf, norm_zero, mul_zero] using hr
  filter_upwards [h, hb] with u hu hbu
  obtain ⟨huX, he⟩ := trialEinsteinInverse_coordinates c hu.1
  refine ⟨huX, (trialStrongChart_norm huX).trans_lt ?_⟩
  rwa [he, hu.2]

end QG.Scalar.Scattering
