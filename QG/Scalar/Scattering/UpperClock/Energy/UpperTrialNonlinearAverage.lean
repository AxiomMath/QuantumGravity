import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearPosition
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellDensity
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianPairing
import QG.Scalar.Scattering.Delay.DelayFourierLp

/-! Absolute position integrability and the normalized common-total pairing. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set Metric
open scoped Classical Topology InnerProductSpace ComplexConjugate FourierTransform

namespace QG.Scalar.Scattering
open ScalarModel
open private trialPhaseIntegral_eq from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFourierDelta
open private trialFourierScale from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedFourier
open private unlocalizedPair localizedPair from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearPosition
open private measurable_cis_delay norm_cis_delay cis_add_delay from
  QG.Scalar.Scattering.Delay.DelayPairPosition
private theorem trial_conj_cis (t : ℝ) : conj (cis t) = cis (-t) := by
  simp [cis, ← Complex.exp_conj]

private def trialRawFourier (f : Space3 → ℂ) (b : Space3) : ℂ :=
  ∫ k, cis ⟪b,k⟫_ℝ * f k

private theorem trialRawFourier_memLp {f : Space3 → ℂ}
    (hi : Integrable f) (h₂ : MemLp f 2 volume) :
    MemLp (trialRawFourier f) 2 volume := by
  have hF : MemLp (𝓕⁻ f) 2 volume :=
    (Lp.memLp (𝓕⁻ h₂.toLp)).ae_eq (fourierInv_Lp_ae hi h₂)
  let a : ℝ := (2 * Real.pi)⁻¹
  have ha : a ≠ 0 := by positivity
  have hm : MemLp (𝓕⁻ f) 2 ((volume : Measure Space3).map (a • ·)) := by
    rw [map_addHaar_smul volume ha]
    exact hF.smul_measure ENNReal.ofReal_ne_top
  refine (hm.comp_of_map (measurable_const_smul a).aemeasurable).ae_eq ?_
  exact Eventually.of_forall fun b => (trialPhaseIntegral_eq f b).symm

private theorem trialPhase_continuous_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {F : X → ℂ} (hF : Integrable F μ) {p : X → Space3}
    (hp : Measurable p) :
    Continuous (fun b : Space3 => ∫ z, cis ⟪b,p z⟫_ℝ * F z ∂μ) ∧
      ∀ b : Space3, ‖∫ z, cis ⟪b,p z⟫_ℝ * F z ∂μ‖ ≤ ∫ z, ‖F z‖ ∂μ := by
  constructor
  · refine continuous_of_dominated (bound := fun z => ‖F z‖) ?_ ?_ hF.norm ?_
    · intro b
      exact (measurable_cis_delay (by fun_prop)).aestronglyMeasurable.mul hF.aestronglyMeasurable
    · exact fun _ => Eventually.of_forall fun _ => by simp [norm_cis_delay]
    · exact Eventually.of_forall fun _ => by unfold cis; fun_prop
  · intro b
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (Eventually.of_forall fun _ => by simp [norm_cis_delay]))

private def trialTaperedAmplitude (c : Constants) (θ : Space3 → ℝ)
    (x : Space3 → ℂ) (k : Space3) : ℂ :=
  (θ k : ℂ) * (Real.sqrt (c.hbar * ‖k‖) : ℂ) * x k

private theorem trialUnlocalizedPair_integrable (c : Constants) {θ : Space3 → ℝ}
    (hθc : Continuous θ) {x y : Space3 → ℂ} (hx : Continuous x) (hy : Continuous y)
    (hxs : HasCompactSupport x) (hys : HasCompactSupport y) (d e : Component) :
    Integrable (fun b : Space3 => ∫ z : Space3 × Space3,
      cis ⟪b,z.2-z.1⟫_ℝ * unlocalizedPair c θ d e x y z) := by
  let f := trialTaperedAmplitude c θ x
  let h := trialTaperedAmplitude c θ y
  have hf : Continuous f := by unfold f trialTaperedAmplitude; fun_prop
  have hh : Continuous h := by unfold h trialTaperedAmplitude; fun_prop
  have hfs : HasCompactSupport f := hxs.mul_left
  have hhs : HasCompactSupport h := hys.mul_left
  have hf₂ := trialRawFourier_memLp (hf.integrable_of_hasCompactSupport hfs)
    (hf.memLp_of_hasCompactSupport hfs (p := 2))
  have hh₂ := trialRawFourier_memLp (hh.integrable_of_hasCompactSupport hhs)
    (hh.memLp_of_hasCompactSupport hhs (p := 2))
  have hconj : MemLp (fun b => conj (trialRawFourier f b)) 2 volume := by
    exact hf₂.norm.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable hf₂.aestronglyMeasurable)
      (Eventually.of_forall fun b => by simp)
  let δ : ℂ := if d = e then 1 else 0
  refine ((hconj.integrable_mul hh₂).const_mul δ).congr (Eventually.of_forall fun b => ?_)
  change δ * (conj (trialRawFourier f b) * trialRawFourier h b) = _
  unfold trialRawFourier
  rw [← integral_conj, ← integral_prod_mul, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    have hp : cis ⟪b,z.2-z.1⟫_ℝ = cis ⟪b,z.2⟫_ℝ * cis (-⟪b,z.1⟫_ℝ) := by
      rw [inner_sub_right, sub_eq_add_neg, cis_add_delay]
    simp only [unlocalizedPair, f, h, trialTaperedAmplitude, map_mul, Complex.conj_ofReal,
      trial_conj_cis, hp, Complex.ofReal_mul]
    by_cases hde : d = e
    · simp [δ, hde]; ring
    · simp [δ, hde]

private theorem trialFourierAverage_shell_incoming (m n : ℕ)
    {F : Shell (m+1) × Shell (n+1) → ℂ}
    (hF : Continuous F) (hK : HasCompactSupport F)
    (hPos : Integrable (fun b : Space3 => ∫ z : Shell (m+1) × Shell (n+1),
      cis ⟪b, (∑ j, z.2 j) - ∑ i, z.1 i⟫_ℝ * F z)) :
    (trialFourierScale^2 : ℂ) * (∫ b : Space3, ∫ z : Shell (m+1) × Shell (n+1),
      cis ⟪b, (∑ j, z.2 j) - ∑ i, z.1 i⟫_ℝ * F z) =
      ∫ z : Space3 × (Shell m × Shell n),
        F (trialWaveVectorChart m (z.1,z.2.1),trialWaveVectorChart n (z.1,z.2.2)) := by
  let I (b : Space3) := ∫ z : Shell (m+1) × Shell (n+1),
    cis ⟪b, (∑ j, z.2 j) - ∑ i, z.1 i⟫_ℝ * F z
  let O (b : Space3) := ∫ z : Shell (m+1) × Shell (n+1),
    cis ⟪b, (∑ i, z.1 i) - ∑ j, z.2 j⟫_ℝ * F z
  have heq (b) : I (-b) = O b := by
    unfold I O
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      dsimp only
      rw [inner_neg_left, ← inner_neg_right, neg_sub]
  have hneg := measurePreserving_neg (volume : Measure Space3)
  have hInt : Integrable O := by
    change Integrable I at hPos
    exact (hneg.integrable_comp_of_integrable hPos).congr (Eventually.of_forall heq)
  have hI : (∫ b, I b) = ∫ b, O b := by
    rw [← hneg.integral_comp (MeasurableEquiv.neg Space3).measurableEmbedding I]
    exact integral_congr_ae (Eventually.of_forall fun b => heq b)
  have : IsFiniteMeasureOnCompacts (volume : Measure (Shell (m+1))) :=
    inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure (Fin (m+1) → Space3)))
  have : IsFiniteMeasureOnCompacts (volume : Measure (Shell (n+1))) :=
    inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure (Fin (n+1) → Space3)))
  have : SFinite (volume : Measure (Shell (n+1))) := inferInstanceAs (SFinite (volume : Measure (Fin (n+1) → Space3)))
  have hi : Integrable F := hF.integrable_of_hasCompactSupport hK
  change (trialFourierScale^2 : ℂ) * (∫ b, I b) = _
  rw [hI]
  change (trialFourierScale^2 : ℂ) * (∫ b : Space3, ∫ z : Shell (m+1) × Shell (n+1),
    cis ⟪b, (∑ i, z.1 i) - ∑ j, z.2 j⟫_ℝ * F z
      ∂(volume : Measure (Shell (m+1))).prod volume) = _
  rw [trialFourierAverage_shell m n F hi hInt (trialShellDifferenceDensity_continuousAt m n hF hK)]
  rw [Complex.real_smul, ← mul_assoc]
  suffices (trialFourierScale^2 : ℂ) * ((2 * Real.pi)^3 : ℝ) = 1 by rw [this, one_mul]; rfl
  norm_cast
  have hπ : 0 < 2 * Real.pi := by positivity
  rw [trialFourierScale, pow_two, ← Real.rpow_add hπ,
    show -(3 : ℝ) / 2 + -(3 : ℝ) / 2 = -(3 : ℝ) by norm_num,
    Real.rpow_neg hπ.le, Real.rpow_ofNat]
  exact inv_mul_cancel₀ (pow_pos hπ 3).ne'

variable {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθm : Measurable θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hS : HasCompactSupport θ')
variable {n : ℕ} (ε : Fin n → Bool)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => TrialColumnSpace) ℂ)

local notation "r" => Fintype.card (TrialNegativeSlots ε)
local notation "s" => Fintype.card (TrialPositiveSlots ε)
open private trialSignedScalar from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialPolarization

/-- The position entry on tensor-product test labels, using the actual
position-space Fourier normalization for the unlocalized pair. -/
def trialLocalizedNonlinearPosition (c : Constants) (d : Spins (r+2)) (e : Spins (s+2))
    (x : Fin (r+2) → Space3 → ℂ) (y : Fin (s+2) → Space3 → ℂ) (b : Space3) : ℂ :=
  (trialFourierScale^2 : ℂ) *
    ((∫ z : Space3 × Space3, cis ⟪b,z.2-z.1⟫_ℝ * unlocalizedPair c θ (d 0) (e 0) (x 0) (y 0) z) *
      (∫ z : Space3 × Space3, cis ⟪b,z.2-z.1⟫_ℝ * localizedPair c g θ θ' (d 1) (e 1) (x 1) (y 1) z) *
      A (fun i => ∫ k : Space3, (trialSignedTail ε x y i k * cis ⟪b,k⟫_ℝ) •
        trialTaylorColumn hg hθm hθ'm hθ hθ' hS c (trialSignedTail ε d e i) k))

/-- The position average is absolutely integrable on continuous compact
test labels. Its value is precisely the Cartesian density on the common
total in Lebesgue measure, with the physical Fourier factor cancelled. -/
theorem trialNonlinearDensity_average {D : Set Space3}
    (hgi : Integrable g) (hθc : Continuous θ) (hD : IsCompact D) (hSupp : Function.support θ' ⊆ D)
    {R : ℝ} (hR : 0 ≤ R) (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)
    (hA : ∀ i, TrialSlotEigen A i (ε i)) (c : Constants) (d : Spins (r+2)) (e : Spins (s+2))
    (x : Fin (r+2) → Space3 → ℂ) (y : Fin (s+2) → Space3 → ℂ)
    (hx : ∀ i, Continuous (x i)) (hy : ∀ i, Continuous (y i))
    (hxs : ∀ i, HasCompactSupport (x i)) (hys : ∀ i, HasCompactSupport (y i)) :
    Integrable (trialLocalizedNonlinearPosition hg hθm hθ'm hθ hθ' hS ε A c d e x y) ∧
    (∫ b, trialLocalizedNonlinearPosition hg hθm hθ'm hθ hθ' hS ε A c d e x y b) =
      ∫ z : Space3 × (Shell (r+1) × Shell (s+1)),
        trialNonlinearDensity hg hθm hθ'm hθ hθ' hS ε A c d e x y
          (trialWaveVectorChart (r+1) (z.1,z.2.1),trialWaveVectorChart (s+1) (z.1,z.2.2)) := by
  let F := trialNonlinearDensity hg hθm hθ'm hθ hθ' hS ε A c d e x y
  let V := localizedPair c g θ θ' (d 1) (e 1) (x 1) (y 1)
  let T (k : Shell n) :=
    (∏ i, trialSignedScalar (ε i) (trialSignedTail ε x y i (k i))) *
      trialLocalizedTaylorCoeff hg hθm hθ'm hθ hθ' hS A c (trialSignedTail ε d e) k
  let p (k : Shell n) := ∑ i, if ε i then k i else -k i
  have hTail (i) : Continuous (trialSignedTail ε x y i) := by
    unfold trialSignedTail
    cases (trialSignedSlots ε).symm i
    · exact hx _
    · exact hy _
  have hTailI (i) : Integrable (trialSignedTail ε x y i) := by
    unfold trialSignedTail
    cases (trialSignedSlots ε).symm i
    · exact (hx _).integrable_of_hasCompactSupport (hxs _)
    · exact (hy _).integrable_of_hasCompactSupport (hys _)
  have hVc : Continuous V := by
    have hG := trialLocalizedGram_continuous hg hgi hθc hθ'm hD hSupp hθ hθ' (d 1) (e 1)
    unfold V localizedPair
    fun_prop
  have hVk : HasCompactSupport V := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : Space3) R).prod (isCompact_closedBall (0 : Space3) R))
    intro z hz
    have hG : trialLocalizedGram g θ θ' z.1 z.2 (d 1) (e 1) ≠ 0 :=
      fun h => hz (by simp [V, localizedPair, h])
    have h1 := hIn z.1 (fun h => hG (trialLocalizedGram_zero_left g θ θ' h z.2 _ _))
    have h2 := hIn z.2 (fun h => hG (trialLocalizedGram_zero_right g θ θ' z.1 h _ _))
    exact ⟨by simpa [mem_closedBall, dist_zero_right] using h1,
      by simpa [mem_closedBall, dist_zero_right] using h2⟩
  have hTc : Continuous T := by
    refine (continuous_finsetProd _ fun i _ => ?_).mul
      (trialLocalizedTaylorCoeff_continuous hg hθm hθ'm hθ hθ' hS A hgi hθc c (trialSignedTail ε d e))
    have hi : Continuous (fun k : Shell n => trialSignedTail ε x y i (k i)) :=
      (hTail i).comp (continuous_apply i)
    cases ε i <;> simp only [trialSignedScalar]
    · exact Complex.continuous_conj.comp hi
    · exact hi
  have hTk : HasCompactSupport T :=
    (trialLocalizedTaylorCoeff_hasCompactSupport hg hθm hθ'm hθ hθ' hS A c
      (trialSignedTail ε d e) hR hIn).mul_left
  have hp : Measurable p := by
    unfold p
    refine Finset.measurable_sum _ fun i _ => ?_
    split <;> fun_prop
  have : IsFiniteMeasureOnCompacts (volume : Measure (Shell n)) :=
    inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure (Fin n → Space3)))
  obtain ⟨hVmeas, hVbound⟩ := trialPhase_continuous_bound volume
    (hVc.integrable_of_hasCompactSupport hVk) (p := fun z => z.2-z.1) (by fun_prop)
  obtain ⟨hTmeas, hTbound⟩ := trialPhase_continuous_bound volume
    (hTc.integrable_of_hasCompactSupport hTk) hp
  have hFc : Continuous F := by
    have hK := trialLocalizedNonlinearCoeff_continuous hg hθm hθ'm hθ hθ' hS ε A
      hgi hθc hD hSupp c d e
    unfold F trialNonlinearDensity
    exact ((Complex.continuous_conj.comp
      (continuous_finsetProd _ fun i _ => (hx i).comp ((continuous_apply i).comp continuous_fst))).mul
        hK).mul (continuous_finsetProd _ fun i _ => (hy i).comp ((continuous_apply i).comp continuous_snd))
  have hFk : HasCompactSupport F := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : Shell (r+2)) R).prod (isCompact_closedBall (0 : Shell (s+2)) R))
    intro z hz
    have hs := trialLocalizedNonlinearCoeff_support hg hθm hθ'm hθ hθ' hS ε A c d e z.1 z.2
      (fun h => hz (by simp [F, trialNonlinearDensity, h]))
    constructor <;> rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
    · exact fun i => hIn _ (hs.1 i)
    · exact fun i => hIn _ (hs.2 i)
  let U (b : Space3) := ∫ z : Space3 × Space3, cis ⟪b,z.2-z.1⟫_ℝ *
    unlocalizedPair c θ (d 0) (e 0) (x 0) (y 0) z
  have hU := trialUnlocalizedPair_integrable c hθc (hx 0) (hy 0) (hxs 0) (hys 0) (d 0) (e 0)
  have hZ := hVmeas.mul hTmeas
  have hb (b : Space3) : ‖(∫ z, cis ⟪b,z.2-z.1⟫_ℝ * V z) *
      (∫ k, cis ⟪b,p k⟫_ℝ * T k)‖ ≤ (∫ z, ‖V z‖) * (∫ k, ‖T k‖) := by
    rw [norm_mul]
    exact mul_le_mul (hVbound b) (hTbound b) (norm_nonneg _)
      (integral_nonneg fun _ => norm_nonneg _)
  let G (b : Space3) := ∫ z : Shell (r+2) × Shell (s+2),
    cis ⟪b,(∑ i, z.2 i) - ∑ j, z.1 j⟫_ℝ * F z
  have hG (b : Space3) : G b =
      U b * ((∫ z, cis ⟪b,z.2-z.1⟫_ℝ * V z) * (∫ k, cis ⟪b,p k⟫_ℝ * T k)) := by
    unfold G F
    rw [← trialNonlinearDensity_position hg hθm hθ'm hθ hθ' hS ε A hgi hθc hIn
      hA c d e x y (fun i => (hx i).measurable) (fun i => (hy i).measurable)
      (fun i => (hx i).integrable_of_hasCompactSupport (hxs i))
      (fun i => (hy i).integrable_of_hasCompactSupport (hys i)) b]
    rw [trialLocalizedTaylorCoeff_position hg hθm hθ'm hθ hθ' hS hgi hθc hIn c
      (trialSignedTail ε d e) hA (trialSignedTail ε x y) (fun i => (hTail i).measurable) hTailI,
      mul_assoc]
  have hGi : Integrable G :=
    (hU.mul_bdd hZ.aestronglyMeasurable (Eventually.of_forall hb)).congr
      (Eventually.of_forall fun b => (hG b).symm)
  have hPos (b : Space3) : trialLocalizedNonlinearPosition hg hθm hθ'm hθ hθ' hS ε A c d e x y b =
      (trialFourierScale^2 : ℂ) * G b := by
    unfold trialLocalizedNonlinearPosition
    rw [trialNonlinearDensity_position hg hθm hθ'm hθ hθ' hS ε A hgi hθc hIn hA c d e x y
      (fun i => (hx i).measurable) (fun i => (hy i).measurable)
      (fun i => (hx i).integrable_of_hasCompactSupport (hxs i))
      (fun i => (hy i).integrable_of_hasCompactSupport (hys i))]
  refine ⟨(hGi.const_mul _).congr (Eventually.of_forall fun b => (hPos b).symm), ?_⟩
  simp_rw [hPos]
  rw [integral_const_mul]
  exact trialFourierAverage_shell_incoming (r+1) (s+1) hFc hFk hGi

private theorem trialProduct_memLp {j : ℕ} (x : Fin j → Space3 → ℂ)
    (hx : ∀ i, Continuous (x i)) (hxs : ∀ i, HasCompactSupport (x i)) :
    MemLp (fun k : Shell j => ∏ i, x i (k i)) 2 volume := by
  have : IsFiniteMeasureOnCompacts (volume : Measure (Shell j)) :=
    inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure (Fin j → Space3)))
  apply Continuous.memLp_of_hasCompactSupport
  · exact continuous_finsetProd _ fun i _ => (hx i).comp (continuous_apply i)
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi hxs)
    intro k hk
    refine Set.mem_pi.mpr fun i _ => subset_closure ?_
    exact fun hh => hk (Finset.prod_eq_zero (Finset.mem_univ i) hh)

/-- The actual bounded zero-time row quantizes the localized signed
position entry on continuous compact product tests. -/
theorem trialLocalizedNonlinearCartesian_pairing {D : Set Space3}
    (hgi : Integrable g) (hθc : Continuous θ) (hD : IsCompact D) (hSupp : Function.support θ' ⊆ D)
    {R C : ℝ} (hR : 0 ≤ R) (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)
    (hA : ∀ i, TrialSlotEigen A i (ε i)) (c : Constants) (d : Spins (r+2)) (e : Spins (s+2))
    (x : Fin (r+2) → Space3 → ℂ) (y : Fin (s+2) → Space3 → ℂ)
    (hx : ∀ i, Continuous (x i)) (hy : ∀ i, Continuous (y i))
    (hxs : ∀ i, HasCompactSupport (x i)) (hys : ∀ i, HasCompactSupport (y i))
    (hC : ∀ z : Shell (r+2) × Shell (s+2),
      ‖trialLocalizedNonlinearCoeff hg hθm hθ'm hθ hθ' hS ε A c d e z.1 z.2‖ ≤ C) :
    let K (z : Shell (r+2) × Shell (s+2)) :=
      trialLocalizedNonlinearCoeff hg hθm hθ'm hθ hθ' hS ε A c d e z.1 z.2
    let hK := trialLocalizedNonlinearCoeff_continuous hg hθm hθ'm hθ hθ' hS ε A hgi hθc hD hSupp c d e
    let hs {z} (hz : K z ≠ 0) :=
      let h := trialLocalizedNonlinearCoeff_support hg hθm hθ'm hθ hθ' hS ε A c d e z.1 z.2 hz
      ⟨fun i => hIn _ (h.1 i), fun i => hIn _ (h.2 i)⟩
    ⟪(trialProduct_memLp x hx hxs).toLp,
      spatialTrialCartesianRow c (m := r+1) (n := s) hR hK.measurable hC
        (fun {z} hz => hs (z := z) hz) 0 (trialProduct_memLp y hy hys).toLp⟫_ℂ =
      ∫ b, trialLocalizedNonlinearPosition hg hθm hθ'm hθ hθ' hS ε A c d e x y b := by
  dsimp only
  have hu : Continuous (fun k : Shell (s+2) => ∏ i, y i (k i)) :=
    continuous_finsetProd _ fun i _ => (hy i).comp (continuous_apply i)
  have hv : Continuous (fun k : Shell (r+2) => ∏ i, x i (k i)) :=
    continuous_finsetProd _ fun i _ => (hx i).comp (continuous_apply i)
  have hK := trialLocalizedNonlinearCoeff_continuous hg hθm hθ'm hθ hθ' hS ε A hgi hθc hD hSupp c d e
  have hs {z : Shell (r+2) × Shell (s+2)}
      (hz : trialLocalizedNonlinearCoeff hg hθm hθ'm hθ hθ' hS ε A c d e z.1 z.2 ≠ 0) :
      (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R) := by
    have h := trialLocalizedNonlinearCoeff_support hg hθm hθ'm hθ hθ' hS ε A c d e z.1 z.2 hz
    exact ⟨fun i => hIn _ (h.1 i), fun i => hIn _ (h.2 i)⟩
  exact (spatialTrialCartesianRow_pairing c hR hK hC hs hu hv
    (trialProduct_memLp y hy hys) (trialProduct_memLp x hx hxs)).trans
      (trialNonlinearDensity_average hg hθm hθ'm hθ hθ' hS ε A hgi hθc hD hSupp
        hR hIn hA c d e x y hx hy hxs hys).2.symm

end QG.Scalar.Scattering
