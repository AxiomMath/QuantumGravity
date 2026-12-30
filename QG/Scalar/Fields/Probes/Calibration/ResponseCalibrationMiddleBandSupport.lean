import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledMiddleWick
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleCoordinate

/-! The original marked middle kernel is supported in its five assigned annuli. -/

noncomputable section
open MeasureTheory Set
open scoped BigOperators ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Scattering
open private indexedModeProbe_one_prod wickKernel_one_rep from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleProductBasis

variable {k l : ℕ}

/-- The product support in ordered outgoing and incoming mode coordinates. -/
def responseCalibrationMiddleBandSupport (s : Fin 5 → ℝ) (ω : Fin l ⊕ Fin k ≃ Fin 5) :
    Set (Modes l × Modes k) :=
  {z | (∀ t, z.1.1 t ∈ responseCalibrationBand (s (ω (.inl t)))) ∧
    (∀ t, z.2.1 t ∈ responseCalibrationBand (s (ω (.inr t))))}

theorem responseCalibration_middleBandSupport_measurable
    (s : Fin 5 → ℝ) (ω : Fin l ⊕ Fin k ≃ Fin 5) :
    MeasurableSet (responseCalibrationMiddleBandSupport s ω) := by
  suffices h : MeasurableSet
    ((⋂ t : Fin l, {z : Modes l × Modes k | z.1.1 t ∈ responseCalibrationBand (s (ω (.inl t)))}) ∩
    (⋂ t : Fin k, {z : Modes l × Modes k | z.2.1 t ∈ responseCalibrationBand (s (ω (.inr t)))})) by
    simpa only [responseCalibrationMiddleBandSupport, Set.ofPred_and, Set.ofPred_forall] using h
  refine (MeasurableSet.iInter fun t : Fin l => ?_).inter
    (MeasurableSet.iInter fun t : Fin k => ?_)
  · exact (measurableSet_Ico.preimage measurable_norm).preimage
      ((measurable_pi_apply t).comp measurable_fst.fst)
  · exact (measurableSet_Ico.preimage measurable_norm).preimage
      ((measurable_pi_apply t).comp measurable_snd.fst)

private theorem localColumn_zero_off_band (c : Constants) (g : Space3 → ℝ) (r s : ℝ)
    (pair : Bool) (mark : Option Bool) (b q : Space3) (d : Component)
    (hq : q ∉ responseCalibrationBand s) :
    responseCalibrationLocalColumn c g r s pair mark b d q = 0 := by
  change ‖q‖ ∉ Ico s (2*s) at hq
  funext p a
  simp [responseCalibrationLocalColumn, responseCalibrationIncident, hq]

/-- Each marked slot keeps the same band support. No full endpoint energy
bound enters the support of the Cartesian coefficient. -/
theorem responseCalibration_positionMiddleKernel_supported
    (c : Constants) (j : ℕ) (ρ μ : ℝ → ℝ) (g : Space3 → ℝ) (r t : ℝ)
    (s : Fin 3 → ℝ) (ω : Fin l ⊕ Fin k ≃ Fin 5)
    (mark : Fin 5 → Option Bool) (b : Space3) (z : Modes l × Modes k)
    (hz : z ∉ responseCalibrationMiddleBandSupport (responseCalibrationFiveScales t s) ω) :
    responseCalibrationPositionMiddleKernel c j ρ μ g r t s ω mark b z.1 z.2 = 0 := by
  classical
  let q (h : Fin 5) := Sum.elim (fun i => (z.1.1 i,z.1.2 i)) (fun i => (z.2.1 i,z.2.2 i)) (ω.symm h)
  let f (h : Fin 5) := responseCalibrationLocalColumn c g r (responseCalibrationFiveScales t s h)
    (decide (h.val < 2)) (mark h) b (q h).2 (q h).1
  let y (h : Fin 5) := responseCalibrationCommutingBranch (responseCalibrationRowSigns ω (.inr h)) (f h)
  have hBad : ∃ h, (q h).1 ∉ responseCalibrationBand (responseCalibrationFiveScales t s h) := by
    by_contra! h
    apply hz
    exact ⟨fun i => by simpa [q] using h (ω (.inl i)),
      fun i => by simpa [q] using h (ω (.inr i))⟩
  obtain ⟨h, hq⟩ := hBad
  have hf : f h = 0 := localColumn_zero_off_band c g r _ _ _ b _ _ hq
  have hy : y h = 0 := by
    dsimp only [y]
    rw [hf]
    have hZ := responseCalibration_commutingBranch_smul (responseCalibrationRowSigns ω (.inr h)) 0 (0 : Amp)
    simpa only [zero_smul, map_zero, ite_self] using hZ
  change pairAmp (f 0) (f 1) *
    responseCalibrationCubicValue c j ρ μ s (y 2) (y 3) (y 4) = 0
  fin_cases h
  · change f 0 = 0 at hf
    simp [hf, pairAmp]
  · change f 1 = 0 at hf
    simp [hf, pairAmp]
  · change y 2 = 0 at hy
    simp [hy, responseCalibrationCubicValue, spinTriple]
  · change y 3 = 0 at hy
    simp [hy, responseCalibrationCubicValue, spinTriple]
  · change y 4 = 0 at hy
    simp [hy, responseCalibrationCubicValue, spinTriple]

private theorem middle_probe_supported {J : Type*} {I : J → Type*} (e : ∀ j, I j → Amp)
    {n : ℕ} (P : Fin n → Σ j, I j) (s : Fin n → ℝ)
    (hs : ∀ t, ∀ᵐ q ∂volume, q ∉ responseCalibrationBand (s t) → e (P t).1 (P t).2 q = 0) :
    ∀ᵐ z ∂dm n, (∃ t, z.1 t ∉ responseCalibrationBand (s t)) →
      responseCalibrationIndexedModeProbe e 1 P z = 0 := by
  have hAll : ∀ᵐ z ∂dm n, ∀ t, z.1 t ∉ responseCalibrationBand (s t) →
      e (P t).1 (P t).2 (z.1 t) = 0 := by
    refine ae_all_iff.mpr fun t => ?_
    exact (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell n)))
      (ν := (Measure.count : Measure (Spins n)))).ae
      ((Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Space3)) t).ae (hs t))
  filter_upwards [hAll] with z hz
  rintro ⟨t, ht⟩
  rw [indexedModeProbe_one_prod e]
  apply Finset.prod_eq_zero (Finset.mem_univ t)
  simp [hz t ht]

/-- The undivided product probes have the same five-slot support as the
literal kernel when each basis amplitude has its assigned annular support. -/
theorem responseCalibration_wickKernel_supported {J : Type*} {I : J → Type*}
    (e : ∀ j, I j → Amp) (he : ∀ j a, Amplitude (e j a))
    (P : Fin k → Σ j, I j) (Q : Fin l → Σ j, I j) (s : Fin 5 → ℝ)
    (ω : Fin l ⊕ Fin k ≃ Fin 5)
    (hP : ∀ t, ∀ᵐ q ∂volume, q ∉ responseCalibrationBand (s (ω (.inr t))) →
      e (P t).1 (P t).2 q = 0)
    (hQ : ∀ t, ∀ᵐ q ∂volume, q ∉ responseCalibrationBand (s (ω (.inl t))) →
      e (Q t).1 (Q t).2 q = 0) :
    ∀ᵐ z ∂(dm l).prod (dm k), z ∉ responseCalibrationMiddleBandSupport s ω →
      (responseCalibrationWickKernel e he 1 P Q) z = 0 := by
  have h₁ := (Measure.quasiMeasurePreserving_fst (μ := dm l) (ν := dm k)).ae (middle_probe_supported e Q _ hQ)
  have h₂ := (Measure.quasiMeasurePreserving_snd (μ := dm l) (ν := dm k)).ae (middle_probe_supported e P _ hP)
  filter_upwards [wickKernel_one_rep e he P Q, h₁, h₂] with z h hQz hPz hz
  rw [h]
  change ¬ ((∀ t, z.1.1 t ∈ responseCalibrationBand (s (ω (.inl t)))) ∧
    (∀ t, z.2.1 t ∈ responseCalibrationBand (s (ω (.inr t))))) at hz
  push Not at hz
  by_cases hOut : ∀ t, z.1.1 t ∈ responseCalibrationBand (s (ω (.inl t)))
  · rw [hPz (hz hOut), mul_zero]
  · rw [hQz (not_forall.mp hOut), map_zero, zero_mul]

end QG.Scalar.Fields

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Removal Fields FittedTaylorWickSymmetry Canonical.BH.RegularFlow
open QG.Scalar.Geometry.Dirichlet

variable {j : ℕ} (c : Constants) (B : Assignment j) (L r : ℝ) (ε : Fin 3 → Bool)

theorem installedPositionMiddleLp_supported (hL : 0 < L) (hr : r ≠ 0)
    (mark : Fin 5 → Option Bool) (b : Space3) :
    let W := responseCalibrationMiddleBandSupport
      (responseCalibrationFiveScales (radius B.2.1) (radius ∘ B.2.2))
      (responseCalibrationInstalledSlots ε)
    ∀ᵐ z ∂(dm (Fintype.card (TrialNegativeSlots ε)+1)).prod (dm (Fintype.card (TrialPositiveSlots ε)+1)),
      z ∉ W → installedPositionMiddleLp c B L r ε hL hr mark b z = 0 := by
  intro W
  filter_upwards [(installedPositionMiddleKernel_memLp c B L r ε hL hr mark b).coeFn_toLp] with z hz
  intro hOff
  unfold installedPositionMiddleLp
  rw [hz]
  exact responseCalibration_positionMiddleKernel_supported c j (dyadicCut 0).rho step
    (patch L) r (radius B.2.1) (radius ∘ B.2.2) (responseCalibrationInstalledSlots ε) mark b z hOff

end QG.Scalar.Scattering.ParticleCalibration
