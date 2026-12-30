import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedJets

/-! Exact Fourier representatives of the Galerkin rates supply the
integrability, differentiability and endpoint inputs of tame interpolation. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cylinderWeightedMode_measurable from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxDevelopedSourceBudget
open private exists_integrable_carrierReachedJet_mode from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedJets
open private carrierOrderedJetNorm_nonneg from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierJetTame

private local instance carrierCutJetPeriod : Fact (0 < (2 * Real.pi : ℝ)) := ⟨by positivity⟩

private abbrev cutJetMeasure : Measure (CarrierPhase × Space3) := carrierPhaseProbability.prod volume

/-- The explicit representative of the cut has pointwise angular
support and is almost everywhere equal to the Galerkin projection. -/
def carrierCutJetDensity (n : ℕ) (v : CylinderL2) : ModeDensity :=
  fun l k => (cylinderCutSet n).indicator (⇑v) (l,k)

def carrierCutJetModes (n : ℕ) : Finset ℤ := Finset.Icc (-(n : ℤ)) (n : ℤ)

theorem carrierCutJetDensity_ae (n : ℕ) (v : CylinderL2) :
    (fun p : PhaseFrequency => carrierCutJetDensity n v p.1 p.2) =ᵐ[phaseFrequencyMeasure]
      (cylinderCut n v : PhaseFrequency → ℂ) :=
  (cylinderCut_ae n v).symm

theorem carrierCutJetDensity_measurable (n : ℕ) (v : CylinderL2) (l : ℤ) :
    Measurable (carrierCutJetDensity n v l) :=
  ((Lp.stronglyMeasurable v).measurable.indicator (cylinderCutSet_measurable n)).comp
    (measurable_const.prodMk measurable_id)

theorem carrierCutJetDensity_support (n : ℕ) (v : CylinderL2) :
    ∀ l ∉ carrierCutJetModes n, carrierCutJetDensity n v l = 0 := by
  intro l hl
  funext k
  apply indicator_of_notMem
  intro hk
  apply hl
  have h : |(l : ℝ)| ≤ n := hk.1
  rw [abs_le] at h
  apply Finset.mem_Icc.mpr
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

private theorem cutJet_support (n : ℕ) (v : CylinderL2) (ε : ℝ) {d : ℕ}
    (I : Fin d → Option Index) :
    ∀ l ∉ carrierCutJetModes n,
      cylinderEnvelopeDifferentiated ε I (carrierCutJetDensity n v) l = 0 := by
  intro l hl
  funext k
  simp [cylinderEnvelopeDifferentiated, carrierCutJetDensity_support n v l hl]

private theorem weighted_cutJet_memLp (n : ℕ) (v : CylinderL2) (ε : ℝ) (s : ℕ) {d : ℕ}
    (I : Fin d → Option Index) :
    MemLp (cylinderWeightedMode s (cylinderEnvelopeDifferentiated ε I (carrierCutJetDensity n v)))
      2 phaseFrequencyMeasure := by
  let A : ℝ := (1 + 2 * (n : ℝ)^2)^s
  let B : ℝ := 1 + (n : ℝ)^2 + ε^2 * (n : ℝ)^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 1 ≤ B := by dsimp [B]; nlinarith [sq_nonneg (n : ℝ), mul_nonneg (sq_nonneg ε) (sq_nonneg (n : ℝ))]
  have hf := cylinderEnvelopeDifferentiated_measurable ε I (carrierCutJetDensity_measurable n v)
  refine ((Lp.memLp v).const_smul (A * Real.sqrt B ^ d)).mono
    (cylinderWeightedMode_measurable s hf).aestronglyMeasurable (.of_forall fun p => ?_)
  simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hA,
    Real.norm_of_nonneg (pow_nonneg (Real.sqrt_nonneg B) d),
    cylinderWeightedMode, cylinderEnvelopeDifferentiated, carrierCutJetDensity,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (by positivity : 0 ≤ (1 + (p.1 : ℝ)^2 + ‖p.2‖^2)^s)]
  by_cases hp : p ∈ cylinderCutSet n
  · rw [indicator_of_mem hp, ← mul_assoc]
    have hl : |(p.1 : ℝ)| ≤ n := hp.1
    have hk : ‖p.2‖ ≤ n := by simpa [mem_closedBall, dist_eq_norm] using hp.2
    have hl₂ := pow_le_pow_left₀ (abs_nonneg _) hl 2
    have hk₂ := pow_le_pow_left₀ (norm_nonneg _) hk 2
    rw [sq_abs] at hl₂
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul
    · have hle : 1 + (p.1 : ℝ)^2 + ‖p.2‖^2 ≤ 1 + 2 * (n : ℝ)^2 := by linarith
      exact pow_le_pow_left₀ (by positivity) hle _
    · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [← pow_mul, show d * 2 = 2 * d from Nat.mul_comm .., pow_mul,
        Real.sq_sqrt (zero_le_one.trans hB)]
      have hs := Finset.single_le_sum (f := fun J : Fin d → Option Index =>
          ‖(∏ j, cylinderEnvelopeEnergySymbol ε (J j) p) * (1 : ℂ)‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ I)
      rw [sum_norm_sq_cylinderEnvelopeEnergyJet] at hs
      simp only [mul_one, norm_one, one_pow] at hs
      exact hs.trans (pow_le_pow_left₀ (by positivity) (by
        dsimp [B]
        linarith [mul_le_mul_of_nonneg_left hk₂ (sq_nonneg ε)]) _)
    · exact norm_nonneg _
    · exact hA
  · rw [indicator_of_notMem hp, norm_zero, mul_zero, mul_zero]
    positivity

theorem carrierCutJet_sourcePrices_finite (n : ℕ) (v : CylinderL2) (ε : ℝ)
    (s : ℕ) {d : ℕ} (I : Fin d → Option Index) :
    modeSourceNorm s 1 (cylinderEnvelopeDifferentiated ε I (carrierCutJetDensity n v)) < ∞ ∧
    modeSourceNorm s 2 (cylinderEnvelopeDifferentiated ε I (carrierCutJetDensity n v)) < ∞ :=
  developedSource_prices_finite_of_cylinderL2 s
    (cylinderEnvelopeDifferentiated_measurable ε _ (carrierCutJetDensity_measurable n v))
    (weighted_cutJet_memLp _ _ _ _ _)

theorem carrierCutJet_mode_memLp (n : ℕ) (v : CylinderL2) (ε : ℝ)
    {d : ℕ} (I : Fin d → Option Index) (l : ℤ) :
    MemLp (cylinderEnvelopeDifferentiated ε I (carrierCutJetDensity n v) l) 2 volume := by
  let f := cylinderEnvelopeDifferentiated ε I (carrierCutJetDensity n v)
  have h := (ENNReal.le_tsum (f := fun l => eLpNorm (weightedMode 0 f l) 2 volume) l).trans_lt
    (carrierCutJet_sourcePrices_finite n v ε 0 I).2
  have h₀ : weightedMode 0 f l = f l := by
    funext k
    simp [weightedMode, auxModeWeight]
  rwa [h₀] at h

/-- The actual cutoff jets are compatible and lie in both the physical L²
and L∞ spaces, at every finite order. -/
theorem carrierCutOrderedJet_inputs (n : ℕ) (v : CylinderL2) (ε : ℝ) (m : ℕ) :
    let J := carrierReachedOrderedJet (carrierCutJetModes n) ε (carrierCutJetDensity n v)
    CarrierOrderedJetCompatible J m ∧
      (∀ d ≤ m, ∀ I, MemLp (J d I) 2 cutJetMeasure) ∧
      (∀ d ≤ m, ∀ I, ∃ B : ℝ, ∀ᵐ p ∂cutJetMeasure, ‖J d I p‖ ≤ B) := by
  dsimp only
  have hfin (d : ℕ) (I : Fin d → Index) :=
    (carrierCutJet_sourcePrices_finite n v ε 1 (some ∘ I)).1
  refine ⟨carrierReachedOrderedJet_compatible _ _ _ (carrierCutJetDensity_support n v)
    (carrierCutJetDensity_measurable n v) _ (fun d _ I => hfin d I), ?_, ?_⟩
  · intro d _ I
    let f := cylinderEnvelopeDifferentiated ε (some ∘ I) (carrierCutJetDensity n v)
    let g (p : CarrierPhase × Space3) := carrierPhaseReadout (carrierCutJetModes n) f p.1 p.2
    have hf := cylinderEnvelopeDifferentiated_measurable ε (some ∘ I) (carrierCutJetDensity_measurable n v)
    have hi := exists_integrable_carrierReachedJet_mode (carrierCutJetModes n) f (hfin d I)
    have h₂ := eLpNorm_carrierPhaseReadout_eq (carrierCutJetModes n) f
      (cutJet_support n v ε (some ∘ I)) hf hi (fun l _ => carrierCutJet_mode_memLp n v ε _ l)
    have hg : MemLp g 2 cutJetMeasure := by
      change eLpNorm g 2 cutJetMeasure < ∞
      change eLpNorm g 2 cutJetMeasure = _ at h₂
      rw [h₂]
      have he : cylinderWeightedMode 0 f = fun p => f p.1 p.2 := by
        funext p
        simp [cylinderWeightedMode]
      have hweight := (weighted_cutJet_memLp n v ε 0 (some ∘ I)).eLpNorm_lt_top
      change eLpNorm (cylinderWeightedMode 0 f) 2 phaseFrequencyMeasure < ∞ at hweight
      rwa [he] at hweight
    exact hg.mono (Complex.continuous_re.comp (continuous_carrierPhaseReadout _ _ hi)).aestronglyMeasurable
      (.of_forall fun p => Complex.abs_re_le_norm (g p))
  · intro d _ I
    let f := cylinderEnvelopeDifferentiated ε (some ∘ I) (carrierCutJetDensity n v)
    let B := ‖(auxFourierNormalization : ℂ)‖ₑ * modeSourceNorm 0 1 f
    have hf := cylinderEnvelopeDifferentiated_measurable ε (some ∘ I) (carrierCutJetDensity_measurable n v)
    have hB : B ≠ ∞ := ENNReal.mul_ne_top enorm_ne_top
      (carrierCutJet_sourcePrices_finite n v ε 0 (some ∘ I)).1.ne
    refine ⟨B.toReal, .of_forall fun p => ?_⟩
    obtain ⟨θ,x⟩ := p
    obtain ⟨t,rfl⟩ := (QuotientAddGroup.mk_surjective : Function.Surjective ((↑) : ℝ → CarrierPhase)) θ
    change ‖(carrierPhaseReadout (carrierCutJetModes n) f (t : CarrierPhase) x).re‖ ≤ _
    rw [carrierPhaseReadout_coe_eq_evalMode _ _ (cutJet_support n v ε (some ∘ I))]
    apply (Complex.abs_re_le_norm _).trans
    rw [← toReal_enorm]
    exact ENNReal.toReal_mono hB (evalMode_enorm_le (s := 0) 0 t x
      (fun l => (hf l).aestronglyMeasurable))

/-- The physical L² norm of every order-`2*r` cutoff jet is paid by the
actual rescaled Fourier energy, with constant one. -/
theorem carrierCutOrderedJet_L2_le (n : ℕ) (v : CylinderL2) (ε : ℝ) (r : ℕ)
    (I : Fin (2*r) → Index) :
    eLpNorm (carrierReachedOrderedJet (carrierCutJetModes n) ε (carrierCutJetDensity n v) _ I)
      2 cutJetMeasure ≤
        eLpNorm (cylinderRescaledMode ε r (fun l k => cylinderCut n v (l,k))) 2 phaseFrequencyMeasure := by
  let f := carrierCutJetDensity n v
  let J := carrierCutJetModes n
  let g (T : Fin (2*r) → Option Index) (p : CarrierPhase × Space3) :=
    carrierPhaseReadout J (cylinderEnvelopeDifferentiated ε T f) p.1 p.2
  have hmeas (T : Fin (2*r) → Option Index) := continuous_carrierPhaseReadout J _
    (exists_integrable_carrierReachedJet_mode J _
      (carrierCutJet_sourcePrices_finite n v ε 1 T).1)
  have he := eLpNorm_cylinderRescaledMode_sq_eq_physical_jets J ε r f
    (carrierCutJetDensity_support n v) (carrierCutJetDensity_measurable n v)
    (fun T => exists_integrable_carrierReachedJet_mode J _
      (carrierCutJet_sourcePrices_finite n v ε 1 T).1)
    (fun T l _ => carrierCutJet_mode_memLp n v ε T l)
  have hnormal :
      eLpNorm (cylinderRescaledMode ε r f) 2 phaseFrequencyMeasure =
        eLpNorm (cylinderRescaledMode ε r (fun l k => cylinderCut n v (l,k))) 2 phaseFrequencyMeasure :=
    eLpNorm_congr_ae ((carrierCutJetDensity_ae n v).mono fun p hp => by
      simp only [cylinderRescaledMode, f, hp])
  rw [← hnormal]
  refine (eLpNorm_mono (Complex.continuous_re.comp (hmeas (some ∘ I))).aestronglyMeasurable
    (fun p => Complex.abs_re_le_norm (g (some ∘ I) p))).trans ?_
  apply (ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 by norm_num)).mp
  rw [ENNReal.rpow_two, ENNReal.rpow_two, he]
  exact Finset.single_le_sum
    (f := fun T : Fin (2*r) → Option Index => eLpNorm (g T) 2 cutJetMeasure ^ 2)
    (fun _ _ => zero_le) (Finset.mem_univ (some ∘ I))

private theorem carrierCutOrderedJet_endpointTwo_le (n : ℕ) (v : CylinderL2) (ε : ℝ)
    {r : ℕ} (hr : 0 < r) :
    carrierOrderedJetNorm
        (carrierReachedOrderedJet (carrierCutJetModes n) ε (carrierCutJetDensity n v)) (2*r) (2*r) ≤
      (eLpNorm (cylinderRescaledMode ε r (fun l k => cylinderCut n v (l,k))) 2 phaseFrequencyMeasure).toReal := by
  let f := fun l k => cylinderCut n v (l,k)
  have hfin : eLpNorm (cylinderRescaledMode ε r f) 2 phaseFrequencyMeasure ≠ ∞ := by
    have hf := cylinderRescaledMode_measurable ε r (carrierCutJetDensity_measurable n v)
    let X : ℝ := (1 + (n : ℝ)^2 + ε^2 * (n : ℝ)^2)^r
    have hX : 0 ≤ X := by dsimp [X]; positivity
    have hmem : MemLp (cylinderRescaledMode ε r (carrierCutJetDensity n v)) 2 phaseFrequencyMeasure := by
      refine ((Lp.memLp v).const_smul X).mono hf.aestronglyMeasurable (.of_forall fun p => ?_)
      simp only [cylinderRescaledMode, carrierCutJetDensity, Pi.smul_apply, norm_mul,
        norm_smul, Complex.norm_real, Real.norm_of_nonneg hX,
        Real.norm_of_nonneg (by positivity : 0 ≤ (1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2)^r)]
      by_cases hp : p ∈ cylinderCutSet n
      · rw [indicator_of_mem hp]
        have hl : |(p.1 : ℝ)| ≤ n := hp.1
        have hk : ‖p.2‖ ≤ n := by simpa [mem_closedBall, dist_eq_norm] using hp.2
        have hl₂ := pow_le_pow_left₀ (abs_nonneg _) hl 2
        have hk₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hk 2) (sq_nonneg ε)
        rw [sq_abs] at hl₂
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (norm_nonneg _)
      · rw [indicator_of_notMem hp, norm_zero, mul_zero]
        positivity
    have he : cylinderRescaledMode ε r f =ᵐ[phaseFrequencyMeasure]
        cylinderRescaledMode ε r (carrierCutJetDensity n v) :=
      (carrierCutJetDensity_ae n v).symm.mono fun p hp => by simp only [cylinderRescaledMode, f, hp]
    rw [eLpNorm_congr_ae he]
    exact hmem.eLpNorm_ne_top
  apply Finset.sup'_le
  intro I _
  rw [carrierJetExponent_self (by omega), ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hfin (carrierCutOrderedJet_L2_le n v ε r I)

private theorem carrierCutOrderedJet_endpointZero_le (n : ℕ) (v : CylinderL2) (ε : ℝ)
    (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ t x, ‖(evalMode 0 (fun l k => cylinderCut n v (l,k)) t x).re‖ ≤ B) :
    carrierOrderedJetNorm
      (carrierReachedOrderedJet (carrierCutJetModes n) ε (carrierCutJetDensity n v)) m 0 ≤ B := by
  apply Finset.sup'_le
  intro I _
  let J := carrierReachedOrderedJet (carrierCutJetModes n) ε (carrierCutJetDensity n v)
  have hm := (carrierCutOrderedJet_inputs n v ε m).2.1 0 (Nat.zero_le _) I
  change lpNorm (J 0 I) (carrierJetExponent m 0) cutJetMeasure ≤ B
  rw [carrierJetExponent_zero, ← toReal_eLpNorm, eLpNorm_exponent_top hm.aestronglyMeasurable,
    ← ENNReal.toReal_ofReal hB]
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  apply eLpNormEssSup_le_of_ae_bound
  refine .of_forall fun ⟨θ,x⟩ => ?_
  obtain ⟨t,rfl⟩ := (QuotientAddGroup.mk_surjective : Function.Surjective ((↑) : ℝ → CarrierPhase)) θ
  have hf : cylinderEnvelopeDifferentiated ε (some ∘ I) (carrierCutJetDensity n v) =
      carrierCutJetDensity n v := by
    funext l k
    simp [cylinderEnvelopeDifferentiated]
  change ‖(carrierPhaseReadout (carrierCutJetModes n)
    (cylinderEnvelopeDifferentiated ε (some ∘ I) (carrierCutJetDensity n v)) (t : CarrierPhase) x).re‖ ≤ B
  rw [hf, carrierPhaseReadout_coe_eq_evalMode _ _ (carrierCutJetDensity_support n v),
    evalMode_congr_ae 0 t x (fun l => cylinder_ae_section (carrierCutJetDensity_ae n v) l)]
  exact h t x

/-- The actual projected rates obey the physical tame product estimate
with the rescaled Fourier energy as the high endpoint and the real
phase readout as the low endpoint. -/
theorem eLpNorm_carrierCutOrderedJet_mul_le (n : ℕ) (v w : CylinderL2) (ε : ℝ)
    {r j k : ℕ} (hr : 0 < r) (hjk : j+k = 2*r) {Bv Bw : ℝ}
    (hBv : 0 ≤ Bv) (hBw : 0 ≤ Bw)
    (hv : ∀ t x, ‖(evalMode 0 (fun l ξ => cylinderCut n v (l,ξ)) t x).re‖ ≤ Bv)
    (hw : ∀ t x, ‖(evalMode 0 (fun l ξ => cylinderCut n w (l,ξ)) t x).re‖ ≤ Bw)
    (I : Fin j → Index) (N : Fin k → Index) :
    let J := carrierReachedOrderedJet (carrierCutJetModes n) ε (carrierCutJetDensity n v)
    let L := carrierReachedOrderedJet (carrierCutJetModes n) ε (carrierCutJetDensity n w)
    let Ev := (eLpNorm (cylinderRescaledMode ε r (fun l ξ => cylinderCut n v (l,ξ))) 2 phaseFrequencyMeasure).toReal
    let Ew := (eLpNorm (cylinderRescaledMode ε r (fun l ξ => cylinderCut n w (l,ξ))) 2 phaseFrequencyMeasure).toReal
    eLpNorm (J j I * L k N) 2 cutJetMeasure ≤ ENNReal.ofReal
      (Real.exp (Real.log (2 * ((2*r : ℕ) : ℝ)) * ((2*r : ℕ) : ℝ)^2) * (Bv * Ew + Ev * Bw)) := by
  intro J L Ev Ew
  obtain ⟨hJ, hJ₂, hJSup⟩ := carrierCutOrderedJet_inputs n v ε (2*r)
  obtain ⟨hL, hL₂, hLSup⟩ := carrierCutOrderedJet_inputs n w ε (2*r)
  refine (eLpNorm_carrierOrderedJet_mul_le J L (by omega) hjk hJ hL hJ₂ hL₂ hJSup hLSup I N).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  apply add_le_add
  · exact mul_le_mul (carrierCutOrderedJet_endpointZero_le n v ε _ hBv hv)
      (carrierCutOrderedJet_endpointTwo_le n w ε hr) (carrierOrderedJetNorm_nonneg ..) hBv
  · exact mul_le_mul (carrierCutOrderedJet_endpointTwo_le n v ε hr)
      (carrierCutOrderedJet_endpointZero_le n w ε _ hBw hw) (carrierOrderedJetNorm_nonneg ..) (by positivity)

end QG.Scalar.Geometry.AuxiliaryPrice
