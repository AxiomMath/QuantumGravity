import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierCutJets
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualModes
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace

/-! Plancherel for the normalized product of two finite angular profiles. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Convolution ComplexConjugate

namespace QG.Scalar.Geometry.AuxiliaryPrice

private local instance carrierProductPeriod : Fact (0 < (2 * Real.pi : ℝ)) := ⟨by positivity⟩

open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace
open private cutJet_support weighted_cutJet_memLp carrierCutOrderedJet_endpointZero_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierCutJets
open private exists_integrable_carrierReachedJet_mode from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedJets
open private cutJetMeasure from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierCutJets
open private carrierOrderedJetNorm_nonneg from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierJetTame

private theorem normalizedModeProduct_support (J K : Finset ℤ) {f g : ModeDensity}
    (hJ : ∀ l ∉ J, f l = 0) (hK : ∀ l ∉ K, g l = 0) :
    ∀ l ∉ (J ×ˢ K).image (fun p : ℤ × ℤ => p.1 + p.2), normalizedModeProduct f g l = 0 := by
  intro l hl
  funext k
  unfold normalizedModeProduct modeProduct
  suffices h : ∀ m, modePair f g l m k = 0 by simp [h]
  intro m
  change (∫ x : Space3, f m x * g (l-m) (k-x)) = 0
  by_cases hm : m ∈ J
  · have h : l-m ∉ K := fun h => hl (Finset.mem_image.mpr
      ⟨(m,l-m), Finset.mem_product.mpr ⟨hm,h⟩, by dsimp; omega⟩)
    simp [hK _ h]
  · simp [hJ _ hm]

private theorem mode_memLp_of_modeSourceNorm_zero_lt_top (p : ℝ≥0∞)
    {f : ModeDensity} (h : modeSourceNorm 0 p f < ∞) (l : ℤ) : MemLp (f l) p volume := by
  have h₁ := (ENNReal.le_tsum (f := fun l => eLpNorm (weightedMode 0 f l) p volume) l).trans_lt h
  change eLpNorm (f l) p volume < ∞
  have h₀ : weightedMode 0 f l = f l := by funext k; simp [weightedMode, auxModeWeight]
  rwa [h₀] at h₁

/-- A normalized Fourier product on two finite angular supports has
exactly the physical L² norm of the product of the two reconstructions.
The L¹ and L² prices ensure the identity and do not enter the bound. -/
theorem eLpNorm_normalizedModeProduct_eq_carrierPhaseReadout_mul
    (J K : Finset ℤ) {f g : ModeDensity}
    (hJ : ∀ l ∉ J, f l = 0) (hK : ∀ l ∉ K, g l = 0)
    (hf : ∀ l, Measurable (f l)) (hg : ∀ l, Measurable (g l))
    (hf₁ : modeSourceNorm 0 1 f < ∞) (hg₁ : modeSourceNorm 0 1 g < ∞)
    (hg₂ : modeSourceNorm 0 2 g < ∞) :
    eLpNorm (fun p : PhaseFrequency => normalizedModeProduct f g p.1 p.2) 2 phaseFrequencyMeasure =
      eLpNorm (fun p : CarrierPhase × Space3 =>
        carrierPhaseReadout J f p.1 p.2 * carrierPhaseReadout K g p.1 p.2) 2
        (carrierPhaseProbability.prod volume) := by
  let L := (J ×ˢ K).image (fun p : ℤ × ℤ => p.1 + p.2)
  let H := normalizedModeProduct f g
  have hL : ∀ l ∉ L, H l = 0 := normalizedModeProduct_support J K hJ hK
  have h₁ : modeSourceNorm 0 1 H < ∞ :=
    (normalizedModeProduct_L1 hf hg).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top)
        (ENNReal.mul_lt_top hf₁ hg₁))
  have h₂ : modeSourceNorm 0 2 H < ∞ := by
    change modeSourceNorm 0 2 (fun l k => (auxFourierNormalization : ℂ) * modeProduct f g l k) < ∞
    rw [modeSourceNorm_const_mul]
    exact ENNReal.mul_lt_top enorm_lt_top ((modeProduct_L2 hf hg).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hf₁ hg₂)))
  rw [← eLpNorm_carrierPhaseReadout_eq L H hL (normalizedModeProduct_measurable hf hg)
    (fun l _ => memLp_one_iff_integrable.mp (mode_memLp_of_modeSourceNorm_zero_lt_top 1 h₁ l))
    (fun l _ => mode_memLp_of_modeSourceNorm_zero_lt_top 2 h₂ l)]
  congr 1
  funext p
  obtain ⟨θ,x⟩ := p
  obtain ⟨t,rfl⟩ := (QuotientAddGroup.mk_surjective : Function.Surjective ((↑) : ℝ → CarrierPhase)) θ
  rw [carrierPhaseReadout_coe_eq_evalMode L H hL, carrierPhaseReadout_coe_eq_evalMode J f hJ,
    carrierPhaseReadout_coe_eq_evalMode K g hK]
  exact normalizedModeProduct_eval 0 t x (fun l => (hf l).aestronglyMeasurable)
    (fun l => (hg l).aestronglyMeasurable) hf₁ hg₁

/-- If the two reconstructions are real, the exact product norm is the
real physical L² norm used by the tame product estimate. -/
theorem eLpNorm_normalizedModeProduct_eq_real_carrierPhaseReadout_mul
    (J K : Finset ℤ) {f g : ModeDensity}
    (hJ : ∀ l ∉ J, f l = 0) (hK : ∀ l ∉ K, g l = 0)
    (hf : ∀ l, Measurable (f l)) (hg : ∀ l, Measurable (g l))
    (hf₁ : modeSourceNorm 0 1 f < ∞) (hg₁ : modeSourceNorm 0 1 g < ∞)
    (hg₂ : modeSourceNorm 0 2 g < ∞)
    (hrf : ∀ t x, evalMode 0 f t x = ((evalMode 0 f t x).re : ℂ))
    (hrg : ∀ t x, evalMode 0 g t x = ((evalMode 0 g t x).re : ℂ)) :
    eLpNorm (fun p : PhaseFrequency => normalizedModeProduct f g p.1 p.2) 2 phaseFrequencyMeasure =
      eLpNorm (fun p : CarrierPhase × Space3 =>
        (carrierPhaseReadout J f p.1 p.2).re * (carrierPhaseReadout K g p.1 p.2).re) 2
        (carrierPhaseProbability.prod volume) := by
  rw [eLpNorm_normalizedModeProduct_eq_carrierPhaseReadout_mul J K hJ hK hf hg hf₁ hg₁ hg₂]
  have hF := continuous_carrierPhaseReadout J f (fun l _ =>
    memLp_one_iff_integrable.mp (mode_memLp_of_modeSourceNorm_zero_lt_top 1 hf₁ l))
  have hG := continuous_carrierPhaseReadout K g (fun l _ =>
    memLp_one_iff_integrable.mp (mode_memLp_of_modeSourceNorm_zero_lt_top 1 hg₁ l))
  apply eLpNorm_congr_norm_ae (hF.mul hG).aestronglyMeasurable
    ((Complex.continuous_re.comp hF).mul (Complex.continuous_re.comp hG)).aestronglyMeasurable
  refine Eventually.of_forall fun ⟨θ,x⟩ => ?_
  obtain ⟨t,rfl⟩ := (QuotientAddGroup.mk_surjective : Function.Surjective ((↑) : ℝ → CarrierPhase)) θ
  change ‖carrierPhaseReadout J f (t : CarrierPhase) x * carrierPhaseReadout K g (t : CarrierPhase) x‖ =
    ‖(carrierPhaseReadout J f (t : CarrierPhase) x).re * (carrierPhaseReadout K g (t : CarrierPhase) x).re‖
  rw [carrierPhaseReadout_coe_eq_evalMode J f hJ, carrierPhaseReadout_coe_eq_evalMode K g hK]
  exact (congrArg₂ (fun a b : ℂ => ‖a * b‖) (hrf t x) (hrg t x)).trans (by
    rw [← Complex.ofReal_mul, Complex.norm_real])

private theorem cylinderEnvelopeEnergySymbol_neg (ε : ℝ) (i : Option Index) (l : ℤ) (k : Space3) :
    cylinderEnvelopeEnergySymbol ε i (-l,-k) = conj (cylinderEnvelopeEnergySymbol ε i (l,k)) := by
  cases i with
  | none => simp [cylinderEnvelopeEnergySymbol]
  | some i =>
    induction i using Fin.cases with
    | zero => simp [cylinderEnvelopeEnergySymbol, cylinderEnvelopeSymbol]
    | succ a =>
      simp [cylinderEnvelopeEnergySymbol, cylinderEnvelopeSymbol, auxModeMultiplier]

theorem cylinderEnvelopeDifferentiated_reality (ε : ℝ) {d : ℕ} (I : Fin d → Option Index)
    {f : ModeDensity} (hf : ModeConjugateSymmetric f) :
    ModeConjugateSymmetric (cylinderEnvelopeDifferentiated ε I f) := by
  intro l
  filter_upwards [hf l] with k hk
  simp only [cylinderEnvelopeDifferentiated, cylinderEnvelopeEnergySymbol_neg, hk,
    Complex.star_def, map_mul, map_prod]

/-- Any ordered derivative through order `2*r` is bounded by the same
rescaled Fourier norm, with no power of the spatial scale. -/
theorem eLpNorm_carrierCutOrderedJet_le_of_order (n : ℕ) (v : CylinderL2) (ε : ℝ)
    {d r : ℕ} (hd : d ≤ 2*r) (I : Fin d → Index) :
    eLpNorm (carrierReachedOrderedJet (carrierCutJetModes n) ε (carrierCutJetDensity n v) d I)
      2 cutJetMeasure ≤
        eLpNorm (cylinderRescaledMode ε r (fun l k => cylinderCut n v (l,k))) 2 phaseFrequencyMeasure := by
  let J := carrierCutJetModes n
  let f := carrierCutJetDensity n v
  let F := cylinderEnvelopeDifferentiated ε (some ∘ I) f
  have hm := cylinderEnvelopeDifferentiated_measurable ε (some ∘ I) (carrierCutJetDensity_measurable n v)
  have h₁ := exists_integrable_carrierReachedJet_mode J F
    (carrierCutJet_sourcePrices_finite n v ε 1 (some ∘ I)).1
  let u (p : CarrierPhase × Space3) := carrierPhaseReadout J F p.1 p.2
  have hu := continuous_carrierPhaseReadout J F h₁
  change eLpNorm (fun p => (u p).re) 2 cutJetMeasure ≤ _
  refine (eLpNorm_mono (Complex.continuous_re.comp hu).aestronglyMeasurable
    (fun p => Complex.abs_re_le_norm (u p))).trans ?_
  change eLpNorm u 2 cutJetMeasure ≤ _
  rw [show eLpNorm u 2 cutJetMeasure = _ from eLpNorm_carrierPhaseReadout_eq J F
    (cutJet_support n v ε (some ∘ I)) hm h₁ (fun l _ => carrierCutJet_mode_memLp n v ε _ l)]
  have he : cylinderRescaledMode ε r f =ᵐ[phaseFrequencyMeasure]
      cylinderRescaledMode ε r (fun l k => cylinderCut n v (l,k)) :=
    (carrierCutJetDensity_ae n v).mono fun p hp => by simp only [cylinderRescaledMode, f, hp]
  rw [← eLpNorm_congr_ae he]
  refine eLpNorm_mono (measurable_from_prod_countable_right hm).aestronglyMeasurable fun p => ?_
  let W : ℝ := 1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2
  have hW : 1 ≤ W := by
    dsimp [W]
    linarith only [sq_nonneg (p.1 : ℝ), mul_nonneg (sq_nonneg ε) (sq_nonneg ‖p.2‖)]
  let A : ℂ := ∏ j, cylinderEnvelopeEnergySymbol ε (some (I j)) p
  have hA : ‖A‖^2 ≤ W^d := by
    have h := Finset.single_le_sum
      (f := fun L : Fin d → Option Index => ‖(∏ j, cylinderEnvelopeEnergySymbol ε (L j) p) * (1 : ℂ)‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (some ∘ I))
    rw [sum_norm_sq_cylinderEnvelopeEnergyJet] at h
    simpa only [A, W, Function.comp_apply, mul_one, norm_one, one_pow] using h
  have hA' : ‖A‖ ≤ W^r := by
    apply (sq_le_sq₀ (norm_nonneg _) (pow_nonneg (zero_le_one.trans hW) _)).mp
    rw [← pow_mul, Nat.mul_comm r 2]
    exact hA.trans (pow_le_pow_right₀ hW hd)
  change ‖A * f p.1 p.2‖ ≤ ‖(↑(W^r) : ℂ) * f p.1 p.2‖
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hW) _)]
  exact mul_le_mul_of_nonneg_right hA' (norm_nonneg _)

private theorem carrierCutRescaledNorm_lt_top (n : ℕ) (v : CylinderL2) (ε : ℝ) (r : ℕ) :
    eLpNorm (cylinderRescaledMode ε r (fun l k => cylinderCut n v (l,k))) 2 phaseFrequencyMeasure < ∞ := by
  let J := carrierCutJetModes n
  let f := carrierCutJetDensity n v
  have he : cylinderRescaledMode ε r f =ᵐ[phaseFrequencyMeasure]
      cylinderRescaledMode ε r (fun l k => cylinderCut n v (l,k)) :=
    (carrierCutJetDensity_ae n v).mono fun p hp => by simp only [cylinderRescaledMode, f, hp]
  rw [← eLpNorm_congr_ae he]
  refine (ENNReal.pow_lt_top_iff.mp ?_).resolve_right (by decide : (2 : ℕ) ≠ 0)
  rw [eLpNorm_cylinderRescaledMode_sq_eq_physical_jets J ε r f (carrierCutJetDensity_support n v)
      (carrierCutJetDensity_measurable n v)
      (fun I => exists_integrable_carrierReachedJet_mode J _ (carrierCutJet_sourcePrices_finite n v ε 1 I).1)
      (fun I l _ => carrierCutJet_mode_memLp n v ε I l)]
  apply ENNReal.sum_lt_top.mpr
  intro I _
  let g := cylinderEnvelopeDifferentiated ε I f
  rw [eLpNorm_carrierPhaseReadout_eq J g (cutJet_support n v ε I)
    (cylinderEnvelopeDifferentiated_measurable ε I (carrierCutJetDensity_measurable n v))
    (exists_integrable_carrierReachedJet_mode J g (carrierCutJet_sourcePrices_finite n v ε 1 I).1)
    (fun l _ => carrierCutJet_mode_memLp n v ε I l)]
  refine ENNReal.pow_lt_top_iff.mpr (Or.inl ?_)
  have hm := (weighted_cutJet_memLp n v ε 0 I).eLpNorm_lt_top
  have hw : cylinderWeightedMode 0 g = fun p => g p.1 p.2 := by funext p; simp [cylinderWeightedMode]
  rwa [hw] at hm

/-- The physical split estimate can use any total differentiation order
through `2*r`, including odd orders in the commutator. -/
theorem eLpNorm_carrierCutOrderedJet_mul_le_of_order (n : ℕ) (v w : CylinderL2) (ε : ℝ)
    {r j k : ℕ} (hpos : 0 < j+k) (hjk : j+k ≤ 2*r) {Bv Bw : ℝ}
    (hBv : 0 ≤ Bv) (hBw : 0 ≤ Bw)
    (hv : ∀ t x, ‖(evalMode 0 (fun l ξ => cylinderCut n v (l,ξ)) t x).re‖ ≤ Bv)
    (hw : ∀ t x, ‖(evalMode 0 (fun l ξ => cylinderCut n w (l,ξ)) t x).re‖ ≤ Bw)
    (I : Fin j → Index) (N : Fin k → Index) :
    let J := carrierReachedOrderedJet (carrierCutJetModes n) ε (carrierCutJetDensity n v)
    let L := carrierReachedOrderedJet (carrierCutJetModes n) ε (carrierCutJetDensity n w)
    let Ev := (eLpNorm (cylinderRescaledMode ε r (fun l ξ => cylinderCut n v (l,ξ))) 2 phaseFrequencyMeasure).toReal
    let Ew := (eLpNorm (cylinderRescaledMode ε r (fun l ξ => cylinderCut n w (l,ξ))) 2 phaseFrequencyMeasure).toReal
    let d := j+k
    eLpNorm (J j I * L k N) 2 cutJetMeasure ≤ ENNReal.ofReal
      (Real.exp (Real.log (2 * (d : ℝ)) * (d : ℝ)^2) * (Bv * Ew + Ev * Bw)) := by
  intro J L Ev Ew d
  obtain ⟨hJ, hJ₂, hJSup⟩ := carrierCutOrderedJet_inputs n v ε d
  obtain ⟨hL, hL₂, hLSup⟩ := carrierCutOrderedJet_inputs n w ε d
  have hEnd (u : CylinderL2) : carrierOrderedJetNorm
        (carrierReachedOrderedJet (carrierCutJetModes n) ε (carrierCutJetDensity n u)) d d ≤
      (eLpNorm (cylinderRescaledMode ε r (fun l ξ => cylinderCut n u (l,ξ))) 2 phaseFrequencyMeasure).toReal := by
    apply Finset.sup'_le
    intro W _
    rw [carrierJetExponent_self hpos, ← toReal_eLpNorm]
    exact ENNReal.toReal_mono (carrierCutRescaledNorm_lt_top n u ε r).ne
      (eLpNorm_carrierCutOrderedJet_le_of_order n u ε hjk W)
  refine (eLpNorm_carrierOrderedJet_mul_le J L hpos rfl hJ hL hJ₂ hL₂ hJSup hLSup I N).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  exact add_le_add (mul_le_mul (carrierCutOrderedJet_endpointZero_le n v ε _ hBv hv) (hEnd w)
    (carrierOrderedJetNorm_nonneg ..) hBv)
    (mul_le_mul (hEnd v) (carrierCutOrderedJet_endpointZero_le n w ε _ hBw hw)
      (carrierOrderedJetNorm_nonneg ..) (by positivity))

/-- Each normalized Fourier split product of the actual cutoff rates
obeys the physical tame estimate through the full rescaled order. -/
theorem eLpNorm_normalizedModeProduct_cutOrderedJets_le_of_order (n : ℕ) (v w : CylinderL2) (ε : ℝ)
    {r j k : ℕ} (hpos : 0 < j+k) (hjk : j+k ≤ 2*r) {Bv Bw : ℝ}
    (hBv : 0 ≤ Bv) (hBw : 0 ≤ Bw)
    (hv : ∀ t x, ‖(evalMode 0 (fun l ξ => cylinderCut n v (l,ξ)) t x).re‖ ≤ Bv)
    (hw : ∀ t x, ‖(evalMode 0 (fun l ξ => cylinderCut n w (l,ξ)) t x).re‖ ≤ Bw)
    (hvr : ModeConjugateSymmetric (carrierCutJetDensity n v))
    (hwr : ModeConjugateSymmetric (carrierCutJetDensity n w))
    (I : Fin j → Index) (N : Fin k → Index) :
    let f := cylinderEnvelopeDifferentiated ε (some ∘ I) (carrierCutJetDensity n v)
    let g := cylinderEnvelopeDifferentiated ε (some ∘ N) (carrierCutJetDensity n w)
    let Ev := (eLpNorm (cylinderRescaledMode ε r (fun l ξ => cylinderCut n v (l,ξ))) 2 phaseFrequencyMeasure).toReal
    let Ew := (eLpNorm (cylinderRescaledMode ε r (fun l ξ => cylinderCut n w (l,ξ))) 2 phaseFrequencyMeasure).toReal
    let d := j+k
    eLpNorm (fun p : PhaseFrequency => normalizedModeProduct f g p.1 p.2) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal (Real.exp (Real.log (2 * (d : ℝ)) * (d : ℝ)^2) * (Bv * Ew + Ev * Bw)) := by
  intro f g Ev Ew d
  let J := carrierCutJetModes n
  obtain ⟨hf₁, hf₂⟩ := carrierCutJet_sourcePrices_finite n v ε 0 (some ∘ I)
  obtain ⟨hg₁, hg₂⟩ := carrierCutJet_sourcePrices_finite n w ε 0 (some ∘ N)
  have hf := cylinderEnvelopeDifferentiated_measurable ε (some ∘ I) (carrierCutJetDensity_measurable n v)
  have hg := cylinderEnvelopeDifferentiated_measurable ε (some ∘ N) (carrierCutJetDensity_measurable n w)
  rw [eLpNorm_normalizedModeProduct_eq_real_carrierPhaseReadout_mul J J
    (cutJet_support n v ε (some ∘ I)) (cutJet_support n w ε (some ∘ N)) hf hg hf₁ hg₁ hg₂
    (evalMode_eq_ofReal_re (cylinderEnvelopeDifferentiated_reality ε (some ∘ I) hvr))
    (evalMode_eq_ofReal_re (cylinderEnvelopeDifferentiated_reality ε (some ∘ N) hwr))]
  exact eLpNorm_carrierCutOrderedJet_mul_le_of_order n v w ε hpos hjk hBv hBw hv hw I N

/-- The top-order specialization has exactly the stated rescaled order. -/
theorem eLpNorm_normalizedModeProduct_cutOrderedJets_le (n : ℕ) (v w : CylinderL2) (ε : ℝ)
    {r j k : ℕ} (hr : 0 < r) (hjk : j+k = 2*r) {Bv Bw : ℝ}
    (hBv : 0 ≤ Bv) (hBw : 0 ≤ Bw)
    (hv : ∀ t x, ‖(evalMode 0 (fun l ξ => cylinderCut n v (l,ξ)) t x).re‖ ≤ Bv)
    (hw : ∀ t x, ‖(evalMode 0 (fun l ξ => cylinderCut n w (l,ξ)) t x).re‖ ≤ Bw)
    (hvr : ModeConjugateSymmetric (carrierCutJetDensity n v))
    (hwr : ModeConjugateSymmetric (carrierCutJetDensity n w))
    (I : Fin j → Index) (N : Fin k → Index) :
    let f := cylinderEnvelopeDifferentiated ε (some ∘ I) (carrierCutJetDensity n v)
    let g := cylinderEnvelopeDifferentiated ε (some ∘ N) (carrierCutJetDensity n w)
    let Ev := (eLpNorm (cylinderRescaledMode ε r (fun l ξ => cylinderCut n v (l,ξ))) 2 phaseFrequencyMeasure).toReal
    let Ew := (eLpNorm (cylinderRescaledMode ε r (fun l ξ => cylinderCut n w (l,ξ))) 2 phaseFrequencyMeasure).toReal
    eLpNorm (fun p : PhaseFrequency => normalizedModeProduct f g p.1 p.2) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal (Real.exp (Real.log (2 * ((2*r : ℕ) : ℝ)) * ((2*r : ℕ) : ℝ)^2) * (Bv * Ew + Ev * Bw)) := by
  simpa only [hjk] using eLpNorm_normalizedModeProduct_cutOrderedJets_le_of_order n v w ε
    (r := r) (by rw [hjk]; omega) hjk.le hBv hBw hv hw hvr hwr I N

/-- The undifferentiated normalized rate product only needs the real
pointwise bound for one factor and the rescaled L² norm of the other. -/
theorem eLpNorm_normalizedModeProduct_cutRate_le (n : ℕ) (v w : CylinderL2) (ε : ℝ) (r : ℕ)
    {Bv : ℝ} (hBv : 0 ≤ Bv)
    (hv : ∀ t x, ‖(evalMode 0 (fun l ξ => cylinderCut n v (l,ξ)) t x).re‖ ≤ Bv)
    (hvr : ModeConjugateSymmetric (carrierCutJetDensity n v))
    (hwr : ModeConjugateSymmetric (carrierCutJetDensity n w)) :
    let f := carrierCutJetDensity n v
    let g := carrierCutJetDensity n w
    let Ew := (eLpNorm (cylinderRescaledMode ε r (fun l ξ => cylinderCut n w (l,ξ))) 2 phaseFrequencyMeasure).toReal
    eLpNorm (fun p : PhaseFrequency => normalizedModeProduct f g p.1 p.2) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal (Bv * Ew) := by
  intro f g Ew
  let J := carrierCutJetModes n
  let I : Fin 0 → Index := fun _ => 0
  have hId (a : ModeDensity) : cylinderEnvelopeDifferentiated ε (some ∘ I) a = a := by
    funext l k
    simp [cylinderEnvelopeDifferentiated]
  have hF := carrierCutJet_sourcePrices_finite n v ε 0 (some ∘ I)
  have hG := carrierCutJet_sourcePrices_finite n w ε 0 (some ∘ I)
  rw [hId] at hF hG
  rw [eLpNorm_normalizedModeProduct_eq_real_carrierPhaseReadout_mul J J
    (carrierCutJetDensity_support n v) (carrierCutJetDensity_support n w)
    (carrierCutJetDensity_measurable n v) (carrierCutJetDensity_measurable n w)
    hF.1 hG.1 hG.2 (evalMode_eq_ofReal_re hvr) (evalMode_eq_ofReal_re hwr)]
  let U := carrierReachedOrderedJet J ε f 0 I
  let V := carrierReachedOrderedJet J ε g 0 I
  have hP : eLpNorm (U * V) 2 cutJetMeasure =
      eLpNorm (fun p : CarrierPhase × Space3 =>
        (carrierPhaseReadout J f p.1 p.2).re * (carrierPhaseReadout J g p.1 p.2).re) 2 cutJetMeasure := by
    congr 1
    funext p
    simp only [U, V, carrierReachedOrderedJet, Pi.mul_apply]
    rw [show (fun j => some (I j)) = some ∘ I from rfl, hId, hId]
  rw [← hP, ENNReal.ofReal_mul hBv, ENNReal.ofReal_toReal (carrierCutRescaledNorm_lt_top n w ε r).ne,
    ← show ‖Bv‖ₑ = ENNReal.ofReal Bv by rw [← ofReal_norm, Real.norm_of_nonneg hBv]]
  refine (eLpNorm_mono_ae (g := Bv • V)
    (((carrierCutOrderedJet_inputs n v ε 0).2.1 0 le_rfl I).aestronglyMeasurable.mul
      ((carrierCutOrderedJet_inputs n w ε 0).2.1 0 le_rfl I).aestronglyMeasurable) ?_).trans ?_
  · refine .of_forall fun ⟨θ,x⟩ => ?_
    obtain ⟨t,rfl⟩ := (QuotientAddGroup.mk_surjective : Function.Surjective ((↑) : ℝ → CarrierPhase)) θ
    simp only [Pi.mul_apply, Pi.smul_apply, norm_mul, norm_smul, Real.norm_of_nonneg hBv]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    change ‖(carrierPhaseReadout J (cylinderEnvelopeDifferentiated ε (some ∘ I) f)
      (t : CarrierPhase) x).re‖ ≤ _
    rw [hId, carrierPhaseReadout_coe_eq_evalMode J f (carrierCutJetDensity_support n v),
      evalMode_congr_ae 0 t x (fun l => cylinder_ae_section (carrierCutJetDensity_ae n v) l)]
    exact hv t x
  · rw [eLpNorm_const_smul]
    exact mul_le_mul' le_rfl (eLpNorm_carrierCutOrderedJet_le_of_order n w ε (Nat.zero_le _) I)

end QG.Scalar.Geometry.AuxiliaryPrice
