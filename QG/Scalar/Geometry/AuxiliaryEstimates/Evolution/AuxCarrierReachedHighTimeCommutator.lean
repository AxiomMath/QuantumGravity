import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighTopCommutator
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedTaylor
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledSourceComparison

/-! The top undivided time commutator on order-44 data. Auxiliary
frequency cuts justify the differentiated identity and disappear in L¹. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open private eventually_mem_cylinderCutSet from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCutLimit
open private measurable_cylinderL2_density from QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierProductLimit
open private eLpNorm_cylinderMode_L2_le from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private exists_weightedEnvelopeJet_Lp from QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCommutator
open private carrierCutJetDensity_jet_ae from QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCommutatorLimit
open private carrierCutRescaledNorm_lt_top from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierProductParseval
open private modeConjugateSymmetric_congr from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCoefficientReality

private def cylinderCutL1 (m : ℕ) (B : CylinderL1) : CylinderL1 :=
  ((Lp.memLp B).indicator (cylinderCutSet_measurable m).nullMeasurableSet).toLp
    ((cylinderCutSet m).indicator (⇑B))

private theorem cylinderCutL1_ae (m : ℕ) (B : CylinderL1) :
    ⇑(cylinderCutL1 m B) =ᵐ[phaseFrequencyMeasure] (cylinderCutSet m).indicator (⇑B) :=
  MemLp.coeFn_toLp _

private theorem tendsto_cylinderCutL1 (B : CylinderL1) :
    Tendsto (fun m => cylinderCutL1 m B) atTop (𝓝 B) := by
  let f (m : ℕ) := (cylinderCutSet m).indicator (⇑B)
  have hfm m : Measurable (f m) :=
    (Lp.stronglyMeasurable B).measurable.indicator (cylinderCutSet_measurable m)
  have hLp m : MemLp (f m) 1 phaseFrequencyMeasure :=
    (Lp.memLp B).indicator (cylinderCutSet_measurable m).nullMeasurableSet
  suffices h : Tendsto (fun m => (hLp m).toLp (f m)) atTop (𝓝 ((Lp.memLp B).toLp (⇑B))) by
    simpa only [Lp.toLp_coeFn, f, cylinderCutL1] using h
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hLp (⇑B) (Lp.memLp B)).mpr
  simp_rw [eLpNorm_one_eq_lintegral_enorm ((hfm _).sub (Lp.stronglyMeasurable B).measurable).aestronglyMeasurable]
  have hfin : (∫⁻ p, ‖B p‖ₑ ∂phaseFrequencyMeasure) ≠ ∞ := by
    rw [← eLpNorm_one_eq_lintegral_enorm (Lp.stronglyMeasurable B).aestronglyMeasurable]
    exact (Lp.memLp B).eLpNorm_ne_top
  have h := tendsto_lintegral_of_dominated_convergence (μ := phaseFrequencyMeasure)
    (f := fun _ => 0) (F := fun m p => ‖f m p - B p‖ₑ) (fun p => ‖B p‖ₑ)
    (fun m => ((hfm m).sub (Lp.stronglyMeasurable B).measurable).enorm)
    (fun m => Eventually.of_forall fun p => by
      by_cases hp : p ∈ cylinderCutSet m <;> simp [f, hp])
    hfin (Eventually.of_forall fun p => by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_mem_cylinderCutSet p] with m hm
      simp [f, hm])
  simpa only [lintegral_zero,Pi.sub_apply] using h

/-- For the actual undivided time multiplier, 44 rescaled derivatives
suffice. The high-low price uses the first physical derivative of the
coefficient and the zeroth physical readout of the cut time rate, at no
scale loss. The only restriction on the scale is `0 < ε ≤ 1`. -/
theorem exists_enorm_cylinderRescaledCutJet_orderFortyFour_time_commutator_le :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ (n : ℕ) (B : CylinderL1)
      (w : Index → CylinderL2) (z : Index) {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ (I : Fin 44 → Option Index) {Bb Bw : ℝ}, 0 ≤ Bb → 0 ≤ Bw →
      (∀ a t x, ‖(evalMode 0 (cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some a)
        (fun l ξ => B (l,ξ))) t x).re‖ ≤ Bb) →
      (∀ t x, ‖(evalMode 0 (fun l ξ => cylinderCut n (w z) (l,ξ)) t x).re‖ ≤ Bw) →
      ModeConjugateSymmetric (fun l ξ => B (l,ξ)) →
      ModeConjugateSymmetric (fun l ξ => cylinderCut n (w z) (l,ξ)) →
      eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => B (l,ξ))) 2 phaseFrequencyMeasure < ∞ →
      let J := cylinderRescaledCutJet ε I n
      let Eb := (eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => B (l,ξ))) 2 phaseFrequencyMeasure).toReal
      ‖J (cylinderTimePerturbation n B (w z)) - cylinderTimePerturbation n B (J (w z))‖ₑ ≤
        K * ENNReal.ofReal (Bb * cylinderRescaledCutJetMax ε n 43 w + Eb * Bw) := by
  obtain ⟨K,hK,hTop⟩ := exists_enorm_cylinderRescaledCutJet_top_orderFortyFour_time_commutator_le
  refine ⟨K,hK,?_⟩
  intro n B w z ε hε hε₁ I Bb Bw hBb hBw hBlow hwlow hBr hwr hBH J Eb
  have hε' : |ε| ≤ 1 := (abs_of_pos hε).trans_le hε₁
  let W (a : Index) : Fin 1 → Option Index := fun _ => some a
  let f : ModeDensity := fun l ξ => B (l,ξ)
  have hf (l : ℤ) : Measurable (f l) :=
    (Lp.stronglyMeasurable B).measurable.comp (measurable_const.prodMk measurable_id)
  have hB₂ : MemLp (⇑B) 2 phaseFrequencyMeasure :=
    (eLpNorm_cylinderMode_L2_le ε 22 hf).trans_lt hBH
  let b := hB₂.toLp (⇑B)
  let g : ModeDensity := fun l ξ => b (l,ξ)
  have hb : ⇑b =ᵐ[phaseFrequencyMeasure] ⇑B := hB₂.coeFn_toLp
  have hbH : eLpNorm (cylinderRescaledMode ε 22 g) 2 phaseFrequencyMeasure =
      eLpNorm (cylinderRescaledMode ε 22 f) 2 phaseFrequencyMeasure :=
    eLpNorm_congr_ae (hb.mono fun p hp => by simp only [cylinderRescaledMode,g,f,hp])
  have hbO : eLpNorm (cylinderWeightedMode 22 g) 2 phaseFrequencyMeasure < ∞ :=
    (eLpNorm_cylinderWeightedMode_le_rescaled hε hε₁ 22 2 (measurable_cylinderL2_density b)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hbH.trans_lt hBH))
  have hbr := modeConjugateSymmetric_congr (cylinder_ae_section hb) hBr
  choose b₁ hb₁ hL₁ hO₁ using fun a =>
    exists_weightedEnvelopeJet_Lp hε' (by decide : 6 + 1 ≤ 2*22) (W a) b hbO
  have hLow (a : Index) (t : ℝ) (x : Space3) :
      ‖(evalMode 0 (fun l ξ => b₁ a (l,ξ)) t x).re‖ ≤ Bb := by
    have he : ⇑(b₁ a) =ᵐ[phaseFrequencyMeasure] fun p : PhaseFrequency =>
        cylinderEnvelopeDifferentiated ε (W a) f p.1 p.2 :=
      (hb₁ a).trans (hb.mono fun p hp => by simp only [cylinderEnvelopeDifferentiated,f,hp])
    rw [evalMode_congr_ae 0 t x (cylinder_ae_section he)]
    exact hBlow a t x
  let Bm (m : ℕ) := cylinderCutL1 m B
  have hBm (m : ℕ) : ⇑(Bm m) =ᵐ[phaseFrequencyMeasure]
      fun p : PhaseFrequency => carrierCutJetDensity m b p.1 p.2 := by
    refine (cylinderCutL1_ae m B).trans ?_
    filter_upwards [hb] with p hp
    change (cylinderCutSet m).indicator (⇑B) p =
      (cylinderCutSet m).indicator (⇑b) p
    by_cases hc : p ∈ cylinderCutSet m
    · rw [indicator_of_mem hc,indicator_of_mem hc,hp]
    · rw [indicator_of_notMem hc,indicator_of_notMem hc]
  have hBmCut (m : ℕ) : ⇑(Bm m) =ᵐ[phaseFrequencyMeasure] ⇑(cylinderCut m b) :=
    (hBm m).trans (carrierCutJetDensity_ae m b)
  have hBmr (m : ℕ) : ModeConjugateSymmetric (fun l ξ => Bm m (l,ξ)) :=
    modeConjugateSymmetric_congr (cylinder_ae_section (hBm m)) (carrierCutJetDensity_reality m b hbr)
  have hBmH (m : ℕ) : eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => Bm m (l,ξ))) 2 phaseFrequencyMeasure ≤
      eLpNorm (cylinderRescaledMode ε 22 f) 2 phaseFrequencyMeasure :=
    (eLpNorm_congr_ae ((hBmCut m).mono fun p hp => by simp only [cylinderRescaledMode,hp])).trans_le
      ((carrierRescaledNorm_cut_le ε 22 m b).trans_eq hbH)
  have hBmO (m : ℕ) : eLpNorm (cylinderWeightedMode 43 (fun l ξ => Bm m (l,ξ))) 2 phaseFrequencyMeasure < ∞ :=
    (eLpNorm_congr_ae ((hBmCut m).mono fun p hp => by
      simp only [cylinderWeightedMode,cylinderRescaledMode,one_pow,one_mul,hp])).trans_lt
      (carrierCutRescaledNorm_lt_top m b 1 43)
  let F (A : CylinderL1) := J (cylinderTimePerturbation n A (w z)) - cylinderTimePerturbation n A (J (w z))
  have hF : Continuous F := by
    unfold F
    fun_prop
  have hlim : Tendsto (fun m => ‖F (Bm m)‖ₑ) atTop (𝓝 ‖F B‖ₑ) :=
    hF.enorm.continuousAt.tendsto.comp (tendsto_cylinderCutL1 B)
  let E := cylinderRescaledCutJetMax ε n 43 w
  have hE : 0 ≤ E := (norm_nonneg _).trans
    (norm_cylinderRescaledCutJet_le_max ε n 43 w (fun _ => none) z)
  let C (η : ℝ) := K * ENNReal.ofReal ((Bb + η) * E + Eb * Bw)
  have hC (η : ℝ) (hη : 0 < η) : ‖F B‖ₑ ≤ C η := by
    have hTail : ∀ᶠ m : ℕ in atTop, ∀ a t x, ‖(evalMode 0
        (fun l ξ => cylinderCut m (b₁ a) (l,ξ)) t x).re‖ ≤ Bb + η :=
      eventually_all.mpr fun a => eventually_evalMode_cylinderCut_realSup_le
        (b₁ a) (hL₁ a) (hO₁ a) Bb η hη (hLow a)
    apply le_of_tendsto_of_tendsto hlim tendsto_const_nhds
    filter_upwards [hTail] with m hm
    have hPrice (a : Index) (t : ℝ) (x : Space3) :
        ‖(evalMode 0 (cylinderEnvelopeDifferentiated ε (W a)
          (fun l ξ => Bm m (l,ξ))) t x).re‖ ≤ Bb + η := by
      have he₀ : (fun p : PhaseFrequency => cylinderEnvelopeDifferentiated ε (W a)
          (fun l ξ => Bm m (l,ξ)) p.1 p.2) =ᵐ[phaseFrequencyMeasure] fun p =>
          cylinderEnvelopeDifferentiated ε (W a) (carrierCutJetDensity m b) p.1 p.2 :=
        (hBm m).mono fun p hp => by simp only [cylinderEnvelopeDifferentiated,hp]
      have he := he₀.trans ((carrierCutJetDensity_jet_ae m ε (W a) b (b₁ a) (hb₁ a)).symm.trans
        (carrierCutJetDensity_ae m (b₁ a)))
      rw [evalMode_congr_ae 0 t x (cylinder_ae_section he)]
      exact hm a t x
    refine (hTop n (Bm m) w z hε' I (add_nonneg hBb hη.le) hBw hPrice hwlow
      (hBmr m) hwr ((hBmH m).trans_lt hBH) (hBmO m)).trans ?_
    apply mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hBH.ne (hBmH m)) hBw)))
  have hCont : Continuous C := by
    exact (ENNReal.continuous_const_mul hK.ne).comp (ENNReal.continuous_ofReal.comp (by fun_prop))
  have hC0 : Tendsto (fun m : ℕ => C (1 / ((m : ℝ) + 1))) atTop (𝓝 (C 0)) :=
    hCont.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hFinal : ‖F B‖ₑ ≤ C 0 := by
    refine le_of_tendsto_of_tendsto (tendsto_const_nhds (x := ‖F B‖ₑ)) hC0 ?_
    apply Eventually.of_forall
    intro m
    have hm : 0 < (m : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) zero_lt_one
    exact hC (1 / ((m : ℝ) + 1)) (one_div_pos.mpr hm)
  change ‖F B‖ₑ ≤ K * ENNReal.ofReal (Bb * E + Eb * Bw)
  simpa only [C,add_zero] using hFinal

end QG.Scalar.Geometry.AuxiliaryPrice
