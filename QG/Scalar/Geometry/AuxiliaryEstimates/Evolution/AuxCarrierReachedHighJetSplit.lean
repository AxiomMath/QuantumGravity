import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierTopTimeJet

/-! The one-sided physical tame split for the top commutator of the
compressed time matrix. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

open private cutJet_support cutJetMeasure carrierCutOrderedJet_endpointZero_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierCutJets
open private carrierCutRescaledNorm_lt_top from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierProductParseval
open private carrierOrderedJetNorm_nonneg from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierJetTame
open private carrierJetWithDerivative carrierJetWithDerivative_compatible carrierJetWithDerivative_low_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCommutatorJets
open private carrierCutJetDensity_jet_ae carrierCutOrderedJet_first_eq_real_readout from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCommutatorLimit
open private measurable_cylinderL2_density from QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierProductLimit
open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace

open private exists_integrable_carrierReachedJet_mode from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedJets
open private cylinderCut_norm_apply from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderTimeBlock

/-- A further temporary approximation cutoff on the time rate cannot
increase any of its physical ordinary jets through the given order. -/
theorem eLpNorm_carrierCutOrderedJet_le_timeWordMax_at_order (ε : ℝ) (n m q : ℕ)
    (v : Index → CylinderL2) (a : Index) {d : ℕ} (hd : d ≤ q) (I : Fin d → Index) :
    eLpNorm (carrierReachedOrderedJet (carrierCutJetModes m) ε
      (carrierCutJetDensity m (cylinderCut n (v a))) d I) 2 cutJetMeasure ≤
      ENNReal.ofReal (cylinderRescaledCutJetMax ε n q v) := by
  let w := cylinderCut n (v a)
  have hParseval : eLpNorm (carrierReachedOrderedJet (carrierCutJetModes m) ε
      (carrierCutJetDensity m w) d I) 2 cutJetMeasure ≤
      ‖cylinderRescaledCutJet ε (some ∘ I) m w‖ₑ := by
    let f := cylinderEnvelopeDifferentiated ε (some ∘ I) (carrierCutJetDensity m w)
    let J := carrierCutJetModes m
    have hm := cylinderEnvelopeDifferentiated_measurable ε (some ∘ I) (carrierCutJetDensity_measurable m w)
    have h₁ := exists_integrable_carrierReachedJet_mode J f
      (carrierCutJet_sourcePrices_finite m w ε 1 (some ∘ I)).1
    let u (p : CarrierPhase × Space3) := carrierPhaseReadout J f p.1 p.2
    have hu := continuous_carrierPhaseReadout J f h₁
    change eLpNorm (fun p => (u p).re) 2 cutJetMeasure ≤ _
    refine (eLpNorm_mono (Complex.continuous_re.comp hu).aestronglyMeasurable
      (fun p => Complex.abs_re_le_norm (u p))).trans ?_
    change eLpNorm u 2 cutJetMeasure ≤ _
    rw [show eLpNorm u 2 cutJetMeasure = _ from eLpNorm_carrierPhaseReadout_eq J f
      (cutJet_support m w ε (some ∘ I)) hm h₁ (fun l _ => carrierCutJet_mode_memLp m w ε _ l),Lp.enorm_def]
    refine (eLpNorm_congr_ae ?_).le
    filter_upwards [cylinderRescaledCutJet_ae ε (some ∘ I) m w] with p hp
    rw [hp]
    by_cases hcut : p ∈ cylinderCutSet m <;> simp [f,hcut,carrierCutJetDensity,cylinderEnvelopeDifferentiated]
  refine hParseval.trans ?_
  rw [cylinderRescaledCutJet_cut_cross]
  obtain ⟨W,hW⟩ := exists_cylinderRescaledCutJet_eq_of_le ε n hd (some ∘ I)
  rw [hW,← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  exact (cylinderCut_norm_apply m _).trans (norm_cylinderRescaledCutJet_le_max ε n q v W a)

private theorem eLpNorm_carrierCutOrderedJet_mul_leftFirst_le (m n : ℕ) (v : CylinderL2)
    (w : Index → CylinderL2) (z : Index) (ε : ℝ)
    {j k : ℕ} (horder : j+k ≤ 43) {Bv Bw : ℝ} (hBv : 0 ≤ Bv) (hBw : 0 ≤ Bw)
    (a : Index) (I : Fin j → Index) (N : Fin k → Index)
    (hv : ∀ p, ‖carrierReachedOrderedJet (carrierCutJetModes m) ε
      (carrierCutJetDensity m v) 1 (fun _ => a) p‖ ≤ Bv)
    (hw : ∀ θ x, ‖(evalMode 0 (fun l ξ => cylinderCut m (cylinderCut n (w z)) (l,ξ)) θ x).re‖ ≤ Bw) :
    let J := carrierReachedOrderedJet (carrierCutJetModes m) ε (carrierCutJetDensity m v)
    let L := carrierReachedOrderedJet (carrierCutJetModes m) ε (carrierCutJetDensity m (cylinderCut n (w z)))
    let Ev := (eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => cylinderCut m v (l,ξ)))
      2 phaseFrequencyMeasure).toReal
    let Ew := cylinderRescaledCutJetMax ε n 43 w
    let d := j+k
    eLpNorm (J (j+1) (Fin.snoc I a) * L k N) 2 cutJetMeasure ≤
      ENNReal.ofReal ((max 1 (Real.exp (Real.log (2 * (d : ℝ)) * (d : ℝ)^2))) *
        (Bv * Ew + Ev * Bw)) := by
  intro J L Ev Ew d
  let U := carrierJetWithDerivative J a
  let wP := cylinderCut n (w z)
  obtain ⟨hJ,hJ₂,hJSup⟩ := carrierCutOrderedJet_inputs m v ε (d+1)
  obtain ⟨hL,hL₂,hLSup⟩ := carrierCutOrderedJet_inputs m wP ε d
  have hEw : 0 ≤ Ew := (norm_nonneg _).trans
    (norm_cylinderRescaledCutJet_le_max ε n 43 w (fun _ => none) z)
  have hEndU (hd : 0 < d) : carrierOrderedJetNorm U d d ≤ Ev := by
    apply Finset.sup'_le
    intro W _
    rw [carrierJetExponent_self hd, ← toReal_eLpNorm]
    exact ENNReal.toReal_mono (carrierCutRescaledNorm_lt_top m v ε 22).ne
      (eLpNorm_carrierCutOrderedJet_le_of_order m v ε (show d+1 ≤ 2*22 by omega) (Fin.snoc W a))
  have hEndL (hd : 0 < d) : carrierOrderedJetNorm L d d ≤ Ew := by
    apply Finset.sup'_le
    intro W _
    rw [carrierJetExponent_self hd, ← toReal_eLpNorm, ← ENNReal.toReal_ofReal hEw]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (eLpNorm_carrierCutOrderedJet_le_timeWordMax_at_order ε n m 43 w z horder W)
  change eLpNorm (U j I * L k N) 2 cutJetMeasure ≤ _
  by_cases hd : 0 < d
  · refine (eLpNorm_carrierOrderedJet_mul_le U L hd rfl
      (carrierJetWithDerivative_compatible J a hJ) hL
      (fun i hi W => hJ₂ _ (Nat.succ_le_succ hi) (Fin.snoc W a)) hL₂
      (fun i hi W => hJSup _ (Nat.succ_le_succ hi) (Fin.snoc W a)) hLSup I N).trans ?_
    have hNonneg : 0 ≤ carrierOrderedJetNorm U d 0 * carrierOrderedJetNorm L d d +
        carrierOrderedJetNorm U d d * carrierOrderedJetNorm L d 0 :=
      add_nonneg (mul_nonneg (carrierOrderedJetNorm_nonneg ..) (carrierOrderedJetNorm_nonneg ..))
        (mul_nonneg (carrierOrderedJetNorm_nonneg ..) (carrierOrderedJetNorm_nonneg ..))
    refine ENNReal.ofReal_le_ofReal (mul_le_mul (le_max_right _ _) ?_ hNonneg (by positivity))
    exact add_le_add
      (mul_le_mul (carrierJetWithDerivative_low_le J d a hBv (hJ₂ 1 (by omega)) hv)
        (hEndL hd) (carrierOrderedJetNorm_nonneg ..) hBv)
      (mul_le_mul (hEndU hd) (carrierCutOrderedJet_endpointZero_le m wP ε d hBw hw)
        (carrierOrderedJetNorm_nonneg ..) ENNReal.toReal_nonneg)
  · have hzero : j = 0 ∧ k = 0 := by dsimp [d] at hd; omega
    rcases hzero with ⟨rfl,rfl⟩
    have hI : Fin.snoc I a = fun _ => a := Fin.snoc_zero _ _
    have hpt : ∀ p, ‖U 0 I p‖ ≤ Bv := by simpa only [U,carrierJetWithDerivative,hI] using hv
    have h₁ := hJ₂ 1 le_rfl (Fin.snoc I a)
    have h₂ := hL₂ 0 le_rfl N
    have h := eLpNorm_mono_ae (p := 2) (g := Bv • L 0 N)
      (h₁.aestronglyMeasurable.mul h₂.aestronglyMeasurable) (.of_forall fun p => by
        simp only [Pi.mul_apply,Pi.smul_apply,norm_mul,smul_eq_mul,Real.norm_of_nonneg hBv]
        exact mul_le_mul_of_nonneg_right (hpt p) (norm_nonneg _))
    rw [eLpNorm_const_smul] at h
    refine h.trans ((mul_le_mul' le_rfl (eLpNorm_carrierCutOrderedJet_le_timeWordMax_at_order ε n m 43 w z
      (by decide : (0 : ℕ) ≤ 43) N)).trans ?_)
    rw [show ‖Bv‖ₑ = ENNReal.ofReal Bv by rw [← ofReal_norm,Real.norm_of_nonneg hBv],
      ← ENNReal.ofReal_mul hBv]
    apply ENNReal.ofReal_le_ofReal
    have hOther : 0 ≤ Ev * Bw := mul_nonneg ENNReal.toReal_nonneg hBw
    have hsum : 0 ≤ Bv * Ew + Ev * Bw := add_nonneg (mul_nonneg hBv hEw) hOther
    exact (le_add_of_nonneg_right hOther).trans
      (le_mul_of_one_le_left hsum (le_max_left _ _))

/-- The cutoff product form of the one-sided physical tame split. -/
private theorem eLpNorm_normalizedModeProduct_cutOrderedJets_leftFirst_le (m n : ℕ) (v : CylinderL2)
    (w : Index → CylinderL2) (z : Index) (ε : ℝ)
    {j k : ℕ} (horder : j+k ≤ 43) {Bv Bw : ℝ} (hBv : 0 ≤ Bv) (hBw : 0 ≤ Bw)
    (a : Index) (I : Fin j → Index) (N : Fin k → Index)
    (hv : ∀ p, ‖carrierReachedOrderedJet (carrierCutJetModes m) ε
      (carrierCutJetDensity m v) 1 (fun _ => a) p‖ ≤ Bv)
    (hw : ∀ θ x, ‖(evalMode 0 (fun l ξ => cylinderCut m (cylinderCut n (w z)) (l,ξ)) θ x).re‖ ≤ Bw)
    (hvr : ModeConjugateSymmetric (carrierCutJetDensity m v))
    (hwr : ModeConjugateSymmetric (carrierCutJetDensity m (cylinderCut n (w z)))) :
    let f := cylinderEnvelopeDifferentiated ε (some ∘ Fin.snoc I a) (carrierCutJetDensity m v)
    let g := cylinderEnvelopeDifferentiated ε (some ∘ N) (carrierCutJetDensity m (cylinderCut n (w z)))
    let Ev := (eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => cylinderCut m v (l,ξ)))
      2 phaseFrequencyMeasure).toReal
    let Ew := cylinderRescaledCutJetMax ε n 43 w
    let d := j+k
    eLpNorm (fun p : PhaseFrequency => normalizedModeProduct f g p.1 p.2) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal ((max 1 (Real.exp (Real.log (2 * (d : ℝ)) * (d : ℝ)^2))) *
        (Bv * Ew + Ev * Bw)) := by
  intro f g Ev Ew d
  let J := carrierCutJetModes m
  let O := some ∘ Fin.snoc I a
  let P := some ∘ N
  let wP := cylinderCut n (w z)
  obtain ⟨hf₁,_⟩ := carrierCutJet_sourcePrices_finite m v ε 0 O
  obtain ⟨hg₁,hg₂⟩ := carrierCutJet_sourcePrices_finite m wP ε 0 P
  have hf := cylinderEnvelopeDifferentiated_measurable ε O (carrierCutJetDensity_measurable m v)
  have hg := cylinderEnvelopeDifferentiated_measurable ε P (carrierCutJetDensity_measurable m wP)
  rw [eLpNorm_normalizedModeProduct_eq_real_carrierPhaseReadout_mul J J
    (cutJet_support m v ε O) (cutJet_support m wP ε P) hf hg hf₁ hg₁ hg₂
    (evalMode_eq_ofReal_re (cylinderEnvelopeDifferentiated_reality ε O hvr))
    (evalMode_eq_ofReal_re (cylinderEnvelopeDifferentiated_reality ε P hwr))]
  exact eLpNorm_carrierCutOrderedJet_mul_leftFirst_le m n v w z ε horder hBv hBw a I N hv hw


private theorem cylinderCut_cut_of_le {n m : ℕ} (hn : n ≤ m) (v : CylinderL2) :
    cylinderCut m (cylinderCut n v) = cylinderCut n v := by
  apply Lp.ext
  filter_upwards [cylinderCut_ae m (cylinderCut n v),cylinderCut_ae n v] with p hm hn'
  change (cylinderCut n v) p = _ at hn'
  rw [hm]
  by_cases hp : p ∈ cylinderCutSet n
  · have hnm : (n : ℝ) ≤ m := by exact_mod_cast hn
    have hpm : p ∈ cylinderCutSet m := ⟨hp.1.trans hnm,Metric.closedBall_subset_closedBall hnm hp.2⟩
    exact Set.indicator_of_mem hpm _
  · rw [Set.indicator_of_notMem hp] at hn'
    by_cases hpm : p ∈ cylinderCutSet m
    · exact Set.indicator_of_mem hpm _
    · rw [Set.indicator_of_notMem hpm,hn']

/-- The top time split reserves one derivative on the coefficient.
Its other factor is the actual projected time rate, controlled through
43 words and in physical supremum norm. -/
theorem eLpNorm_normalizedModeProduct_time_split_orderFortyFour_le (n : ℕ)
    (v v₁ vI wN : CylinderL2) (w : Index → CylinderL2) (z : Index) (ε : ℝ)
    {j k : ℕ} (horder : j+k ≤ 43) {Bv Bw : ℝ} (hBv : 0 ≤ Bv) (hBw : 0 ≤ Bw)
    (a : Index) (I : Fin j → Index) (N : Fin k → Index)
    (hv₁ : ⇑v₁ =ᵐ[phaseFrequencyMeasure] fun p =>
      cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some a) (fun l ξ => v (l,ξ)) p.1 p.2)
    (hvI : ⇑vI =ᵐ[phaseFrequencyMeasure] fun p =>
      cylinderEnvelopeDifferentiated ε (some ∘ Fin.snoc I a) (fun l ξ => v (l,ξ)) p.1 p.2)
    (hwN : ⇑wN =ᵐ[phaseFrequencyMeasure] fun p =>
      cylinderEnvelopeDifferentiated ε (some ∘ N) (fun l ξ => cylinderCut n (w z) (l,ξ)) p.1 p.2)
    (hv₁L : MemLp (⇑v₁) 1 phaseFrequencyMeasure) (hvIL : MemLp (⇑vI) 1 phaseFrequencyMeasure)
    (hv₁W : eLpNorm (cylinderWeightedMode 3 (fun l ξ => v₁ (l,ξ))) 2 phaseFrequencyMeasure < ∞)
    (hv : ∀ t x, ‖(evalMode 0 (fun l ξ => v₁ (l,ξ)) t x).re‖ ≤ Bv)
    (hw : ∀ t x, ‖(evalMode 0 (fun l ξ => cylinderCut n (w z) (l,ξ)) t x).re‖ ≤ Bw)
    (hvr : ModeConjugateSymmetric (fun l k => v (l,k)))
    (hwr : ModeConjugateSymmetric (fun l k => cylinderCut n (w z) (l,k)))
    (hvH : eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => v (l,ξ))) 2 phaseFrequencyMeasure < ∞) :
    let Ev := (eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => v (l,ξ))) 2 phaseFrequencyMeasure).toReal
    let Ew := cylinderRescaledCutJetMax ε n 43 w
    let d := j+k
    eLpNorm (fun p : PhaseFrequency =>
      normalizedModeProduct (fun l ξ => vI (l,ξ)) (fun l ξ => wN (l,ξ)) p.1 p.2)
      2 phaseFrequencyMeasure ≤
      ENNReal.ofReal ((max 1 (Real.exp (Real.log (2 * (d : ℝ)) * (d : ℝ)^2))) *
        (Bv * Ew + Ev * Bw)) := by
  intro Ev Ew d
  let L := max 1 (Real.exp (Real.log (2 * (d : ℝ)) * (d : ℝ)^2))
  let C (η : ℝ) : ℝ≥0∞ := ENNReal.ofReal (L * ((Bv + η) * Ew + Ev * Bw))
  let F (m : ℕ) (p : PhaseFrequency) :=
    normalizedModeProduct (carrierCutJetDensity m vI) (carrierCutJetDensity m wN) p.1 p.2
  let G (p : PhaseFrequency) :=
    normalizedModeProduct (fun l ξ => vI (l,ξ)) (fun l ξ => wN (l,ξ)) p.1 p.2
  have hC (η : ℝ) (hη : 0 < η) : eLpNorm G 2 phaseFrequencyMeasure ≤ C η := by
    have hSeq : ∀ᶠ m : ℕ in atTop, eLpNorm (F m) 2 phaseFrequencyMeasure ≤ C η := by
      filter_upwards [eventually_evalMode_cylinderCut_realSup_le v₁ hv₁L hv₁W Bv η hη hv,
        eventually_ge_atTop n] with m hvm hmn
      have hvSup (p : CarrierPhase × Space3) : ‖carrierReachedOrderedJet (carrierCutJetModes m) ε
          (carrierCutJetDensity m v) 1 (fun _ => a) p‖ ≤ Bv + η := by
        obtain ⟨θ,x⟩ := p
        obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective θ
        rw [carrierCutOrderedJet_first_eq_real_readout m ε a v v₁ hv₁ t x]
        exact hvm t x
      have hwSup (θ : ℝ) (x : Space3) :
          ‖(evalMode 0 (fun l ξ => cylinderCut m (cylinderCut n (w z)) (l,ξ)) θ x).re‖ ≤ Bw := by
        rw [cylinderCut_cut_of_le hmn]
        exact hw θ x
      have hprod := normalizedModeProduct_congr_ae
        (cylinder_ae_section (carrierCutJetDensity_jet_ae m ε _ v vI hvI))
        (cylinder_ae_section (carrierCutJetDensity_jet_ae m ε _ (cylinderCut n (w z)) wN hwN))
      change eLpNorm (fun p : PhaseFrequency =>
        normalizedModeProduct (carrierCutJetDensity m vI) (carrierCutJetDensity m wN) p.1 p.2)
        2 phaseFrequencyMeasure ≤ _
      rw [hprod]
      refine (eLpNorm_normalizedModeProduct_cutOrderedJets_leftFirst_le m n v w z ε horder
        (add_nonneg hBv hη.le) hBw a I N hvSup hwSup
        (carrierCutJetDensity_reality m v hvr)
        (carrierCutJetDensity_reality m (cylinderCut n (w z)) hwr)).trans ?_
      apply ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left _ (zero_le_one.trans (le_max_left _ _)))
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (ENNReal.toReal_mono hvH.ne (carrierRescaledNorm_cut_le ε 22 m v)) hBw)
    exact Lp.eLpNorm_le_of_ae_tendsto hSeq
      (fun m => (measurable_from_prod_countable_right
        (normalizedModeProduct_measurable (carrierCutJetDensity_measurable m vI)
          (carrierCutJetDensity_measurable m wN))).aestronglyMeasurable)
      ((measurable_from_prod_countable_right
        (normalizedModeProduct_measurable (measurable_cylinderL2_density vI)
          (measurable_cylinderL2_density wN))).aestronglyMeasurable)
      (ae_tendsto_normalizedModeProduct_carrierCutJetDensity vI wN hvIL)
  have hz : Continuous C := by
    apply ENNReal.continuous_ofReal.comp
    fun_prop
  have hLim : Tendsto (fun m : ℕ => C (1 / ((m : ℝ) + 1))) atTop (𝓝 (C 0)) :=
    hz.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have h := le_of_tendsto_of_tendsto tendsto_const_nhds hLim
    (Eventually.of_forall fun m => hC (1 / ((m : ℝ) + 1)) (by positivity))
  simpa only [C,add_zero,G,L] using h

end QG.Scalar.Geometry.AuxiliaryPrice
