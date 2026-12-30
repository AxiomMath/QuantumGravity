import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCommutatorJets
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierProductLimit

/-! Exhausting the unprojected multiplier in an individual differentiated
commutator term. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cutJet_support from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierCutJets
open private measurable_cylinderL2_density from QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierProductLimit

private theorem carrierCutJetDensity_jet_ae (n : ℕ) (ε : ℝ) {d : ℕ}
    (I : Fin d → Option Index) (v vI : CylinderL2)
    (h : ⇑vI =ᵐ[phaseFrequencyMeasure]
      fun p => cylinderEnvelopeDifferentiated ε I (fun l k => v (l,k)) p.1 p.2) :
    (fun p : PhaseFrequency => carrierCutJetDensity n vI p.1 p.2) =ᵐ[phaseFrequencyMeasure]
      fun p => cylinderEnvelopeDifferentiated ε I (carrierCutJetDensity n v) p.1 p.2 := by
  filter_upwards [h] with p hp
  by_cases hc : p ∈ cylinderCutSet n
  · simpa only [carrierCutJetDensity, cylinderEnvelopeDifferentiated, indicator_of_mem hc] using hp
  · simp only [carrierCutJetDensity, cylinderEnvelopeDifferentiated, indicator_of_notMem hc, mul_zero]

private theorem carrierCutOrderedJet_first_eq_real_readout (n : ℕ) (ε : ℝ)
    (a : Index) (v v₁ : CylinderL2)
    (h : ⇑v₁ =ᵐ[phaseFrequencyMeasure]
      fun p => cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some a)
        (fun l k => v (l,k)) p.1 p.2) (t : ℝ) (x : Space3) :
    carrierReachedOrderedJet (carrierCutJetModes n) ε (carrierCutJetDensity n v)
      1 (fun _ => a) ((t : CarrierPhase), x) =
        (evalMode 0 (fun l k => cylinderCut n v₁ (l,k)) t x).re := by
  let J := carrierCutJetModes n
  let I : Fin 1 → Index := fun _ => a
  let D := cylinderEnvelopeDifferentiated ε (some ∘ I) (carrierCutJetDensity n v)
  change (carrierPhaseReadout J D (t : CarrierPhase) x).re = _
  rw [carrierPhaseReadout_coe_eq_evalMode J D (cutJet_support n v ε _)]
  congr 1
  apply evalMode_congr_ae
  intro l
  exact cylinder_ae_section ((carrierCutJetDensity_jet_ae n ε _ v v₁ h).symm.trans
    (carrierCutJetDensity_ae n v₁)) l

set_option maxHeartbeats 1600000 in
/-- The one-derivative-on-each-factor estimate survives cutoff exhaustion
for the actual Fourier densities. The ordinary first-jet finiteness used
to pass to the limit contributes no factor to the rescaled price. -/
theorem eLpNorm_normalizedModeProduct_orderedJets_first_le
    (v w v₁ w₁ vI wN : CylinderL2) (ε : ℝ) {r j k : ℕ} (horder : j+k+1 ≤ 2*r)
    {Bv Bw : ℝ} (hBv : 0 ≤ Bv) (hBw : 0 ≤ Bw)
    (a b : Index) (I : Fin j → Index) (N : Fin k → Index)
    (hv₁ : ⇑v₁ =ᵐ[phaseFrequencyMeasure] fun p =>
      cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some a) (fun l ξ => v (l,ξ)) p.1 p.2)
    (hw₁ : ⇑w₁ =ᵐ[phaseFrequencyMeasure] fun p =>
      cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some b) (fun l ξ => w (l,ξ)) p.1 p.2)
    (hvI : ⇑vI =ᵐ[phaseFrequencyMeasure] fun p =>
      cylinderEnvelopeDifferentiated ε (some ∘ Fin.snoc I a) (fun l ξ => v (l,ξ)) p.1 p.2)
    (hwN : ⇑wN =ᵐ[phaseFrequencyMeasure] fun p =>
      cylinderEnvelopeDifferentiated ε (some ∘ Fin.snoc N b) (fun l ξ => w (l,ξ)) p.1 p.2)
    (hv₁L : MemLp (⇑v₁) 1 phaseFrequencyMeasure) (hw₁L : MemLp (⇑w₁) 1 phaseFrequencyMeasure)
    (hv₁W : eLpNorm (cylinderWeightedMode 3 (fun l ξ => v₁ (l,ξ))) 2 phaseFrequencyMeasure < ∞)
    (hw₁W : eLpNorm (cylinderWeightedMode 3 (fun l ξ => w₁ (l,ξ))) 2 phaseFrequencyMeasure < ∞)
    (hvIL : MemLp (⇑vI) 1 phaseFrequencyMeasure)
    (hv : ∀ t x, ‖(evalMode 0 (fun l ξ => v₁ (l,ξ)) t x).re‖ ≤ Bv)
    (hw : ∀ t x, ‖(evalMode 0 (fun l ξ => w₁ (l,ξ)) t x).re‖ ≤ Bw)
    (hvr : ModeConjugateSymmetric (fun l k => v (l,k)))
    (hwr : ModeConjugateSymmetric (fun l k => w (l,k)))
    (hvH : eLpNorm (cylinderRescaledMode ε r (fun l ξ => v (l,ξ))) 2 phaseFrequencyMeasure < ∞)
    (hwH : eLpNorm (cylinderRescaledMode ε r (fun l ξ => w (l,ξ))) 2 phaseFrequencyMeasure < ∞) :
    let Ev := (eLpNorm (cylinderRescaledMode ε r (fun l ξ => v (l,ξ))) 2 phaseFrequencyMeasure).toReal
    let Ew := (eLpNorm (cylinderRescaledMode ε r (fun l ξ => w (l,ξ))) 2 phaseFrequencyMeasure).toReal
    let d := j+k
    eLpNorm (fun p : PhaseFrequency =>
      normalizedModeProduct (fun l ξ => vI (l,ξ)) (fun l ξ => wN (l,ξ)) p.1 p.2)
      2 phaseFrequencyMeasure ≤
      ENNReal.ofReal ((max 1 (Real.exp (Real.log (2 * (d : ℝ)) * (d : ℝ)^2))) *
        (Bv * Ew + Ev * Bw)) := by
  intro Ev Ew d
  let L := max 1 (Real.exp (Real.log (2 * (d : ℝ)) * (d : ℝ)^2))
  let C (η : ℝ) : ℝ≥0∞ := ENNReal.ofReal (L * ((Bv + η) * Ew + Ev * (Bw + η)))
  let F (n : ℕ) (p : PhaseFrequency) :=
    normalizedModeProduct (carrierCutJetDensity n vI) (carrierCutJetDensity n wN) p.1 p.2
  let G (p : PhaseFrequency) :=
    normalizedModeProduct (fun l ξ => vI (l,ξ)) (fun l ξ => wN (l,ξ)) p.1 p.2
  have hC (η : ℝ) (hη : 0 < η) : eLpNorm G 2 phaseFrequencyMeasure ≤ C η := by
    have hSeq : ∀ᶠ n : ℕ in atTop, eLpNorm (F n) 2 phaseFrequencyMeasure ≤ C η := by
      filter_upwards [eventually_evalMode_cylinderCut_realSup_le v₁ hv₁L hv₁W Bv η hη hv,
        eventually_evalMode_cylinderCut_realSup_le w₁ hw₁L hw₁W Bw η hη hw] with n hvn hwn
      have hSup (u u₁ : CylinderL2) (i : Index) (M : ℝ)
          (hu₁ : ⇑u₁ =ᵐ[phaseFrequencyMeasure] fun p =>
            cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some i) (fun l ξ => u (l,ξ)) p.1 p.2)
          (hu : ∀ t x, ‖(evalMode 0 (fun l ξ => cylinderCut n u₁ (l,ξ)) t x).re‖ ≤ M)
          (p : CarrierPhase × Space3) :
          ‖carrierReachedOrderedJet (carrierCutJetModes n) ε
            (carrierCutJetDensity n u) 1 (fun _ => i) p‖ ≤ M := by
        obtain ⟨θ,x⟩ := p
        obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective θ
        simpa only [carrierCutOrderedJet_first_eq_real_readout n ε i u u₁ hu₁ t x] using hu t x
      have hprod := normalizedModeProduct_congr_ae
        (fun l => cylinder_ae_section (carrierCutJetDensity_jet_ae n ε _ v vI hvI) l)
        (fun l => cylinder_ae_section (carrierCutJetDensity_jet_ae n ε _ w wN hwN) l)
      change eLpNorm (fun p : PhaseFrequency =>
        normalizedModeProduct (carrierCutJetDensity n vI) (carrierCutJetDensity n wN) p.1 p.2)
        2 phaseFrequencyMeasure ≤ _
      rw [hprod]
      refine (eLpNorm_normalizedModeProduct_cutOrderedJets_first_le n v w ε horder
        (add_nonneg hBv hη.le) (add_nonneg hBw hη.le) a b I N
        (hSup v v₁ a _ hv₁ hvn) (hSup w w₁ b _ hw₁ hwn)
        (carrierCutJetDensity_reality n v hvr) (carrierCutJetDensity_reality n w hwr)).trans ?_
      apply ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left _ (zero_le_one.trans (le_max_left _ _)))
      exact add_le_add (mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono hwH.ne (carrierRescaledNorm_cut_le ε r n w)) (by positivity))
        (mul_le_mul_of_nonneg_right
          (ENNReal.toReal_mono hvH.ne (carrierRescaledNorm_cut_le ε r n v)) (by positivity))
    exact Lp.eLpNorm_le_of_ae_tendsto hSeq
      (fun n => (measurable_from_prod_countable_right
        (normalizedModeProduct_measurable (carrierCutJetDensity_measurable n vI)
          (carrierCutJetDensity_measurable n wN))).aestronglyMeasurable)
      ((measurable_from_prod_countable_right
        (normalizedModeProduct_measurable (measurable_cylinderL2_density vI)
          (measurable_cylinderL2_density wN))).aestronglyMeasurable)
      (ae_tendsto_normalizedModeProduct_carrierCutJetDensity vI wN hvIL)
  have hz : Continuous C := by
    apply ENNReal.continuous_ofReal.comp
    fun_prop
  have hLim : Tendsto (fun n : ℕ => C (1 / ((n : ℝ) + 1))) atTop (𝓝 (C 0)) :=
    hz.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have h := le_of_tendsto_of_tendsto tendsto_const_nhds hLim
    (Eventually.of_forall fun n => hC (1 / ((n : ℝ) + 1)) (by positivity))
  simpa only [C, add_zero, G, L] using h

end QG.Scalar.Geometry.AuxiliaryPrice
