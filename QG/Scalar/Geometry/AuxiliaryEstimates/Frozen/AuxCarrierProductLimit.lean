import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledLeibniz
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedTaylor
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCutReadoutTail
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Exhaust the actual Fourier multipliers by ordinary Fourier cuts while
retaining the physical low endpoints in the rescaled tame estimate. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology ComplexConjugate

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private eventually_mem_cylinderCutSet from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCutLimit
open private eLpNorm_cylinderMode_L1_eq from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private evalMode_add from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualModes

private theorem measurable_cylinderL2_density (v : CylinderL2) (l : ℤ) :
    Measurable (fun k => v (l,k)) :=
  (Lp.stronglyMeasurable v).measurable.comp (measurable_const.prodMk measurable_id)

theorem carrierCutJetDensity_reality (n : ℕ) (v : CylinderL2)
    (hv : ModeConjugateSymmetric (fun l k => v (l,k))) :
    ModeConjugateSymmetric (carrierCutJetDensity n v) := by
  intro l
  filter_upwards [hv l] with k hk
  have he : (-l,-k) ∈ cylinderCutSet n ↔ (l,k) ∈ cylinderCutSet n := by
    simp [cylinderCutSet, Metric.mem_closedBall, dist_zero_right]
  by_cases h : (l,k) ∈ cylinderCutSet n
  · simpa only [carrierCutJetDensity, indicator_of_mem h, indicator_of_mem (he.mpr h)] using hk
  · simp only [carrierCutJetDensity, indicator_of_notMem h, indicator_of_notMem (mt he.mp h), star_zero]

private theorem carrierCutJetDensity_apply_tendsto (v : CylinderL2) (p : PhaseFrequency) :
    Tendsto (fun n => carrierCutJetDensity n v p.1 p.2) atTop (𝓝 (v p)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_mem_cylinderCutSet p] with n hn
  exact (indicator_of_mem hn _).symm

private theorem carrierCutJetDensity_norm_le (n : ℕ) (v : CylinderL2) (p : PhaseFrequency) :
    ‖carrierCutJetDensity n v p.1 p.2‖ ≤ ‖v p‖ := by
  by_cases h : p ∈ cylinderCutSet n
  · simp only [carrierCutJetDensity, indicator_of_mem h, le_refl]
  · simp only [carrierCutJetDensity, indicator_of_notMem h, norm_zero, norm_nonneg]

/-- Convolution of the explicit cut representatives converges almost
everywhere to their full normalized Fourier product. -/
theorem ae_tendsto_normalizedModeProduct_carrierCutJetDensity (v w : CylinderL2)
    (hv : MemLp (⇑v) 1 phaseFrequencyMeasure) :
    ∀ᵐ p ∂phaseFrequencyMeasure,
      Tendsto (fun n => normalizedModeProduct (carrierCutJetDensity n v) (carrierCutJetDensity n w) p.1 p.2)
        atTop (𝓝 (normalizedModeProduct (fun l k => v (l,k)) (fun l k => w (l,k)) p.1 p.2)) := by
  let V (n : ℕ) (p : PhaseFrequency) := carrierCutJetDensity n v p.1 p.2
  let W (n : ℕ) (p : PhaseFrequency) := carrierCutJetDensity n w p.1 p.2
  have hV (n : ℕ) : Measurable (V n) :=
    measurable_from_prod_countable_right (carrierCutJetDensity_measurable n v)
  have hW (n : ℕ) : Measurable (W n) :=
    measurable_from_prod_countable_right (carrierCutJetDensity_measurable n w)
  have hV₁ (n : ℕ) : MemLp (V n) 1 phaseFrequencyMeasure :=
    hv.of_le (hV n).aestronglyMeasurable (.of_forall (carrierCutJetDensity_norm_le n v))
  have hW₂ (n : ℕ) : MemLp (W n) 2 phaseFrequencyMeasure :=
    (Lp.memLp w).of_le (hW n).aestronglyMeasurable (.of_forall (carrierCutJetDensity_norm_le n w))
  have hbase := cylinderConvolutionRaw_ae_modeProduct (f := fun l k => v (l,k)) (g := fun l k => w (l,k))
    (Lp.stronglyMeasurable v).measurable
    (Lp.stronglyMeasurable w).measurable hv (Lp.memLp w)
  have hseq := ae_all_iff.mpr fun n => cylinderConvolutionRaw_ae_modeProduct
    (f := carrierCutJetDensity n v) (g := carrierCutJetDensity n w) (hV n) (hW n) (hV₁ n) (hW₂ n)
  have hInt := cylinderConvolutionRaw_exists_ae (Lp.stronglyMeasurable v).measurable
     (Lp.stronglyMeasurable w).measurable hv (Lp.memLp w)
  filter_upwards [hbase, hseq, hInt] with p hp hs hi
  have hp' : Integrable (fun q => v q * w (p-q)) phaseFrequencyMeasure := hi
  have hlim := tendsto_integral_of_dominated_convergence
    (μ := phaseFrequencyMeasure) (F := fun n q => V n q * W n (p-q))
    (fun q => ‖v q * w (p-q)‖)
    (fun n => ((hV n).mul ((hW n).comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
    hp'.norm (fun n => .of_forall fun q => by
      rw [norm_mul, norm_mul]
      exact mul_le_mul (carrierCutJetDensity_norm_le n v q) (carrierCutJetDensity_norm_le n w (p-q))
        (norm_nonneg _) (norm_nonneg _))
    (.of_forall fun q => (carrierCutJetDensity_apply_tendsto v q).mul (carrierCutJetDensity_apply_tendsto w (p-q)))
  change Tendsto (fun n => cylinderConvolutionRaw (V n) (W n) p) atTop
    (𝓝 (cylinderConvolutionRaw v w p)) at hlim
  change ∀ n, cylinderConvolutionRaw (V n) (W n) p =
    modeProduct (carrierCutJetDensity n v) (carrierCutJetDensity n w) p.1 p.2 at hs
  simp only [hp, hs] at hlim
  exact hlim.const_mul _

/-- Exhausting an unprojected coefficient preserves its physical
supremum up to an arbitrarily small spatially uniform error. -/
theorem eventually_evalMode_cylinderCut_realSup_le
    (v : CylinderL2) (hV : MemLp (⇑v) 1 phaseFrequencyMeasure)
    (hW : eLpNorm (cylinderWeightedMode 3 (fun l k => v (l,k))) 2 phaseFrequencyMeasure < ∞)
    (B η : ℝ) (hη : 0 < η) (hB : ∀ t x, ‖(evalMode 0 (fun l ξ => v (l,ξ)) t x).re‖ ≤ B) :
    ∀ᶠ n : ℕ in atTop, ∀ t x, ‖(evalMode 0 (fun l ξ => cylinderCut n v (l,ξ)) t x).re‖ ≤ B + η := by
  obtain ⟨K,hK,hTail⟩ := exists_evalMode_cylinderCut_jet_tail_bound
  let f : ModeDensity := fun l k => v (l,k)
  let G := K * eLpNorm (cylinderWeightedMode 3 f) 2 phaseFrequencyMeasure
  have hG : G ≠ ∞ := ENNReal.mul_ne_top hK.ne hW.ne
  have hscale : Tendsto (fun n : ℕ => 1 + (n : ℝ)^2) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun n : ℕ => G.toReal * (1 + (n : ℝ)^2)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using (tendsto_inv_atTop_zero.comp hscale).const_mul G.toReal
  filter_upwards [hlim.eventually_lt_const hη] with n hn
  intro t x
  let N : ModeDensity := fun l k => cylinderCut n v (l,k)
  let D : ModeDensity := N-f
  have hNm := measurable_cylinderL2_density (cylinderCut n v)
  have hfm := measurable_cylinderL2_density v
  have hDm (l : ℤ) : Measurable (D l) := (hNm l).sub (hfm l)
  have hN₁ : MemLp (⇑(cylinderCut n v)) 1 phaseFrequencyMeasure :=
    (hV.of_le (measurable_from_prod_countable_right (carrierCutJetDensity_measurable n v)).aestronglyMeasurable
      (.of_forall (carrierCutJetDensity_norm_le n v))).ae_eq (carrierCutJetDensity_ae n v)
  have hF₁ : modeSourceNorm 0 1 f < ∞ :=
    (eLpNorm_cylinderMode_L1_eq f hfm) ▸ hV.eLpNorm_lt_top
  have hD₁ : modeSourceNorm 0 1 D < ∞ := by
    rw [← eLpNorm_cylinderMode_L1_eq D hDm]
    exact (hN₁.sub hV).eLpNorm_lt_top
  have hND : f + D = N := by dsimp [D]; abel
  have he := evalMode_add 0 t x (fun l => (hfm l).aestronglyMeasurable)
    (fun l => (hDm l).aestronglyMeasurable) hF₁ hD₁
  rw [hND] at he
  have hD : ‖evalMode 0 D t x‖ₑ ≤ ENNReal.ofReal ((1 + (n : ℝ)^2)⁻¹) * G := by
    let I : Fin 0 → Index := fun _ => 0
    let vD := cylinderCut n v - v
    have hAE (l : ℤ) : (fun ξ => vD (l,ξ)) =ᵐ[volume] D l :=
      cylinder_ae_section (Lp.coeFn_sub (cylinderCut n v) v) l
    have hb := hTail I ∅ 0 1 n (by simp) v 0 t x
    dsimp only at hb
    simp only [cylinderEnvelopeJet, Finset.prod_empty, one_mul, zero_add, pow_one] at hb
    rw [evalMode_congr_ae 0 t x hAE] at hb
    simpa only [G, f, mul_assoc, mul_left_comm] using hb
  change ‖(evalMode 0 N t x).re‖ ≤ _
  rw [he, Complex.add_re]
  refine (norm_add_le _ _).trans (add_le_add (hB t x) ((Complex.abs_re_le_norm _).trans ?_))
  have hb : ENNReal.ofReal ((1 + (n : ℝ)^2)⁻¹) * G ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG
  have hreal := ENNReal.toReal_mono hb hD
  rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
  exact hreal.trans (by simpa only [mul_comm G.toReal] using hn.le)

/-- The actual normalized Fourier product has the physical tame price
even when a coefficient has infinitely many angular modes. The ordinary
finiteness assumptions enter only the cutoff exhaustion. -/
theorem eLpNorm_cylinderRescaledMode_product_le
    (v w : CylinderL2) (ε : ℝ) (r : ℕ) {Bv Bw : ℝ}
    (hBv : 0 ≤ Bv) (hBw : 0 ≤ Bw)
    (hV₁ : MemLp (⇑v) 1 phaseFrequencyMeasure) (hW₁ : MemLp (⇑w) 1 phaseFrequencyMeasure)
    (hV₃ : eLpNorm (cylinderWeightedMode 3 (fun l k => v (l,k))) 2 phaseFrequencyMeasure < ∞)
    (hW₃ : eLpNorm (cylinderWeightedMode 3 (fun l k => w (l,k))) 2 phaseFrequencyMeasure < ∞)
    (hv : ∀ t x, ‖(evalMode 0 (fun l ξ => v (l,ξ)) t x).re‖ ≤ Bv)
    (hw : ∀ t x, ‖(evalMode 0 (fun l ξ => w (l,ξ)) t x).re‖ ≤ Bw)
    (hvr : ModeConjugateSymmetric (fun l k => v (l,k)))
    (hwr : ModeConjugateSymmetric (fun l k => w (l,k)))
    (hvH : eLpNorm (cylinderRescaledMode ε r (fun l ξ => v (l,ξ))) 2 phaseFrequencyMeasure < ∞)
    (hwH : eLpNorm (cylinderRescaledMode ε r (fun l ξ => w (l,ξ))) 2 phaseFrequencyMeasure < ∞) :
    let Ev := (eLpNorm (cylinderRescaledMode ε r (fun l ξ => v (l,ξ))) 2 phaseFrequencyMeasure).toReal
    let Ew := (eLpNorm (cylinderRescaledMode ε r (fun l ξ => w (l,ξ))) 2 phaseFrequencyMeasure).toReal
    let L := max 1 (Real.exp (Real.log (2 * ((2*r : ℕ) : ℝ)) * ((2*r : ℕ) : ℝ)^2))
    eLpNorm (cylinderRescaledMode ε r (normalizedModeProduct (fun l k => v (l,k)) (fun l k => w (l,k))))
      2 phaseFrequencyMeasure ≤
      (Fintype.card (Fin (2*r) → Option Index) : ℝ≥0∞) * 2^(2*r) * ENNReal.ofReal (L * (Bv * Ew + Ev * Bw)) := by
  intro Ev Ew L
  let F (n : ℕ) := cylinderRescaledMode ε r (normalizedModeProduct (carrierCutJetDensity n v) (carrierCutJetDensity n w))
  let G := cylinderRescaledMode ε r (normalizedModeProduct (fun l k => v (l,k)) (fun l k => w (l,k)))
  let C (η : ℝ) : ℝ≥0∞ := (Fintype.card (Fin (2*r) → Option Index) : ℝ≥0∞) * 2^(2*r) *
    ENNReal.ofReal (L * ((Bv + η) * Ew + Ev * (Bw + η)))
  have hC (η : ℝ) (hη : 0 < η) : eLpNorm G 2 phaseFrequencyMeasure ≤ C η := by
    have hSeq : ∀ᶠ n : ℕ in atTop, eLpNorm (F n) 2 phaseFrequencyMeasure ≤ C η := by
      filter_upwards [eventually_evalMode_cylinderCut_realSup_le v hV₁ hV₃ Bv η hη hv,
        eventually_evalMode_cylinderCut_realSup_le w hW₁ hW₃ Bw η hη hw] with n hvn hwn
      refine (eLpNorm_cylinderRescaledMode_cutRateProduct_le n v w ε r (by positivity) (by positivity)
        hvn hwn (carrierCutJetDensity_reality n v hvr) (carrierCutJetDensity_reality n w hwr)).trans ?_
      apply mul_le_mul' le_rfl
      apply ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left _ (zero_le_one.trans (le_max_left _ _)))
      exact add_le_add (mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono hwH.ne (carrierRescaledNorm_cut_le ε r n w)) (by positivity))
        (mul_le_mul_of_nonneg_right
          (ENNReal.toReal_mono hvH.ne (carrierRescaledNorm_cut_le ε r n v)) (by positivity))
    refine Lp.eLpNorm_le_of_ae_tendsto hSeq (fun n => (cylinderRescaledMode_measurable ε r
      (normalizedModeProduct_measurable (carrierCutJetDensity_measurable n v)
        (carrierCutJetDensity_measurable n w))).aestronglyMeasurable)
      ((cylinderRescaledMode_measurable ε r (normalizedModeProduct_measurable
        (measurable_cylinderL2_density v) (measurable_cylinderL2_density w))).aestronglyMeasurable) ?_
    filter_upwards [ae_tendsto_normalizedModeProduct_carrierCutJetDensity v w hV₁] with p hp
    exact hp.const_mul _
  have hz : Continuous C := (ENNReal.continuous_const_mul
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.pow_lt_top_iff.mpr (Or.inl (by norm_num : (2 : ℝ≥0∞) < ∞))).ne)).comp
      (ENNReal.continuous_ofReal.comp (show Continuous (fun η : ℝ => L * ((Bv + η) * Ew + Ev * (Bw + η))) by
        fun_prop))
  have hLim : Tendsto (fun n : ℕ => C (1 / ((n : ℝ) + 1))) atTop (𝓝 (C 0)) :=
    hz.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hb := le_of_tendsto_of_tendsto tendsto_const_nhds hLim
    (Eventually.of_forall fun n => hC ((1 : ℝ) / ((n : ℝ) + 1)) (by positivity))
  simpa only [C, add_zero, G] using hb

end QG.Scalar.Geometry.AuxiliaryPrice
