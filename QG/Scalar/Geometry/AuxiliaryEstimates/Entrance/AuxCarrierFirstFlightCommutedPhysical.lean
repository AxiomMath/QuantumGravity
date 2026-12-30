import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstFlightCommutedOrbit

/-! Prices for the original quadratic mean entrance and the uncut physical rate. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private contDiff_mean_line from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedLocalizedMeanDerivatives
open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace

set_option maxRecDepth 6000
set_option maxHeartbeats 8000000

/-- The original time-rate entrance has a quadratic phase-zero
majorant after any covered ordinary directional multiplier. -/
theorem carrierCut_axis_entrance_majorant (Q : ℝ) (n : ℕ) (i : Axis) (d : ℕ) (hd : d ≤ 44)
    (v : CylinderL2) (V : ModeDensity)
    (hv : ⇑v =ᵐ[phaseFrequencyMeasure] fun p => V p.1 p.2)
    {L : ℝ≥0∞} (hL : L < ∞) (hV : CarrierSlowBound Q 1 V L) :
    ∃ b : Space3 → ℝ, Integrable b volume ∧
      (∀ᵐ k ∂volume, ‖(carrierCutAxisJet n i d (cylinderCut n v)) (0,k)‖ ≤ b k) ∧
      (∫ k, b k) ≤ L.toReal := by
  let W := carrierMeanMode V
  let w := weightedMode d W 0
  have hw : eLpNorm w 1 volume ≤ L :=
    (ENNReal.le_tsum (f := fun l => eLpNorm (weightedMode d W l) 1 volume) 0).trans
      ((modeSourceNorm_order_mono hd 1 W).trans (carrierSlowBound_iff.mp hV).2)
  have hwi : Integrable w volume := memLp_one_iff_integrable.mp (hw.trans_lt hL)
  refine ⟨fun k => ‖w k‖,hwi.norm,?_,?_⟩
  · filter_upwards [cylinder_ae_section (carrierCutAxisJet_ae n i d (cylinderCut n v)) 0,
      cylinder_ae_section (cylinderCut_ae n v) 0,cylinder_ae_section hv 0] with k hD hCut hk
    have hwk : ‖w k‖ = bracket k ^ d * ‖V 0 k‖ := by
      simp [w,W,norm_weightedMode,auxModeWeight,carrierMeanMode]
    by_cases hp : ((0 : ℤ),k) ∈ cylinderCutSet n
    · simp only [Set.indicator_of_mem hp] at hD hCut
      rw [hD,hCut,hk,norm_mul,norm_pow,hwk]
      have h := (norm_auxModeMultiplier_le 0 i 0 k).trans (phaseFrequency_norm_le 0 ((0 : ℤ),k))
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ d) (norm_nonneg _)
      simpa [auxModeWeight] using h
    · simp only [Set.indicator_of_notMem hp] at hD
      rw [hD,norm_zero]
      exact norm_nonneg _
  · rw [integral_norm_eq_lintegral_enorm hwi.aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_enorm hwi.aestronglyMeasurable]
    exact ENNReal.toReal_mono hL.ne hw

/-- A smooth real-valued complex readout keeps its iterated ordinary
derivatives in the real subspace. -/
theorem norm_iteratedDeriv_eq_abs_re_of_real {f : ℝ → ℂ} (d : ℕ) (h : ContDiff ℝ d f)
    (hf : ∀ r, (f r).im = 0) (r : ℝ) :
    ‖iteratedDeriv d f r‖ = |(iteratedDeriv d f r).re| := by
  have hi : ∀ r, (iteratedDeriv d f r).im = 0 := by
    induction d with
    | zero => simpa only [iteratedDeriv_zero] using hf
    | succ d ih =>
      intro r
      have hm : ContDiff ℝ d f := h.of_le (by exact_mod_cast Nat.le_succ d)
      have hS : Differentiable ℝ (iteratedDeriv d f) :=
        h.differentiable_iteratedDeriv' d
      have hFunc : (fun r => (iteratedDeriv d f r).im) = fun _ => (0 : ℝ) := funext (ih hm)
      have hD := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (hS r).hasDerivAt
      have he := hD.deriv
      change deriv (fun r => (iteratedDeriv d f r).im) r = (deriv (iteratedDeriv d f) r).im at he
      rw [hFunc,deriv_const] at he
      simpa only [iteratedDeriv_succ] using he.symm
  let w := iteratedDeriv d f r
  have hReal : w = (w.re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa only [Complex.ofReal_im] using hi r
  rw [show ‖w‖ = ‖(w.re : ℂ)‖ from congrArg norm hReal,Complex.norm_real,Real.norm_eq_abs]

/-- The actual old uncut time rate inherits a complex phase-mean
derivative cap from the commuted real cutoff rate. -/
theorem CarrierUncutComparison.axis_timeMean_norm_le_of_commuted_cutoff
    {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
    {Q ρ S B η : ℝ} {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
    {U : CarrierUncutEvolution c P M Q ρ a v₀} {u : ℕ → ℝ → CylinderReducedState}
    (C : CarrierUncutComparison S B U u)
    (hOrd : CarrierOrdinaryFortyFour S η (Icc (-ρ) ρ) U.state)
    (hCutOrd : ∀ᶠ n : ℕ in atTop, CarrierOrdinaryFortyFour S η (Icc (-ρ) ρ) (u n))
    {L : ℝ} (hCut : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Ioo (-ρ) ρ, ∀ j x i (d : ℕ), d ≤ 11 →
      |(iteratedDeriv d (fun r : ℝ =>
        carrierCutMeanReadout n (x + r • axis i) (u n t (.inr (0,j)))) 0).re| ≤ L) :
    ∀ t ∈ Ioo (-ρ) ρ, ∀ j x i (d : ℕ), d ≤ 11 →
      ‖iteratedDeriv d (fun r : ℝ =>
        carrierMeanReadout (fun l k => U.state t (.inr (0,j)) (l,k)) (x + r • axis i)) 0‖ ≤ L := by
  intro t ht j x i d hd
  let f : ModeDensity := fun l k => U.state t (.inr (0,j)) (l,k)
  have hf (l : ℤ) : Measurable (f l) :=
    (Lp.stronglyMeasurable (U.state t (.inr (0,j)))).measurable.comp (measurable_const.prodMk measurable_id)
  have hIdx : t ∈ Icc (-ρ) ρ := Ioo_subset_Icc_self ht
  have h₁ := (modeSourceNorm_order_mono (hd.trans (by decide : 11 ≤ 20)) 1 f).trans_lt
    (hOrd.rate_modeSourceNorm_lt_top hIdx (0,j))
  have hSym : ModeConjugateSymmetric f :=
    (cylinderRealityReflection_eq_iff _).mp (U.real t hIdx (.inr (0,j)))
  have hMeanSym : ModeConjugateSymmetric (carrierMeanMode f) := by
    intro l
    by_cases h : l = 0
    · subst l
      simpa only [carrierMeanMode,neg_zero,ite_true] using hSym 0
    · have h' : -l ≠ 0 := neg_ne_zero.mpr h
      simp [carrierMeanMode,h,h']
  have hReal (r : ℝ) : (carrierMeanReadout f (x+r • axis i)).im = 0 := by
    rw [← evalMode_carrierMeanMode 0 0 f,
      evalMode_eq_ofReal_re hMeanSym 0 (x+r • axis i),Complex.ofReal_im]
  exact (norm_iteratedDeriv_eq_abs_re_of_real d (contDiff_mean_line hf d h₁ x i) hReal 0).trans_le
    (C.axis_timeMean_le_of_commuted_cutoff hCutOrd hCut t ht j x i d hd)

end QG.Scalar.Geometry.AuxiliaryPrice
