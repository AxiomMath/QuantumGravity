import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFourierBudget
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureRadialLaw
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureModularMoment

/-! The positive and modular leakage consequences on the original spectral cuts. -/

noncomputable section

open MeasureTheory Metric Set QG.ScalarModel QG.Recognition
open scoped ENNReal

namespace QG.Scalar.Laboratory

open private areaEnclosureProjection_contract from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureLayerCake
open private areaEnclosureProjection_split from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureModularMoment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {H : Hilbert}

private theorem enclosureProjection_norm_mono (P : Spectrum H) (v : H.E)
    {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T) (h : S ⊆ T) :
    ‖P.P S v‖ ≤ ‖P.P T v‖ := by
  have hProd : P.P S = P.P S * P.P T := by
    rw [← P.inter _ _ hS hT, inter_eq_left.mpr h]
  exact le_trans (le_of_eq (congrArg (fun Q : Op H => ‖Q v‖) hProd))
    (areaEnclosureProjection_contract P (P.P T v) hS)

/-- The full positive-frequency norm follows from the actual high spectral
tail, with the original weighted law. The low piece is interpolated and the
remaining high tail is absorbed into the same Hölder estimate. -/
theorem areaEnclosurePropagation_of_radialLaw (P : Spectrum H) (v : H.E)
    (G : ℂ → E) (hG : Differentiable ℂ G)
    {C d M R : ℝ} (hC : 1 ≤ C) (hd : 0 ≤ d) (hM : ‖v‖ ≤ M) (hR : 1 ≤ R)
    (hLaw : P.law v = areaEnclosureRadialLaw (fun p => G p))
    (hCircle : ∀ z ∈ sphere (0 : ℂ) (576*R), ‖G z‖ ≤ C*Real.exp (d*R)*M) :
    let α := areaRadialPropagationExponent
    ‖v‖ ≤ Real.exp ((Real.log (592*C^(1-α))+(d+1)*(1-α))*R) *
      M^(1-α)*‖P.P (Ioi R) v‖^α := by
  intro α
  have hMnon : 0 ≤ M := (norm_nonneg v).trans hM
  by_cases hv : v = 0
  · rw [hv, norm_zero]
    positivity
  have hM₀ := (norm_pos_iff.mpr hv).trans_le hM
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  let ε := ‖P.P (Ioi R) v‖
  let B := 296*C^(1-α)*Real.exp ((d+1)*(1-α)*R)
  have hα : 0 < α := areaRadialPropagationExponent_mem.1
  have hα' : 0 < 1-α := sub_pos.mpr areaRadialPropagationExponent_mem.2
  have hεM : ε ≤ M := (areaEnclosureProjection_contract P v measurableSet_Ioi).trans hM
  have hF : Continuous (fun p : ℝ => G p) := hG.continuous.comp Complex.continuous_ofReal
  have hObs : areaRadialNorm (fun p : ℝ => G p) R (2*R) ≤ ε := by
    rw [← areaEnclosureRadialProjection_band P v hF hLaw hR₀]
    exact enclosureProjection_norm_mono P v measurableSet_Ioc measurableSet_Ioi
      (fun _ hx => hx.1)
  have hp := (areaEnclosureHolder_of_exponentialCircle G hG hC hd hM₀ hR hCircle).1 ε hObs hεM
  have hB : 1 ≤ B := by
    unfold B
    have h₁ := Real.one_le_rpow hC hα'.le
    have h₂ := Real.one_le_exp_iff.mpr
      (show 0 ≤ (d+1)*(1-α)*R by positivity)
    exact le_trans (by norm_num : (1 : ℝ) ≤ 296 * 1 * 1)
      (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num)) h₂ (by norm_num) (by positivity))
  have hTail : ε ≤ B*M^(1-α)*ε^α := by
    have hε : 0 ≤ ε := norm_nonneg _
    calc
      ε = ε^(1-α)*ε^α := by
        rw [← Real.rpow_add_of_nonneg hε hα'.le hα.le, sub_add_cancel, Real.rpow_one]
      _ ≤ M^(1-α)*ε^α := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hε hεM hα'.le)
        (Real.rpow_nonneg hε _)
      _ ≤ B*M^(1-α)*ε^α := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) hB
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  let D := 592*C^(1-α)
  have hD : 0 < D := by unfold D; positivity
  have hD₁ : 1 ≤ D := by
    unfold D
    exact (by norm_num : (1 : ℝ) ≤ 592*1).trans
      (mul_le_mul_of_nonneg_left (Real.one_le_rpow hC hα'.le) (by norm_num))
  have hExp : B + B ≤ Real.exp ((Real.log D+(d+1)*(1-α))*R) := by
    calc
      _ = D*Real.exp ((d+1)*(1-α)*R) := by unfold D B; ring
      _ = Real.exp (Real.log D+(d+1)*(1-α)*R) := by rw [Real.exp_add, Real.exp_log hD]
      _ ≤ _ := Real.exp_le_exp.mpr (by
        have hh := mul_le_mul_of_nonneg_left hR (Real.log_nonneg hD₁)
        nlinarith only [hh])
  calc
    ‖v‖ ≤ ‖P.P (Iic R) v‖ + ε := by
      nth_rewrite 1 [← areaEnclosureProjection_split P R v]
      exact norm_add_le _ _
    _ ≤ areaRadialNorm (fun p : ℝ => G p) 0 (2*R) + ε := by
      refine add_le_add ?_ le_rfl
      rw [← areaEnclosureRadialProjection_low P v hF hLaw]
      exact enclosureProjection_norm_mono P v measurableSet_Iic measurableSet_Iic
        (Iic_subset_Iic.mpr (by linarith only [hR₀]))
    _ ≤ B*M^(1-α)*ε^α + B*M^(1-α)*ε^α := add_le_add hp hTail
    _ = (B+B)*M^(1-α)*ε^α := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hExp (by positivity))
      (Real.rpow_nonneg (norm_nonneg _) _)

/-- The modular leakage estimate on one vector in the modular band, using
the actual reflected Tomita amplitude and the positive radial law. Here
the circle budget corresponds to real-part norms summing to at most two. -/
theorem areaEnclosureModularVector_of_radialLaw (P : Spectrum H) (v sV : H.E)
    (G GS : ℂ → E) (hG : Differentiable ℂ G) (hGS : Continuous GS)
    {C d T u : ℝ} (hC : 1 ≤ C) (hd : 0 ≤ d) (hT : 1 ≤ T) (hu : 1 ≤ u)
    (hLaw : P.law v = areaEnclosureRadialLaw (fun p => G p))
    (hTomitaLaw : P.law sV = areaEnclosureRadialLaw (fun p => GS p))
    (hReflect : ∀ p : ℝ, ‖GS p‖ = ‖G ((-p : ℝ) : ℂ)‖)
    (hCircle : ∀ z ∈ sphere (0 : ℂ) (576*T), ‖G z‖ ≤ C*Real.exp (d*T)*2)
    (hTomitaDecay : ‖sV‖ ≤ Real.exp (-u/2)) :
    let α := areaRadialPropagationExponent
    ‖P.P (Iic T) v‖ ≤
       (296*C^(1-α)*(2 : ℝ)^(1-α)) * Real.exp (((d+1)*(1-α))*T-(α/2)*u) := by
  intro α
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  have hF : Continuous (fun p : ℝ => G p) := hG.continuous.comp Complex.continuous_ofReal
  have hFS : Continuous (fun p : ℝ => GS p) := hGS.comp Complex.continuous_ofReal
  have hObs : areaRadialNorm (fun p : ℝ => G p) (-(2*T)) (-T) ≤ Real.exp (-u/2) := by
    rw [areaEnclosureRadialNorm_reflect hReflect hT₀,
      ← areaEnclosureRadialProjection_band P sV hFS hTomitaLaw hT₀]
    exact (areaEnclosureProjection_contract P sV measurableSet_Ioc).trans hTomitaDecay
  have hε : Real.exp (-u/2) ≤ 2 :=
    ((Real.exp_le_one_iff.mpr (by linarith only [hu]))).trans (by norm_num)
  rw [areaEnclosureRadialProjection_low P v hF hLaw]
  refine ((areaEnclosureHolder_of_exponentialCircle G hG hC hd (by norm_num : 0 < (2 : ℝ))
    hT hCircle).2 _ hObs hε).trans_eq ?_
  rw [← Real.exp_mul]
  have he : (d+1)*(1-α)*T - α/2*u = (d+1)*(1-α)*T + (-u/2)*α := by ring
  rw [he, Real.exp_add]
  ring

open private areaEnclosureLaw_event from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureLayerCake

/-- A vector in the high modular projection belongs to the maximal
e^(-k/2) domain, with the spectral operator norm bound there. The Tomita
polar identity transfers this bound to its actual antilinear image. -/
theorem areaEnclosureHalfModularGraph_cut (K : Spectrum H) (v : H.E) (u : ℝ)
    (hFix : K.P (Ioi u) v = v) :
    ∃ w : H.E, Graph (K.mult (fun k : ℝ => (Real.exp (-k/2) : ℂ))) v w ∧
      ‖w‖ ≤ Real.exp (-u/2)*‖v‖ := by
  let := K.finite v
  have hLow : K.P (Iic u) v = 0 := by
    have hs := areaEnclosureProjection_split K u v
    rw [hFix] at hs
    exact add_right_cancel (hs.trans (zero_add v).symm)
  have hZero : K.law v (Iic u) = 0 := by
    rw [areaEnclosureLaw_event _ _ measurableSet_Iic, hLow, norm_zero, zero_pow (by norm_num),
      ENNReal.ofReal_zero]
  have hAE : ∀ᵐ k ∂K.law v, u < k := by
    rw [ae_iff]
    simp only [not_lt]
    exact hZero
  let m := fun k : ℝ => (Real.exp (-k/2) : ℂ)
  have hm : Measurable m := by unfold m; fun_prop
  let B := Real.exp (-u/2)
  have hDom : ∀ᵐ k ∂K.law v, ‖‖m k‖^2‖ ≤ B^2 := by
    filter_upwards [hAE] with k hk
    rw [Real.norm_of_nonneg (sq_nonneg _),
      show m k = (Real.exp (-k/2) : ℂ) from rfl, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact pow_le_pow_left₀ (Real.exp_nonneg _)
      (Real.exp_le_exp.mpr (by linarith only [hk])) 2
  have hi : Integrable (fun k => ‖m k‖^2) (K.law v) :=
    (integrable_const (B^2)).mono' (hm.norm.pow_const 2).aestronglyMeasurable hDom
  have hvDom := (K.domain _ hm v).mpr hi
  let w := K.mult m ⟨v, hvDom⟩
  have hGraph : Graph (K.mult m) v w := ⟨hvDom, rfl⟩
  refine ⟨w, hGraph, ?_⟩
  have hμ : (K.law v).real univ = ‖v‖^2 := by
    rw [K.mass _ _ MeasurableSet.univ, K.unit, one_apply_eq_self]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [graphNorm K hm hGraph, mul_pow]
  calc
    _ ≤ ∫ _ : ℝ, B^2 ∂K.law v := by
      exact integral_mono_ae hi (integrable_const _) (hDom.mono fun k hk =>
        (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at hk))
    _ = _ := by rw [integral_const, smul_eq_mul, hμ, mul_comm]

/-- The unit-vector estimate lifts to the actual operator norm in the book's
order. Adjoint reverses the order of the orthogonal spectral projections. -/
theorem areaEnclosureProjectionProduct_of_unitVectors (K P : Spectrum H) (u T : ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (hUnit : ∀ v : H.E, K.P (Ioi u) v = v → ‖v‖ = 1 → ‖P.P (Iic T) v‖ ≤ B) :
    ‖K.P (Ioi u) * P.P (Iic T)‖ ≤ B := by
  let Q := K.P (Ioi u)
  let L := P.P (Iic T)
  have hQ : Q*Q = Q := by
    rw [← K.inter _ _ measurableSet_Ioi measurableSet_Ioi, inter_self]
  have hAdj : star (L*Q) = Q*L := by
    rw [star_mul, (K.symm _ measurableSet_Ioi).star_eq, (P.symm _ measurableSet_Iic).star_eq]
  rw [← hAdj, norm_star]
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro v
  by_cases hv : Q v = 0
  · change ‖L (Q v)‖ ≤ _
    rw [hv, map_zero, norm_zero]
    positivity
  let r := ‖Q v‖
  have hr : 0 < r := norm_pos_iff.mpr hv
  let w := ((r : ℂ)⁻¹) • Q v
  have hFix : Q w = w := by
    have hh : Q (Q v) = Q v := congrArg (fun U : Op H => U v) hQ
    simp only [w, map_smul, hh]
  have hNorm : ‖w‖ = 1 := by
    rw [show w = ((r : ℂ)⁻¹) • Q v from rfl, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hr.le, show ‖Q v‖ = r from rfl, inv_mul_cancel₀ hr.ne']
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hScale : (r : ℂ) • w = Q v := by
    rw [show w = ((r : ℂ)⁻¹) • Q v from rfl, smul_smul, mul_inv_cancel₀ hrC, one_smul]
  calc
    ‖(L*Q) v‖ = ‖L ((r : ℂ) • w)‖ := by rw [hScale]; rfl
    _ = r * ‖L w‖ := by rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    _ ≤ r*B := mul_le_mul_of_nonneg_left (hUnit w hFix hNorm) hr.le
    _ ≤ B*‖v‖ := by
      rw [mul_comm r B]
      exact mul_le_mul_of_nonneg_left (areaEnclosureProjection_contract K v measurableSet_Ioi) hB

end QG.Scalar.Laboratory
