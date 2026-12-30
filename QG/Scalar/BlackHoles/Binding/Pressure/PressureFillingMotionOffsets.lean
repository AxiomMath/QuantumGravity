import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingGatedCross
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPhysicalMotion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Uniform displacement bounds on the retained Gram range. -/

noncomputable section

open Filter FourierTransform Function QG.ScalarModel Set
open MeasureTheory hiding average
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace Matrix

namespace QG.Scalar.Binding.PressureFillingMotionOffsets

open PressureFillingSemiclassical (Spatial positiveSymbol positiveSymbol_smooth positiveSymbol_compact
  kernelOperator kernelOperator_norm)
open PressureFillingWeylHilbert (ComponentSpace FillingOperators componentOperator componentOperator_apply)
open PressureFillingWeylConjugateMotion (positionMotion)
open PressureFillingGateCovariance (componentMotion componentMotion_norm componentSpin componentMotion_apply_spinFirst
  componentSpin_norm componentSpin_apply componentRotation componentGate_commutes_motion
  fourier_positionMotion_ae translationPhase)
open PressureFillingGatedCross (diagonal diagonal_apply filling_retained_factor)
open PressureFillingWeylComposition (HasPositionWeylKernel weylFourier_intertwines)
open PressureFillingWeylProduct (positionFourier positionFourier_jet FourierJet momentumKernel inverseWeight)
open PressureFillingRetainedSupport (retained_fourier_support)
open PressureFillingOneParticle (embed momentumAmp retained_le_screened screened)
open PressureFillingPhysicalMotion (screenedMotion screenedMotion_refl_apply embed_boost_rest embed_rotation embed_translation)
open private average positionFourier_decay inverseWeight_integrable from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylProduct

private abbrev F := Lp.fourierTransformₗᵢ Space3 ℂ
private abbrev identity := LinearIsometryEquiv.refl ℝ Space3

private theorem componentwise_norm_le (u v : ComponentSpace Component) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ‖u i‖ ≤ C * ‖v i‖) : ‖u‖ ≤ C * ‖v‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, ← Real.sqrt_sq hC, ← Real.sqrt_mul (sq_nonneg C)]
  apply Real.sqrt_le_sqrt
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (pow_le_pow_left₀ (norm_nonneg _) (h i) 2).trans_eq
    (mul_pow _ _ _)

private theorem translationPhase_sub_one_le (y p : Space3) :
    ‖translationPhase y p - 1‖ ≤ 2 * Real.pi * ‖y‖ * ‖p‖ := by
  rw [translationPhase, mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  simp only [Real.norm_eq_abs, neg_mul, abs_neg, abs_mul, Nat.abs_ofNat,
    abs_of_pos Real.pi_pos]
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left (abs_real_inner_le_norm y p) (mul_nonneg zero_le_two Real.pi_pos.le)

private theorem scalar_translation_offset {B : ℝ} (hB : 0 ≤ B) (y : Space3) (u : Spatial)
    (hu : ∀ᵐ p ∂volume, B < ‖p‖ → F u p = 0) :
    ‖positionMotion identity y u - u‖ ≤ 2 * Real.pi * ‖y‖ * B * ‖u‖ := by
  let C := 2 * Real.pi * ‖y‖ * B
  have hC : 0 ≤ C := by dsimp [C]; positivity
  change _ ≤ C * ‖u‖
  rw [← F.norm_map (positionMotion identity y u - u), map_sub, ← F.norm_map u,
    ← Real.norm_of_nonneg hC, ← norm_smul C (F u)]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (F (positionMotion identity y u)) (F u),
    fourier_positionMotion_ae identity y u, Lp.coeFn_smul C (F u), hu] with p h₁ h₂ h₃ hp
  change F (positionMotion identity y u) p = _ at h₂
  have hRefl : identity.symm p = p := rfl
  rw [hRefl] at h₂
  rw [h₁, Pi.sub_apply, h₂, h₃]
  change ‖translationPhase y p * F u p - F u p‖ ≤ ‖C • F u p‖
  rw [← sub_one_mul, norm_mul, norm_smul, Real.norm_of_nonneg hC]
  by_cases h : B < ‖p‖
  · rw [hp h, norm_zero, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right
      ((translationPhase_sub_one_le y p).trans
        (mul_le_mul_of_nonneg_left (le_of_not_gt h) (by positivity))) (norm_nonneg _)

private theorem retained_angular_bound {b α β δ ε αGate βGate d K : ℝ} (hK : 0 < K)
    (hβ : 0 ≤ βGate) (hd : 0 < d) (W : FillingOperators b α β δ ε αGate βGate d K)
    (E : Submodule ℂ (ComponentSpace Component)) (D : E ≃L[ℂ] E)
    (hD : ∀ u, (D u : ComponentSpace Component) = (W.sandwich.adjoint.comp W.sandwich) u)
    (u : E) :
    ∀ᵐ p ∂volume, βGate * (K / (2 * Real.pi)) < ‖p‖ → momentumAmp u p = 0 := by
  have hL : 0 < K / (2 * Real.pi) := by positivity
  filter_upwards [retained_fourier_support hβ hd W E D hD u] with p hp hout
  refine hp.1 (fun h => (not_lt_of_ge ?_) h.2)
  unfold average
  rw [smul_zero, add_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
  rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ hL]
  exact hout.le

/-- Exact band support bounds the canonical translation displacement in a
chart of physical length `a`, uniformly on the whole retained Gram range. -/
theorem retained_embed_translation_offset {c : Constants} (x : Realized c)
    {b α β δ ε αGate βGate d K a : ℝ} (hK : 0 < K) (ha : 0 < a)
    (hβ : 0 ≤ βGate) (hd : 0 < d)
    (W : FillingOperators b α β δ ε αGate βGate d K)
    (E : Submodule ℂ (ComponentSpace Component)) (D : E ≃L[ℂ] E)
    (hD : ∀ u, (D u : ComponentSpace Component) = (W.sandwich.adjoint.comp W.sandwich) u)
    (u : E) (z : Space3) :
    let v : screened := ⟨u.val, retained_le_screened hK hβ hd W E D hD u.property⟩
    ‖PressureFillingNeutralSpectral.translation x z (embed x ha v) - embed x ha v‖ ≤
      βGate * K * (c.length / a) * ‖z‖ * ‖u‖ := by
  intro v
  let y := -(c.length / a) • z
  let B := βGate * (K / (2 * Real.pi))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hLength : 0 ≤ c.length / a := div_nonneg (Real.sqrt_nonneg _) ha.le
  rw [← embed_translation x ha, ← map_sub, LinearIsometry.norm_map]
  change ‖(screenedMotion identity y v : ComponentSpace Component) - v.val‖ ≤ _
  have h : ‖(screenedMotion identity y v : ComponentSpace Component) - v.val‖ ≤
      2 * Real.pi * ‖y‖ * B * ‖u‖ := by
    apply componentwise_norm_le _ v.val (by positivity : 0 ≤ 2 * Real.pi * ‖y‖ * B)
    intro i
    change ‖(screenedMotion identity y v).val i - v.val i‖ ≤ _
    rw [screenedMotion_refl_apply]
    apply scalar_translation_offset hB
    exact (retained_angular_bound hK hβ hd W E D hD u).mono fun p hp hpB =>
      congrFun (hp hpB) i
  refine h.trans_eq ?_
  rw [show ‖y‖ = (c.length / a) * ‖z‖ by
    rw [show y = -(c.length / a) • z from rfl, norm_smul, norm_neg, Real.norm_of_nonneg hLength]]
  dsimp [B]
  field_simp [Real.pi_ne_zero]


/-- Operator-norm distance of the inverse spatial rotation from the identity. -/
def rotationDistance (R : Space3 ≃ₗᵢ[ℝ] Space3) : ℝ :=
  ‖R.symm.toLinearIsometry.toContinuousLinearMap - ContinuousLinearMap.id ℝ Space3‖

theorem rotationDistance_nonneg (R : Space3 ≃ₗᵢ[ℝ] Space3) : 0 ≤ rotationDistance R :=
  norm_nonneg _

private theorem inverse_rotation_displacement (R : Space3 ≃ₗᵢ[ℝ] Space3) (p : Space3) :
    ‖R.symm p - p‖ ≤ rotationDistance R * ‖p‖ :=
  (R.symm.toLinearIsometry.toContinuousLinearMap - ContinuousLinearMap.id ℝ Space3).le_opNorm p

private theorem forward_rotation_displacement (R : Space3 ≃ₗᵢ[ℝ] Space3) (p : Space3) :
    ‖R p - p‖ ≤ rotationDistance R * ‖p‖ := by
  rw [← R.symm.norm_map (R p - p), map_sub, R.symm_apply_apply, norm_sub_rev]
  exact inverse_rotation_displacement R p

private theorem phase_difference (s t : ℝ) :
    ‖Complex.exp (↑s * Complex.I) - Complex.exp (↑t * Complex.I)‖ ≤ ‖s - t‖ := by
  have he :
      Complex.exp (↑s * Complex.I) - Complex.exp (↑t * Complex.I) =
      (Complex.exp (↑(s-t) * Complex.I) - 1) * Complex.exp (↑t * Complex.I) := by
    rw [sub_mul, one_mul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, mul_comm _ Complex.I]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem positionFourier_displacement {a : Space3 × Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    ∃ M ≥ 0, ∀ d e ξ : Space3, ‖positionFourier a d ξ - positionFourier a e ξ‖ ≤ M * ‖d - e‖ := by
  obtain ⟨B, hB, hB₁⟩ := hc.exists_bound_iteratedFDeriv ha 0
  obtain ⟨r, hr⟩ := (hc.image continuous_fst).isBounded.subset_closedBall (0 : Space3)
  let S := Metric.closedBall (0 : Space3) (max r 0)
  let M := 2 * Real.pi * max r 0 * B
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hSupp (x ξ : Space3) (hx : a (x,ξ) ≠ 0) : x ∈ S := by
    exact Metric.closedBall_subset_closedBall (le_max_left r 0)
      (hr ⟨(x,ξ), subset_closure hx, rfl⟩)
  refine ⟨M * (volume : Measure Space3).real S, by positivity, ?_⟩
  intro d e ξ
  let f (v x : Space3) := Complex.exp (↑(-2 * Real.pi * ⟪x,v⟫_ℝ) * Complex.I) * a (x,ξ)
  have hf (v : Space3) : Integrable (f v) := by
    have hcont : Continuous (f v) := by dsimp [f]; fun_prop
    apply hcont.integrable_of_hasCompactSupport
    apply (isCompact_closedBall (0 : Space3) (max r 0)).of_isClosed_subset isClosed_closure
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    exact hSupp x ξ (fun hz => hx (by simp [f, hz]))
  have hF (v : Space3) : positionFourier a v ξ = ∫ x, f v x := by
    rw [positionFourier, Real.fourier_eq']
    rfl
  rw [hF d, hF e, ← integral_sub (hf d) (hf e)]
  let g := S.indicator (fun _ => M * ‖d - e‖)
  have hg : Integrable g :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  have hle (x : Space3) : ‖f d x - f e x‖ ≤ g x := by
    by_cases hx : x ∈ S
    · rw [show g x = M * ‖d-e‖ from indicator_of_mem hx _]
      have hx' : ‖x‖ ≤ max r 0 := by simpa [S, Metric.mem_closedBall] using hx
      have hAx : ‖a (x,ξ)‖ ≤ B := by
        simpa only [norm_iteratedFDeriv_zero] using hB₁ 0 le_rfl (x,ξ)
      have hP := phase_difference (-2 * Real.pi * ⟪x,d⟫_ℝ) (-2 * Real.pi * ⟪x,e⟫_ℝ)
      rw [← mul_sub, ← inner_sub_right] at hP
      have hAbs : ‖-2 * Real.pi * ⟪x, d-e⟫_ℝ‖ = 2 * Real.pi * |⟪x, d-e⟫_ℝ| := by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos]
        norm_num
      simp only [f, ← sub_mul, norm_mul]
      calc
        _ ≤ (2 * Real.pi * |⟪x, d-e⟫_ℝ|) * B :=
          mul_le_mul (hP.trans_eq hAbs) hAx (norm_nonneg _) (by positivity)
        _ ≤ (2 * Real.pi * (max r 0 * ‖d-e‖)) * B := by
          gcongr
          exact (abs_real_inner_le_norm x (d-e)).trans (mul_le_mul_of_nonneg_right hx' (norm_nonneg _))
        _ = _ := by dsimp [M]; ring
    · have ha₀ : a (x,ξ) = 0 := by by_contra hz; exact hx (hSupp x ξ hz)
      simp [g, hx, f, ha₀]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    ((hf d).sub (hf e)).norm hg hle).trans_eq ?_)
  rw [show (∫ x, g x) = ∫ x in S, M * ‖d-e‖ from
    integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const, smul_eq_mul]
  ring


open PressureFillingWeylComposition (rowRead kernelOperator_ae_rowRead momentumOperator)
open private momentumKernel_measurable momentumKernel_bound fourthWeight_memLp fourthWeight_integrable
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylComposition
open private positionFourier_zero_outside from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylTraceRemainder
open private boundedMultiplier boundedMultiplier_read from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylHilbert

private def frequencyBall (B : ℝ) : Set Space3 := Metric.closedBall 0 B

private theorem frequencyBall_measurable (B : ℝ) : MeasurableSet (frequencyBall B) :=
  Metric.isClosed_closedBall.measurableSet

private def ballMultiplier (B : ℝ) : Spatial →L[ℂ] Spatial :=
  boundedMultiplier ((measurable_const (a := (1 : ℂ))).indicator (frequencyBall_measurable B))
    zero_le_one fun p => by
      by_cases hp : p ∈ frequencyBall B <;> simp [hp]

private def frequencyCutoff (B : ℝ) (u : Spatial) : Spatial :=
  F.symm (ballMultiplier B (F u))

private theorem frequencyCutoff_read (B : ℝ) (u : Spatial) :
    (F (frequencyCutoff B u) : Space3 → ℂ) =ᵐ[volume]
      fun p => (frequencyBall B).indicator (fun _ => (1 : ℂ)) p * F u p := by
  unfold frequencyCutoff
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact boundedMultiplier_read _ _ _ _

private theorem frequencyBall_mem {B : ℝ} {p : Space3} :
    p ∈ frequencyBall B ↔ ‖p‖ ≤ B := by
  rw [frequencyBall, Metric.mem_closedBall, dist_zero_right]

private theorem momentum_row_integrable {f : Space3 → Space3 → ℂ} {A J K : ℝ}
    (hf : FourierJet f A J) (u : Spatial) (p : Space3) :
    Integrable (fun z => momentumKernel f K (p,z) * u (p+z)) := by
  have hmeas : Measurable (fun z : Space3 => momentumKernel f K (p,z)) :=
    (momentumKernel_measurable hf K).comp (measurable_const.prodMk measurable_id)
  have hk : MemLp (fun z => momentumKernel f K (p,z)) 2 volume := by
    apply (fourthWeight_memLp.const_smul A).mono' hmeas.aestronglyMeasurable
    filter_upwards with z
    simpa only [Pi.smul_apply, smul_eq_mul] using momentumKernel_bound hf K p z
  exact hk.integrable_mul ((Lp.memLp u).comp_measurePreserving (measurePreserving_add_left volume p))

private theorem momentum_row_rotation_difference {f : Space3 → Space3 → ℂ} {A J K : ℝ}
    (hf : FourierJet f A J) (R : Space3 ≃ₗᵢ[ℝ] Space3) (u : Spatial) (p : Space3) :
    rowRead (momentumKernel f K) u (R.symm p) - rowRead (momentumKernel f K) u p =
      ∫ z, (momentumKernel f K (R.symm p, z + (p-R.symm p)) - momentumKernel f K (p,z)) *
        u (p+z) := by
  let g (z : Space3) := momentumKernel f K (R.symm p,z) * u (R.symm p + z)
  have hsum (z : Space3) : R.symm p + (z + (p-R.symm p)) = p+z := by abel
  have hfun : (fun z => momentumKernel f K (R.symm p,z+(p-R.symm p)) * u (p+z)) =
      fun z => g (z+(p-R.symm p)) := by
    funext z
    dsimp [g]
    rw [hsum]
  simp_rw [sub_mul]
  rw [integral_sub, hfun, integral_add_right_eq_self]
  · rfl
  · rw [hfun]
    exact (measurePreserving_add_right volume _).integrable_comp_of_integrable
      (momentum_row_integrable hf u (R.symm p))
  · exact momentum_row_integrable hf u p

private theorem inverseWeight_five_le_one (x : Space3) : inverseWeight 5 x ≤ 1 := by
  unfold inverseWeight
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x)))

/-- A compact smooth scalar Weyl kernel has polynomial rotation displacement
on any output frequency band of fixed angular radius in the scaled chart. -/
private theorem scalar_rotation_offset {a : Space3 × Space3 → ℂ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (β : ℝ) (hβ : 0 ≤ β) :
    ∃ C ≥ 0, ∀ K ≥ 1, ∀ (T : Spatial →L[ℂ] Spatial), HasPositionWeylKernel a K T →
      ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) (u : Spatial),
        ‖frequencyCutoff (β * (K / (2 * Real.pi))) (positionMotion R 0 (T u) - T u)‖ ≤
          C * K ^ 4 * rotationDistance R * ‖u‖ := by
  obtain ⟨A, J, hjet⟩ := positionFourier_jet ha hc
  obtain ⟨M, hM, hd⟩ := positionFourier_displacement ha hc
  obtain ⟨r, hr⟩ := positionFourier_zero_outside hc
  let Z := 2 * (max r 0 + β) / (2 * Real.pi)
  let Q := (M + J * Real.pi) * (β / (2 * Real.pi))
  let U := (volume : Measure Space3).real (Metric.ball 0 1)
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; have := hjet.nonneg.2; positivity
  refine ⟨Q * Z ^ 3 * U, by positivity, ?_⟩
  intro K hK T hT R u
  have hK₀ : 0 < K := by linarith
  let L := K / (2 * Real.pi)
  have hL : 0 < L := by dsimp [L]; positivity
  let k := momentumKernel (positionFourier a) K
  let kΔ (q : Space3 × Space3) :=
    (frequencyBall (β * L)).indicator (fun p =>
      k (R.symm p, q.2 + (p - R.symm p)) - k (p,q.2)) q.1
  let g := (frequencyBall (Z * K)).indicator (fun _ => Q * K * rotationDistance R)
  have hk := momentumKernel_measurable hjet K
  have hkΔ : Measurable kΔ := by
    let f (q : Space3 × Space3) := (R.symm q.1, q.2 + (q.1 - R.symm q.1))
    have hf : Measurable f := by dsimp [f]; fun_prop
    exact ((hk.comp hf).sub hk).indicator (measurable_fst (frequencyBall_measurable _))
  have hg : Integrable g :=
    (integrable_indicator_iff (frequencyBall_measurable _)).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  have hg₀ (z : Space3) : 0 ≤ g z :=
    indicator_nonneg (fun _ _ => mul_nonneg (mul_nonneg hQ hK₀.le) (rotationDistance_nonneg R)) z
  have hδ (p : Space3) (hp : p ∈ frequencyBall (β * L)) :
      ‖R.symm p - p‖ ≤ rotationDistance R * (β * L) :=
    (inverse_rotation_displacement R p).trans (mul_le_mul_of_nonneg_left
      (frequencyBall_mem.mp hp) (rotationDistance_nonneg R))
  have hconvert (p z : Space3) : average K (R.symm p) (z+(p-R.symm p)) =
      L⁻¹ • ((1 / 2 : ℝ) • (p+R.symm p) + (1 / 2 : ℝ) • z) := by
    unfold average
    dsimp [L]
    congr 1
    module
  have hξ (p z : Space3) :
      average K (R.symm p) (z+(p-R.symm p)) - average K p z =
        (L⁻¹ * (1 / 2 : ℝ)) • (R.symm p - p) := by
    rw [hconvert, average, ← smul_sub, mul_smul]
    congr 1
    module
  have hξbound (p z : Space3) :
      ‖average K (R.symm p) (z+(p-R.symm p)) - average K p z‖ ≤
        Real.pi * ‖R.symm p - p‖ := by
    rw [hξ, norm_smul, Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    dsimp [L]
    rw [inv_div]
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hK₀).mpr (by nlinarith [Real.pi_pos])
  have hLarge (p₀ z : Space3) (hp₀ : ‖p₀‖ ≤ β * L) (hz : Z * K < ‖z‖) :
      r < ‖L⁻¹ • (p₀ + (1/2 : ℝ) • z)‖ := by
    have ht := norm_sub_le (p₀ + (1/2 : ℝ) • z) p₀
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)] at ht
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), mul_comm, ← div_eq_mul_inv,
      lt_div_iff₀ hL]
    have hz' : 2 * (max r 0 + β) * L < ‖z‖ := by
      convert hz using 1
      dsimp [Z,L]
      ring
    nlinarith [mul_le_mul_of_nonneg_right (le_max_left r 0) hL.le]
  have hdom (p z : Space3) : ‖kΔ (p,z)‖ ≤ g z := by
    by_cases hp : p ∈ frequencyBall (β * L)
    · rw [show kΔ (p,z) = k (R.symm p,z+(p-R.symm p)) - k (p,z) from indicator_of_mem hp _]
      by_cases hz : z ∈ frequencyBall (Z * K)
      · rw [show g z = Q * K * rotationDistance R from indicator_of_mem hz _]
        let d' := -(z+(p-R.symm p))
        let d₀ := -z
        let ξ' := average K (R.symm p) (z+(p-R.symm p))
        let ξ := average K p z
        have hshift : d' - d₀ = R.symm p - p := by dsimp [d',d₀]; abel
        change ‖positionFourier a d' ξ' - positionFourier a d₀ ξ‖ ≤ _
        calc
          _ ≤ ‖positionFourier a d' ξ' - positionFourier a d₀ ξ'‖ +
              ‖positionFourier a d₀ ξ' - positionFourier a d₀ ξ‖ := norm_sub_le_norm_sub_add_norm_sub ..
          _ ≤ M * ‖R.symm p - p‖ + J * (Real.pi * ‖R.symm p - p‖) := by
            apply add_le_add ((hd d' d₀ ξ').trans_eq (by rw [hshift]))
            exact (hjet.difference d₀ ξ' ξ).trans (mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_left (inverseWeight_five_le_one d₀) (norm_nonneg _)).trans
                (by rw [mul_one]; exact hξbound p z)) hjet.nonneg.2)
          _ = (M + J * Real.pi) * ‖R.symm p - p‖ := by ring
          _ ≤ (M + J * Real.pi) * (rotationDistance R * (β * L)) :=
            mul_le_mul_of_nonneg_left (hδ p hp) (by have := hjet.nonneg.2; positivity)
          _ = _ := by dsimp [Q,L]; ring
      · have hz' : Z * K < ‖z‖ := lt_of_not_ge (fun h => hz (frequencyBall_mem.mpr h))
        have hp₁ := frequencyBall_mem.mp hp
        have hm : ‖(1 / 2 : ℝ) • (p + R.symm p)‖ ≤ β * L := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
          have h := norm_add_le p (R.symm p)
          rw [R.symm.norm_map] at h
          linarith
        have h₁ : k (p,z) = 0 := hr _ _ (hLarge p z hp₁ hz')
        have h₂ : k (R.symm p,z+(p-R.symm p)) = 0 := by
          apply hr
          rw [hconvert]
          exact hLarge _ _ hm hz'
        rw [h₁, h₂, sub_self, norm_zero]
        exact hg₀ z
    · rw [show kΔ (p,z) = 0 from indicator_of_notMem hp _, norm_zero]
      exact hg₀ z
  let S := kernelOperator hkΔ hg hdom
  have hRow : (F (T u) : Space3 → ℂ) =ᵐ[volume] rowRead k (F u) := by
    have he : F (T u) = momentumOperator hjet K (F u) :=
      weylFourier_intertwines ha hc hjet hK₀ hT u
    rw [he]
    exact kernelOperator_ae_rowRead hk (fourthWeight_integrable.const_mul A)
      (momentumKernel_bound hjet K) (F u)
  have hEq : F (frequencyCutoff (β * L) (positionMotion R 0 (T u) - T u)) = S (F u) := by
    apply Lp.ext
    filter_upwards [frequencyCutoff_read (β * L) (positionMotion R 0 (T u) - T u),
      kernelOperator_ae_rowRead hkΔ hg hdom (F u),
      Lp.coeFn_sub (F (positionMotion R 0 (T u))) (F (T u)),
      fourier_positionMotion_ae R 0 (T u), hRow, R.symm.measurePreserving.quasiMeasurePreserving.ae hRow]
      with p h₁ h₂ h₃ h₄ h₅ h₆
    change F (positionMotion R 0 (T u)) p = translationPhase 0 p * F (T u) (R.symm p) at h₄
    have hφ : translationPhase 0 p = 1 := by simp [translationPhase]
    rw [hφ, one_mul] at h₄
    have hSub : F (positionMotion R 0 (T u) - T u) p =
        F (positionMotion R 0 (T u)) p - F (T u) p := by
      rw [map_sub]
      exact h₃
    rw [h₁, h₂, hSub, h₄, h₅, h₆]
    by_cases hp : p ∈ frequencyBall (β * L)
    · rw [indicator_of_mem hp, one_mul, momentum_row_rotation_difference hjet]
      apply integral_congr_ae
      filter_upwards with z
      change _ = kΔ (p,z) * F u (p+z)
      rw [show kΔ (p,z) = k (R.symm p,z+(p-R.symm p)) - k (p,z) from indicator_of_mem hp _]
    · rw [indicator_of_notMem hp, zero_mul]
      unfold rowRead
      symm
      apply integral_eq_zero_of_ae
      filter_upwards with z
      rw [show kΔ (p,z) = 0 from indicator_of_notMem hp _, zero_mul]
      rfl
  rw [← F.norm_map (frequencyCutoff _ _), hEq]
  apply ((S.le_opNorm (F u)).trans (mul_le_mul_of_nonneg_right
    (kernelOperator_norm hkΔ hg hdom) (norm_nonneg _))).trans_eq
  rw [F.norm_map, show (∫ z, g z) = ∫ z in frequencyBall (Z * K), Q * K * rotationDistance R from
    integral_indicator (frequencyBall_measurable _), setIntegral_const, smul_eq_mul]
  rw [frequencyBall, (volume : Measure Space3).addHaar_real_closedBall 0 (by positivity),
    show Module.finrank ℝ Space3 = 3 by norm_num [finrank_euclideanSpace]]
  dsimp only [U]
  ring


open PressureFillingSemiclassical (radialGate radialGate_support)
open PressureFillingWeylHilbert (weylPosition_uniform_norm componentOperator_sub)
open PressureFillingWeylTraceRemainder (fillingTT_gate)
open PressureFillingWeylSharpNorm (fillingTT_component_gate_norm_le)
open private componentOperator_norm_of_entry_bounds from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylHilbert
open private axisVector rotationEntry from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingGateCovariance
open private componentRotation_refl from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPhysicalMotion

private theorem rotationEntry_norm_le (R : Space3 ≃ₗᵢ[ℝ] Space3) (i j : Axis) :
    ‖rotationEntry R i j‖ ≤ 1 := by
  refine (PiLp.norm_apply_le (R (axisVector j)) i).trans_eq ?_
  rw [R.norm_map, axisVector, PiLp.norm_single, norm_one]

private theorem rotationEntry_sub_norm_le (R : Space3 ≃ₗᵢ[ℝ] Space3) (i j : Axis) :
    ‖rotationEntry R i j - rotationEntry identity i j‖ ≤ rotationDistance R := by
  change ‖(R (axisVector j) - axisVector j) i‖ ≤ _
  refine (PiLp.norm_apply_le _ i).trans ((forward_rotation_displacement R (axisVector j)).trans_eq ?_)
  rw [axisVector, PiLp.norm_single, norm_one, mul_one]

private theorem componentRotation_sub_norm_le (R : Space3 ≃ₗᵢ[ℝ] Space3) (i j : Component) :
    ‖componentRotation R i j - componentRotation identity i j‖ ≤ 2 * rotationDistance R := by
  rcases i with ⟨i₁,i₂⟩ | ⟨⟩ <;> rcases j with ⟨j₁,j₂⟩ | ⟨⟩
  · let a := rotationEntry R i₁ j₁
    let b := rotationEntry R i₂ j₂
    let c := rotationEntry identity i₁ j₁
    let d := rotationEntry identity i₂ j₂
    change ‖((a*b : ℝ) : ℂ) - ((c*d : ℝ) : ℂ)‖ ≤ _
    rw [← Complex.ofReal_sub, Complex.norm_real, show a*b-c*d = (a-c)*b+c*(b-d) by ring]
    calc
      _ ≤ ‖a-c‖ * ‖b‖ + ‖c‖ * ‖b-d‖ := by simpa only [norm_mul] using norm_add_le ((a-c)*b) (c*(b-d))
      _ ≤ rotationDistance R * 1 + 1 * rotationDistance R :=
        add_le_add
          (mul_le_mul (rotationEntry_sub_norm_le R i₁ j₁) (rotationEntry_norm_le R i₂ j₂) (norm_nonneg _)
            (rotationDistance_nonneg R))
          (mul_le_mul (rotationEntry_norm_le identity i₁ j₁) (rotationEntry_sub_norm_le R i₂ j₂)
            (norm_nonneg _) zero_le_one)
      _ = _ := by ring
  all_goals simp [componentRotation, rotationDistance_nonneg]

private theorem componentSpin_identity (u : ComponentSpace Component) : componentSpin identity u = u := by
  apply PiLp.ext
  intro i
  rw [componentSpin_apply, componentRotation_refl]
  classical
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The Cartesian spin action has a uniform linear displacement bound. -/
theorem componentSpin_offset : ∃ S ≥ 0, ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) (u : ComponentSpace Component),
    ‖componentSpin R u - u‖ ≤ S * rotationDistance R * ‖u‖ := by
  let S := Real.sqrt (∑ _ : Component, (∑ _ : Component, (2 : ℝ)) ^ 2)
  refine ⟨S, Real.sqrt_nonneg _, ?_⟩
  intro R u
  let A (i j : Component) := componentRotation R i j • ContinuousLinearMap.id ℂ Spatial
  let B (i j : Component) := componentRotation identity i j • ContinuousLinearMap.id ℂ Spatial
  have he : componentSpin R u - u = componentOperator (A - B) u := by
    change componentSpin R u - u = componentOperator (fun i j => A i j - B i j) u
    rw [← componentOperator_sub, sub_apply]
    exact congrArg (componentSpin R u - ·) (componentSpin_identity u).symm
  have hEntry (i j : Component) : ‖(A - B) i j‖ ≤ 2 * rotationDistance R := by
    let a := componentRotation R i j
    let b := componentRotation identity i j
    let I := ContinuousLinearMap.id ℂ Spatial
    have hs : a • I - b • I = (a - b) • I := (sub_smul a b I).symm
    change ‖a • I - b • I‖ ≤ _
    rw [hs, norm_smul]
    exact (mul_le_mul (componentRotation_sub_norm_le R i j) ContinuousLinearMap.norm_id_le
      (norm_nonneg _) (by positivity [rotationDistance_nonneg R])).trans_eq (mul_one _)
  rw [he]
  apply ((componentOperator (A - B)).le_opNorm u).trans
  apply mul_le_mul_of_nonneg_right ((componentOperator_norm_of_entry_bounds hEntry).trans_eq ?_)
    (norm_nonneg _)
  simp only [← Finset.sum_mul, mul_pow]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (rotationDistance_nonneg R)]

private theorem gate_reads_frequencyCutoff {b α β δ ε αGate βGate d K : ℝ}
    (hK : 0 < K) (hβ : 0 ≤ βGate) (hd : 0 < d)
    (W : FillingOperators b α β δ ε αGate βGate d K) (u : ComponentSpace Component) :
    componentOperator W.gate
      (WithLp.toLp 2 (fun i => frequencyCutoff (βGate * (K / (2 * Real.pi))) (u i))) =
      componentOperator W.gate u := by
  let B := βGate * (K / (2 * Real.pi))
  have hL : 0 < K / (2 * Real.pi) := by positivity
  apply PiLp.ext
  intro i
  rw [componentOperator_apply, componentOperator_apply]
  apply Finset.sum_congr rfl
  intro j _
  apply F.injective
  apply Lp.ext
  change F (W.gate i j (frequencyCutoff B (u j))) =ᵐ[volume] F (W.gate i j (u j))
  filter_upwards [W.gate_read i j (frequencyCutoff B (u j)), W.gate_read i j (u j),
    frequencyCutoff_read B (u j)] with p h₁ h₂ hp
  change F (W.gate i j (frequencyCutoff B (u j))) p = _ at h₁
  change F (W.gate i j (u j)) p = _ at h₂
  rw [h₁, h₂]
  change fillingTT_gate αGate βGate d (average K p 0) i j * F (frequencyCutoff B (u j)) p = _
  rw [hp]
  by_cases h : p ∈ frequencyBall B
  · rw [indicator_of_mem h, one_mul]
    rfl
  · have hlarge : βGate ≤ ‖average K p 0‖ := by
      have hpB : B ≤ ‖p‖ := (lt_of_not_ge fun hh => h (frequencyBall_mem.mpr hh)).le
      unfold average
      rw [smul_zero, add_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le),
        mul_comm, ← div_eq_mul_inv, le_div_iff₀ hL]
      exact hpB
    have hzero : radialGate αGate βGate d ‖average K p 0‖ = 0 := by
      by_contra hn
      exact (not_lt_of_ge hlarge) (radialGate_support hβ hd (norm_nonneg _) hn).2
    simp [fillingTT_gate, hzero]

set_option maxHeartbeats 900000 in
/-- Uniform polynomial rotation displacement on the whole attained
retained Gram range, with a fixed scalar symbol and fixed outer gate. -/
theorem retained_rotation_offset {b α β δ ε αGate βGate d : ℝ}
    (hb : 0 ≤ b) (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 < ε)
    (hαGate : 0 < αGate) (hβGate : 0 ≤ βGate) (hd : 0 < d) :
    ∃ C ≥ 0, ∀ K ≥ 1, ∀ (W : FillingOperators b α β δ ε αGate βGate d K)
      (E : Submodule ℂ (ComponentSpace Component)) (D : E ≃L[ℂ] E),
      (∀ u, (D u : ComponentSpace Component) = (W.sandwich.adjoint.comp W.sandwich) u) →
      ‖D.symm.toContinuousLinearMap‖ ≤ 2 →
      ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) (u : E),
        ‖componentMotion R 0 (u : ComponentSpace Component) - (u : ComponentSpace Component)‖ ≤
          C * K ^ 4 * rotationDistance R * ‖u‖ := by
  have ha := positiveSymbol_smooth (b := b) (α := α) (β := β) (δ := δ) (ε := ε)
  have hca := positiveSymbol_compact (α := α) (δ := δ) hb hβ hε
  obtain ⟨C₁, hC₁, hScalar⟩ := scalar_rotation_offset ha hca βGate hβGate
  obtain ⟨C₂, hC₂, hTnorm⟩ := weylPosition_uniform_norm ha hca
  obtain ⟨C₃, hC₃, hFactor⟩ := filling_retained_factor (δ := δ) hb hα hβ hε hαGate hβGate hd
  obtain ⟨C₄, hC₄, hSpin⟩ := componentSpin_offset
  refine ⟨(C₁ + C₂ * C₄) * C₃, by positivity, ?_⟩
  intro K hK W E D hD hDn R u
  have hK₀ : 0 < K := by linarith
  have hKpow : 1 ≤ K ^ 4 := one_le_pow₀ hK
  have hR := rotationDistance_nonneg R
  obtain ⟨T, hT, w, hw, hu⟩ := hFactor K hK₀ W E D hD hDn u
  let G := componentOperator W.gate
  let v := componentSpin R w
  let f := WithLp.toLp 2 (fun i : Component => positionMotion R 0 (T (v i)) - T (v i))
  let fcut := WithLp.toLp 2 (fun i : Component => frequencyCutoff (βGate * (K / (2*Real.pi))) (f i))
  have hComm := DFunLike.congr_fun (componentGate_commutes_motion W.gate_read R 0) (diagonal T w)
  change G (componentMotion R 0 (diagonal T w)) = componentMotion R 0 (G (diagonal T w)) at hComm
  have hCommT (i : Component) : componentSpin R (diagonal T w) i = T (v i) := by
    simp only [v, componentSpin_apply, diagonal_apply, map_sum, map_smul]
  have hEq : componentMotion R 0 (u : ComponentSpace Component) - (u : ComponentSpace Component) =
      G f + G (diagonal T (v-w)) := by
    calc
      _ = componentMotion R 0 (G (diagonal T w)) - G (diagonal T w) :=
        congrArg (fun q => componentMotion R 0 q - q) hu
      _ = G (componentMotion R 0 (diagonal T w) - diagonal T w) := by rw [map_sub, hComm]
      _ = _ := by
        rw [← map_add]
        apply congrArg G
        apply PiLp.ext
        intro i
        simp only [PiLp.sub_apply, PiLp.add_apply, componentMotion_apply_spinFirst, hCommT,
          diagonal_apply, map_sub, f]
        abel
  have hG (g : ComponentSpace Component) : ‖G g‖ ≤ ‖g‖ := by
    simpa only [one_mul] using G.le_of_opNorm_le
      (fillingTT_component_gate_norm_le hαGate hβGate hd W.gate_read) g
  have hF : ‖G f‖ ≤ C₁ * K^4 * rotationDistance R * ‖w‖ := by
    rw [← gate_reads_frequencyCutoff hK₀ hβGate hd W f, ← componentSpin_norm R w]
    change ‖G fcut‖ ≤ C₁ * K^4 * rotationDistance R * ‖v‖
    apply (hG fcut).trans
    apply componentwise_norm_le fcut v (by positivity)
    intro i
    exact hScalar K hK T hT R (v i)
  have hTV : ‖diagonal T (v-w)‖ ≤ C₂ * ‖v-w‖ := by
    apply componentwise_norm_le _ _ hC₂
    intro i
    rw [diagonal_apply]
    exact T.le_of_opNorm_le (hTnorm K hK₀ T hT) _
  rw [hEq]
  calc
    _ ≤ ‖G f‖ + ‖G (diagonal T (v-w))‖ := norm_add_le _ _
    _ ≤ C₁*K^4*rotationDistance R*‖w‖ + C₂*(C₄*rotationDistance R*‖w‖) :=
      add_le_add hF ((hG _).trans (hTV.trans (mul_le_mul_of_nonneg_left (hSpin R w) hC₂)))
    _ ≤ C₁*K^4*rotationDistance R*‖w‖ + K^4*(C₂*(C₄*rotationDistance R*‖w‖)) := by
      exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) hKpow)
    _ = (C₁+C₂*C₄)*K^4*rotationDistance R*‖w‖ := by ring
    _ ≤ (C₁+C₂*C₄)*K^4*rotationDistance R*(C₃*‖u‖) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by ring

/-- The retained rotation displacement persists under the post-dilation
embedding and is uniform in every positive physical chart length. -/
theorem retained_embed_rotation_offset {c : Constants} (x : Realized c)
    {b α β δ ε αGate βGate d : ℝ} (hb : 0 ≤ b) (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 < ε)
    (hαGate : 0 < αGate) (hβGate : 0 ≤ βGate) (hd : 0 < d) :
    ∃ C ≥ 0, ∀ (K : ℝ) (hK : 1 ≤ K), ∀ (W : FillingOperators b α β δ ε αGate βGate d K)
      (E : Submodule ℂ (ComponentSpace Component)) (D : E ≃L[ℂ] E)
      (hD : ∀ u, (D u : ComponentSpace Component) = (W.sandwich.adjoint.comp W.sandwich) u),
      ‖D.symm.toContinuousLinearMap‖ ≤ 2 →
      ∀ (a : ℝ) (ha : 0 < a) (g : VacancySO3) (u : E),
        let v : screened := ⟨u.val, retained_le_screened (by linarith) hβGate hd W E D hD u.property⟩
        ‖PressureFillingNeutralSpectral.rotation x g (embed x ha v) - embed x ha v‖ ≤
          C * K ^ 4 * rotationDistance (PressureFillingNeutralSpectral.spatial g) * ‖u‖ := by
  obtain ⟨C, hC, hRot⟩ := retained_rotation_offset (δ := δ) hb hα hβ hε hαGate hβGate hd
  refine ⟨C, hC, ?_⟩
  intro K hK W E D hD hDn a ha g u v
  rw [← embed_rotation x ha, ← map_sub, LinearIsometry.norm_map]
  exact hRot K hK W E D hD hDn _ u


open private spatial_toLin from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralSpectral

open scoped Matrix.Norms.Elementwise in
/-- The inverse-rotation operator distance is bounded by the entrywise
distance used in the Haar neighborhood estimate. -/
theorem rotationDistance_spatial_le (g : VacancySO3) :
    rotationDistance (PressureFillingNeutralSpectral.spatial g) ≤
      6 * ‖g.val - (1 : Matrix Axis Axis ℝ)‖ := by
  let R := PressureFillingNeutralSpectral.spatial g
  let A := g.val - (1 : Matrix Axis Axis ℝ)
  unfold rotationDistance
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro p
  change ‖R.symm p - p‖ ≤ 6 * ‖A‖ * ‖p‖
  rw [← R.norm_map (R.symm p - p), map_sub, R.apply_symm_apply, norm_sub_rev]
  have hAct (i : Axis) : R p i = ∑ j : Axis, g.val i j * p j := by
    change ((PressureFillingNeutralSpectral.spatial g).toLinearEquiv.toLinearMap p) i = _
    rw [spatial_toLin]
    simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct]
  have hId (i : Axis) : (∑ j : Axis, (1 : Matrix Axis Axis ℝ) i j * p j) = p i := by
    simp [Matrix.one_apply, ite_mul]
  have hComp (i : Axis) : ‖(R p - p) i‖ ≤ 3 * ‖A‖ * ‖p‖ := by
    rw [PiLp.sub_apply, hAct, ← hId i, ← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ : Axis, ‖A‖ * ‖p‖ := Finset.sum_le_sum fun j _ => by
        change ‖A i j * p j‖ ≤ ‖A‖ * ‖p‖
        rw [norm_mul]
        exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A) (PiLp.norm_apply_le p j)
          (norm_nonneg _) (norm_nonneg _)
      _ = _ := by simp [mul_assoc]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ _ : Axis, (3 * ‖A‖ * ‖p‖) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hComp i) 2
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      nlinarith [sq_nonneg (‖A‖ * ‖p‖)]


open scoped Matrix.Norms.Elementwise in
/-- Combined motion displacement on the original Fock embedding, in the
rotation coordinates and comoving translations used for the Haar average. -/
theorem retained_embed_motion_offset {c : Constants} (x : Realized c)
    {b α β δ ε αGate βGate d : ℝ} (hb : 0 ≤ b) (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 < ε)
    (hαGate : 0 < αGate) (hβGate : 0 ≤ βGate) (hd : 0 < d) :
    ∃ C ≥ 0, ∀ (K : ℝ) (hK : 1 ≤ K), ∀ (W : FillingOperators b α β δ ε αGate βGate d K)
      (E : Submodule ℂ (ComponentSpace Component)) (D : E ≃L[ℂ] E)
      (hD : ∀ u, (D u : ComponentSpace Component) = (W.sandwich.adjoint.comp W.sandwich) u),
      ‖D.symm.toContinuousLinearMap‖ ≤ 2 →
      ∀ (a : ℝ) (ha : 0 < a) (g : VacancySO3) (z : Space3) (u : E),
        let v : screened := ⟨u.val, retained_le_screened (by linarith) hβGate hd W E D hD u.property⟩
        ‖PressureFillingNeutralSpectral.rotation x g
            (PressureFillingNeutralSpectral.translation x z (embed x ha v)) - embed x ha v‖ ≤
          (C * K ^ 4 * ‖g.val - (1 : Matrix Axis Axis ℝ)‖ +
            βGate * K * (c.length / a) * ‖z‖) * ‖u‖ := by
  obtain ⟨C, hC, hRot⟩ := retained_embed_rotation_offset x (δ := δ) hb hα hβ hε hαGate hβGate hd
  refine ⟨6 * C, by positivity, ?_⟩
  intro K hK W E D hD hDn a ha g z u v
  let T := PressureFillingNeutralSpectral.translation x z
  let R := PressureFillingNeutralSpectral.rotation x g
  let w := embed x ha v
  have hK₀ : 0 < K := by linarith
  have hTrans : ‖T w - w‖ ≤ βGate * K * (c.length / a) * ‖z‖ * ‖u‖ :=
    retained_embed_translation_offset x hK₀ ha hβGate hd W E D hD u z
  have hRot' : ‖R w - w‖ ≤ C * K ^ 4 * (6 * ‖g.val - (1 : Matrix Axis Axis ℝ)‖) * ‖u‖ :=
    (hRot K hK W E D hD hDn a ha g u).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rotationDistance_spatial_le g)
        (by positivity)) (norm_nonneg _))
  change ‖R (T w) - w‖ ≤ _
  calc
    _ = ‖(R (T w) - R w) + (R w - w)‖ := congrArg norm (by abel)
    _ ≤ ‖R (T w) - R w‖ + ‖R w - w‖ := norm_add_le _ _
    _ = ‖T w - w‖ + ‖R w - w‖ := by rw [← map_sub, R.norm_map]
    _ ≤ _ := (add_le_add hTrans hRot').trans_eq (by ring)

end QG.Scalar.Binding.PressureFillingMotionOffsets
