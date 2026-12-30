import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderWaveCalculus

/-! Differentiating a time-dependent cutoff readout along a moving lifted
line by differentiating its translation operator in norm. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cylinderDerivativeSymbol cylinderDerivativeSymbol_bound from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderGalerkin
open private phaseIntegrand from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxPhaseFourier
open private cutDensity_measurable cutPrice_finite from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource
open private evalMode_change_carrier from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicReadout

private def lineShiftSymbol (Q : ℝ) (n : ℕ) (i : Axis) (r : ℝ) : PhaseFrequency → ℂ :=
  (cylinderCutSet n).indicator fun p => cis (r * phaseFrequency Q p i)

private theorem lineShiftSymbol_measurable (Q : ℝ) (n : ℕ) (i : Axis) (r : ℝ) :
    Measurable (lineShiftSymbol Q n i r) := by
  apply Measurable.indicator _ (cylinderCutSet_measurable n)
  exact (show Continuous cis by unfold cis; fun_prop).measurable.comp
    (measurable_const.mul ((EuclideanSpace.proj i).continuous.measurable.comp
      (phaseFrequency_measurable Q)))

private theorem norm_lineShiftSymbol_le (Q : ℝ) (n : ℕ) (i : Axis) (r : ℝ) (p : PhaseFrequency) :
    ‖lineShiftSymbol Q n i r p‖ ≤ 1 := by
  by_cases hp : p ∈ cylinderCutSet n
  · simp only [lineShiftSymbol, Set.indicator_of_mem hp, cis, Complex.norm_exp_I_mul_ofReal, le_refl]
  · simp [lineShiftSymbol, hp]

private def cylinderCutLineShift (Q : ℝ) (n : ℕ) (i : Axis) (r : ℝ) :
    CylinderL2 →L[ℂ] CylinderL2 :=
  cylinderMultiplier (lineShiftSymbol_measurable Q n i r) (norm_lineShiftSymbol_le Q n i r)

private theorem cylinderCutLineShift_ae (Q : ℝ) (n : ℕ) (i : Axis) (r : ℝ) (v : CylinderL2) :
    ⇑(cylinderCutLineShift Q n i r v) =ᵐ[phaseFrequencyMeasure] fun p =>
      lineShiftSymbol Q n i r p * v p := cylinderMultiplier_ae _ _ _

private theorem cylinderCut_lineShift (Q : ℝ) (n : ℕ) (i : Axis) (r : ℝ) (v : CylinderL2) :
    cylinderCut n (cylinderCutLineShift Q n i r v) = cylinderCutLineShift Q n i r v := by
  apply Lp.ext
  filter_upwards [cylinderCut_ae n (cylinderCutLineShift Q n i r v),
    cylinderCutLineShift_ae Q n i r v] with p hcut hshift
  by_cases hp : p ∈ cylinderCutSet n
  · simpa only [Set.indicator_of_mem hp] using hcut
  · simp only [Set.indicator_of_notMem hp] at hcut
    simp only [lineShiftSymbol, Set.indicator_of_notMem hp, zero_mul] at hshift
    exact hcut.trans hshift.symm

private theorem hasDerivAt_cis_mul (a r : ℝ) :
    HasDerivAt (fun s : ℝ => cis (s*a)) (Complex.I * (a : ℂ) * cis (r*a)) r := by
  have h := (((hasDerivAt_id' r).mul_const a).ofReal_comp.const_mul Complex.I).cexp
  simpa only [cis, id_eq, one_mul, mul_comm (Complex.exp _)] using h

private theorem hasDerivAt_cylinderCutLineShift (Q : ℝ) (n : ℕ) (i : Axis) (r : ℝ) :
    HasDerivAt (cylinderCutLineShift Q n i)
      ((cylinderCutLineShift Q n i r).comp (cylinderCutDerivative Q n i)) r := by
  let w := lineShiftSymbol Q n i
  let a (p : PhaseFrequency) := auxModeMultiplier Q i p.1 p.2
  let dw (r : ℝ) (p : PhaseFrequency) := a p * w r p
  let ddw (r : ℝ) (p : PhaseFrequency) := a p * dw r p
  refine hasDerivAt_cylinderMultiplier_of_symbol (cylinderCutLineShift Q n i)
    (fun r => (cylinderCutLineShift Q n i r).comp (cylinderCutDerivative Q n i))
    w dw ddw (((1 + |Q|) * n)^2) r (cylinderCutLineShift_ae Q n i) ?_ ?_ ?_ ?_
  · intro s v
    change ⇑(cylinderCutLineShift Q n i s (cylinderCutDerivative Q n i v)) =ᵐ[phaseFrequencyMeasure] _
    filter_upwards [cylinderCutLineShift_ae Q n i s (cylinderCutDerivative Q n i v),
      cylinderCutDerivative_ae Q n i v] with p hs hv
    by_cases hp : p ∈ cylinderCutSet n
    · rw [hs, hv, Set.indicator_of_mem hp]
      simp only [dw, a, w]
      ring
    · simp [hs, dw, w, lineShiftSymbol, hp]
  · intro p s
    by_cases hp : p ∈ cylinderCutSet n
    · simpa only [dw, a, w, lineShiftSymbol, Set.indicator_of_mem hp, phaseFrequency,
        auxModeMultiplier_eq_shifted] using hasDerivAt_cis_mul (phaseFrequency Q p i) s
    · simpa only [dw, w, lineShiftSymbol, Set.indicator_of_notMem hp, mul_zero] using
        hasDerivAt_const s (0 : ℂ)
  · intro p s
    have h : HasDerivAt (fun y => w y p) (dw s p) s := by
      by_cases hp : p ∈ cylinderCutSet n
      · simpa only [dw, a, w, lineShiftSymbol, Set.indicator_of_mem hp, phaseFrequency,
          auxModeMultiplier_eq_shifted] using hasDerivAt_cis_mul (phaseFrequency Q p i) s
      · simpa only [dw, w, lineShiftSymbol, Set.indicator_of_notMem hp, mul_zero] using
          hasDerivAt_const s (0 : ℂ)
    exact h.const_mul (a p)
  · intro p s
    by_cases hp : p ∈ cylinderCutSet n
    · have hb := cylinderDerivativeSymbol_bound Q n i p
      rw [cylinderDerivativeSymbol, Set.indicator_of_mem hp] at hb
      simp only [ddw, dw, a, norm_mul]
      have hm := norm_lineShiftSymbol_le Q n i s p
      change ‖a p‖ * (‖a p‖ * ‖w s p‖) ≤ _
      calc
        _ ≤ ‖a p‖ * (‖a p‖ * 1) := by gcongr
        _ ≤ _ := by rw [mul_one, ← pow_two]; exact pow_le_pow_left₀ (norm_nonneg _) hb 2
    · simp [ddw, dw, w, lineShiftSymbol, hp, sq_nonneg]

private theorem cylinderCutReadout_lineShift (n : ℕ) (Q θ : ℝ) (x : Space3)
    (i : Axis) (r : ℝ) (v : CylinderL2) :
    cylinderCutReadout n Q θ x (cylinderCutLineShift Q n i r v) =
      cylinderCutReadout n Q θ (x + r • axis i) v := by
  rw [cylinderCutReadout_apply, cylinderCutReadout_apply]
  let F (l : ℤ) (k : Space3) := cylinderCut n (cylinderCutLineShift Q n i r v) (l,k)
  let G (l : ℤ) (k : Space3) := cylinderCut n v (l,k)
  have hF : ∀ l, Measurable (F l) := cutDensity_measurable _ _
  have hG : ∀ l, Measurable (G l) := cutDensity_measurable _ _
  rw [evalMode_eq_phaseFrequencyIntegral _ _ _ hF
    (phaseFrequencyIntegrable_of_modeNorm hF (cutPrice_finite 0 n _).1),
    evalMode_eq_phaseFrequencyIntegral _ _ _ hG
    (phaseFrequencyIntegrable_of_modeNorm hG (cutPrice_finite 0 n _).1)]
  congr 1
  apply integral_congr_ae
  filter_upwards [cylinderCutLineShift_ae Q n i r v, cylinderCut_ae n v] with p hF' hG'
  have ha : ⟪phaseFrequency Q p, axis i⟫_ℝ = phaseFrequency Q p i := by
    simp [axis, EuclideanSpace.inner_single_right]
  have hcis (a b : ℝ) : cis (a+b) = cis a * cis b := by
    simp [cis, Complex.ofReal_add, mul_add, Complex.exp_add]
  change cis ((p.1 : ℝ)*θ + ⟪phaseFrequency Q p,x⟫_ℝ) *
    cylinderCut n (cylinderCutLineShift Q n i r v) p =
      cis ((p.1 : ℝ)*θ + ⟪phaseFrequency Q p,x+r • axis i⟫_ℝ) * cylinderCut n v p
  rw [cylinderCut_lineShift, hF', hG', inner_add_right, real_inner_smul_right, ha, ← add_assoc, hcis]
  by_cases hp : p ∈ cylinderCutSet n
  · simp only [lineShiftSymbol, Set.indicator_of_mem hp, hcis, mul_assoc]
  · simp [lineShiftSymbol, hp]

set_option maxHeartbeats 1000000 in
/-- Time differentiation on a moving line adds its speed times the
lifted spatial derivative. Both cutoff readouts are on the same shifted
chart. -/
theorem hasDerivWithinAt_cylinderCutReadout_moving_line (n : ℕ) (Q θ : ℝ) (x : Space3)
    (i : Axis) {u : ℝ → CylinderL2} {u' : CylinderL2} {γ : ℝ → ℝ} {γ' t : ℝ}
    {J : Set ℝ} (hu : HasDerivWithinAt u u' J t) (hγ : HasDerivWithinAt γ γ' J t) :
    let y := x + γ t • axis i
    HasDerivWithinAt (fun s => (cylinderCutReadout n Q θ (x + γ s • axis i) (u s)).re)
      ((cylinderCutReadout n Q θ y u').re +
        γ' * (cylinderCutReadout n Q θ y (cylinderCutDerivative Q n i (u t))).re) J t := by
  intro y
  let L := ContinuousLinearMap.restrictScalarsL ℂ (E := CylinderL2) (F := CylinderL2) ℝ ℝ
  let E := Complex.reCLM.comp ((cylinderCutReadout n Q θ x).restrictScalars ℝ)
  have hA := (hasDerivAt_cylinderCutLineShift Q n i (γ t)).scomp_hasDerivWithinAt t hγ
  have hB := L.hasFDerivAt.comp_hasDerivWithinAt t hA
  have hC := E.hasFDerivAt.comp_hasDerivWithinAt t (hB.clm_apply hu)
  change HasDerivWithinAt
    (fun s => (cylinderCutReadout n Q θ x (cylinderCutLineShift Q n i (γ s) (u s))).re)
    ((cylinderCutReadout n Q θ x
      (γ' • cylinderCutLineShift Q n i (γ t) (cylinderCutDerivative Q n i (u t)) +
        cylinderCutLineShift Q n i (γ t) u')).re) J t at hC
  simp only [map_add, Complex.add_re, cylinderCutReadout_lineShift] at hC
  have hsmul (v : CylinderL2) :
      cylinderCutReadout n Q θ x (γ' • v) = γ' • cylinderCutReadout n Q θ x v :=
    (((cylinderCutReadout n Q θ x).restrictScalars ℝ).map_smul γ' v)
  rw [hsmul, cylinderCutReadout_lineShift, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_comm] at hC
  exact hC

/-- Moving the phase by the carrier times the longitudinal displacement
is exactly the fixed-phase shifted readout along that spatial line. -/
theorem cylinderCutReadout_lifted_longitudinal (n : ℕ) (Q θ r : ℝ) (x : Space3) (v : CylinderL2) :
    cylinderCutReadout n 0 (θ + Q*r) (x + r • axis 2) v =
      cylinderCutReadout n Q (θ - Q*x 2) (x + r • axis 2) v := by
  let y := x + r • axis 2
  have hy : y 2 = x 2 + r := by simp [y, PiLp.add_apply, PiLp.smul_apply, axis]
  have hphase : θ + Q*r + 0*y 2 - Q*y 2 = θ - Q*x 2 := by rw [hy]; ring
  simpa only [y, cylinderCutReadout_apply] using
    (evalMode_change_carrier Q 0 (θ + Q*r) y (fun l k => cylinderCut n v (l,k))).symm.trans
      (congrArg (fun t => evalMode Q (fun l k => cylinderCut n v (l,k)) t y) hphase)

/-- Pulling an unshifted cutoff state back to a longitudinal
characteristic differentiates it by time plus the lifted line motion. -/
theorem hasDerivWithinAt_cylinderCutReadout_lifted_longitudinal (n : ℕ) (Q θ : ℝ) (x : Space3)
    {u : ℝ → CylinderL2} {u' : CylinderL2} {γ : ℝ → ℝ} {γ' t : ℝ} {J : Set ℝ}
    (hu : HasDerivWithinAt u u' J t) (hγ : HasDerivWithinAt γ γ' J t) :
    let y := x + γ t • axis 2
    let α := θ + Q * γ t
    HasDerivWithinAt (fun s => (cylinderCutReadout n 0 (θ + Q * γ s) (x + γ s • axis 2) (u s)).re)
      ((cylinderCutReadout n 0 α y u').re +
        γ' * (cylinderCutReadout n 0 α y (cylinderCutDerivative Q n 2 (u t))).re) J t := by
  intro y α
  simpa only [y, α, cylinderCutReadout_lifted_longitudinal] using
    hasDerivWithinAt_cylinderCutReadout_moving_line n Q (θ - Q*x 2) x 2 hu hγ

end QG.Scalar.Geometry.AuxiliaryPrice
