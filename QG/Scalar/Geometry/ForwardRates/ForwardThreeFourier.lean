import QG.Scalar.Geometry.Dirichlet.Plancherel

/-! Physical derivatives on the order-three free input coordinates, with the
same real pairing and angular-frequency inverse as the order-two chart. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 900000
set_option synthInstance.maxSize 2048

open private realInverseAngular realInverseAngular_toLp_ae realInverseAngular_norm
  spatialWeight_norm_le spatialWeight_measurable bracket_pos energyWeight_norm
  spectralMultiplier spectralMultiplier_ae spectralMultiplier_norm weightedSpectrum_ae
  weightedSpectrum_measurable from QG.Scalar.Geometry.Dirichlet.Plancherel

private theorem norm_pow_le_bracket_three (k : Space3) {n : ℕ} (hn : n ≤ 3) :
    ‖k‖ ^ n ≤ bracket k ^ 3 := by
  have hbr : ‖k‖ ≤ bracket k := Real.le_sqrt_of_sq_le (by linarith)
  have hbr₁ : 1 ≤ bracket k := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg ‖k‖))
  exact (pow_le_pow_left₀ (norm_nonneg _) hbr n).trans (pow_le_pow_right₀ hbr₁ hn)

private theorem positionWeightThree_bound {a : List Axis} (h₁ : 1 ≤ a.length) (h₇ : a.length ≤ 4)
    (k : Space3) : ‖energyFourierWeight 3 (spatialWeight a positionFourierWeight) k‖ ≤ 1 := by
  rw [energyWeight_norm]
  have hk0 : 0 ≤ bracket k := (bracket_pos k).le
  have hi : 0 ≤ (bracket k ^ 3)⁻¹ := by positivity
  refine (mul_le_mul_of_nonneg_left (spatialWeight_norm_le a positionFourierWeight k) hi).trans ?_
  have he : a.length = a.length - 1 + 1 := by omega
  conv_lhs => rw [he, pow_succ, positionFourierWeight, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ Real.sqrt 2 * ‖k‖), mul_inv_rev]
  have hk : ‖k‖ * ‖k‖⁻¹ ≤ 1 := by by_cases hz : ‖k‖ = 0 <;> simp [hz]
  have hs : (Real.sqrt 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by norm_num [Real.le_sqrt] : 1 ≤ Real.sqrt 2)
  have hp := norm_pow_le_bracket_three k (n := a.length - 1) (by omega)
  calc
    _ = (bracket k ^ 3)⁻¹ *
        (‖k‖ ^ (a.length - 1) * (‖k‖ * ‖k‖⁻¹) * (Real.sqrt 2)⁻¹) := by ring
    _ ≤ (bracket k ^ 3)⁻¹ * (bracket k ^ 3 * 1 * 1) := by gcongr
    _ = 1 := by simp [pow_ne_zero _ (bracket_pos k).ne']

private theorem velocityWeightThree_bound {a : List Axis} (h₆ : a.length ≤ 3) (k : Space3) :
    ‖energyFourierWeight 3 (spatialWeight a velocityFourierWeight) k‖ ≤ 1 := by
  rw [energyWeight_norm]
  have hk0 : 0 ≤ bracket k := (bracket_pos k).le
  have hi : 0 ≤ (bracket k ^ 3)⁻¹ := by positivity
  refine (mul_le_mul_of_nonneg_left (spatialWeight_norm_le a velocityFourierWeight k) hi).trans ?_
  simp only [velocityFourierWeight, norm_div, norm_neg, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), one_div]
  have hs : (Real.sqrt 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by norm_num [Real.le_sqrt] : 1 ≤ Real.sqrt 2)
  have hp := norm_pow_le_bracket_three k h₆
  calc
    _ ≤ (bracket k ^ 3)⁻¹ * (bracket k ^ 3 * 1) := by gcongr
    _ = 1 := by simp [pow_ne_zero _ (bracket_pos k).ne']

private def physicalDerivativeThreeLp (sign : ℝ) (i : Component) (w : Space3 → ℂ)
    (hw : Measurable w) (hb : ∀ k, ‖energyFourierWeight 3 w k‖ ≤ 1) : Phase →L[ℝ] PhysicalL2 :=
  realInverseAngular ∘L spectralMultiplier (weightedSpectrum_measurable 3 hw) hb ∘L fourierSlot sign i

private theorem physicalDerivativeThreeLp_ae {sign : ℝ} {i : Component} {w : Space3 → ℂ}
    {hw : Measurable w} {hb : ∀ k, ‖energyFourierWeight 3 w k‖ ≤ 1}
    {m : ℕ} {y : Amp} (hy : X 3 y) (hym : X m y)
    (hm : MemLp (energyFourierWeight m w) 2 volume) :
    ⇑(physicalDerivativeThreeLp sign i w hw hb (coordinates 3 y)) =ᵐ[volume]
      inverseReal (fun k => w k * (y k i + sign • realMate y k i)) := by
  let f := spectralMultiplier (weightedSpectrum_measurable 3 hw) hb (fourierSlot sign i (coordinates 3 y))
  let s := fun k => w k * (y k i + sign • realMate y k i)
  have he : ⇑f =ᵐ[volume] s :=
    (spectralMultiplier_ae _ _ _).trans (weightedSpectrum_ae hy sign i)
  have hs : MemLp s 2 volume := (memLp_congr_ae he).mp (Lp.memLp f)
  have hf : f = hs.toLp s := Lp.ext (he.trans hs.coeFn_toLp.symm)
  change ⇑(realInverseAngular f) =ᵐ[volume] inverseReal s
  rw [hf]
  exact realInverseAngular_toLp_ae (spectrum_integrable hym hm sign i) hs

private theorem physicalDerivativeThreeLp_norm (sign : ℝ) (i : Component) (w : Space3 → ℂ)
    (hw : Measurable w) (hb : ∀ k, ‖energyFourierWeight 3 w k‖ ≤ 1) :
    ‖physicalDerivativeThreeLp sign i w hw hb‖ ≤ 1 + ‖sign‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  exact (realInverseAngular_norm _).trans ((spectralMultiplier_norm (weightedSpectrum_measurable 3 hw) hb _).trans
    (((fourierSlot sign i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (fourierSlot_norm _ _) (norm_nonneg _))))

/-- Ordered position derivatives of orders one through four in physical Lebesgue L². -/
def phaseThreePositionDerivativeLp (a : List Axis) (h₁ : 1 ≤ a.length) (h₇ : a.length ≤ 4)
    (i : Component) : Phase →L[ℝ] PhysicalL2 :=
  physicalDerivativeThreeLp 1 i (spatialWeight a positionFourierWeight)
    (spatialWeight_measurable a (by unfold positionFourierWeight; fun_prop))
    (positionWeightThree_bound h₁ h₇)

/-- Ordered velocity derivatives of orders zero through three in physical Lebesgue L². -/
def phaseThreeVelocityDerivativeLp (a : List Axis) (h₆ : a.length ≤ 3)
    (i : Component) : Phase →L[ℝ] PhysicalL2 :=
  physicalDerivativeThreeLp (-1) i (spatialWeight a velocityFourierWeight)
    (spatialWeight_measurable a measurable_const) (velocityWeightThree_bound h₆)

theorem phaseThreePositionDerivativeLp_ae (a : List Axis) (h₁ : 1 ≤ a.length) (h₇ : a.length ≤ 4)
    (i : Component) {y : Amp} (hy : SmoothEnergy y) :
    ⇑(phaseThreePositionDerivativeLp a h₁ h₇ i (coordinates 3 y)) =ᵐ[volume]
      spatialDerivative (position y i) a := by
  obtain ⟨hw, he⟩ := positionDerivative_spectrum (m := a.length + 2) le_rfl hy i
  rw [he]
  exact physicalDerivativeThreeLp_ae (hy 3) (hy (a.length + 2)) hw

theorem phaseThreeVelocityDerivativeLp_ae (a : List Axis) (h₆ : a.length ≤ 3)
    (i : Component) {y : Amp} (hy : SmoothEnergy y) :
    ⇑(phaseThreeVelocityDerivativeLp a h₆ i (coordinates 3 y)) =ᵐ[volume]
      spatialDerivative (velocity y i) a := by
  obtain ⟨hw, he⟩ := velocityDerivative_spectrum (m := a.length + 2) le_rfl hy i
  rw [he]
  exact physicalDerivativeThreeLp_ae (hy 3) (hy (a.length + 2)) hw

theorem phaseThreePositionDerivativeLp_norm (a : List Axis) (h₁ : 1 ≤ a.length) (h₇ : a.length ≤ 4)
    (i : Component) : ‖phaseThreePositionDerivativeLp a h₁ h₇ i‖ ≤ 2 := by
  simpa only [phaseThreePositionDerivativeLp, norm_one, one_add_one_eq_two] using
    physicalDerivativeThreeLp_norm 1 i _ _ _

theorem phaseThreeVelocityDerivativeLp_norm (a : List Axis) (h₆ : a.length ≤ 3) (i : Component) :
    ‖phaseThreeVelocityDerivativeLp a h₆ i‖ ≤ 2 := by
  simpa only [phaseThreeVelocityDerivativeLp, norm_neg, norm_one, one_add_one_eq_two] using
    physicalDerivativeThreeLp_norm (-1) i _ _ _

end QG.Scalar.Geometry.Dirichlet
