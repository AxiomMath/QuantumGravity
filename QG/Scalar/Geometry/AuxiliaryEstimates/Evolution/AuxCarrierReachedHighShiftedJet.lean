import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierLowerTimeRate
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedMatrix

/-! Order-43 control of the exact spatial right side of the compressed
carrier equations. The shifted derivative consumes the 44th word slot. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem cylinderRescaledCutJet_shifted_split {ε : ℝ} (hε : 0 < ε)
    (Q : ℝ) (n : ℕ) (i : Axis) (I : Fin 43 → Option Index) (w : CylinderL2) :
    cylinderRescaledCutJet ε I n (cylinderCutDerivative Q n i w) =
      ((ε⁻¹ : ℝ) : ℂ) • cylinderRescaledCutJet ε (Fin.snoc I (some i.succ)) n w +
        ((Q * kr i 2 : ℝ) : ℂ) • cylinderRescaledCutJet ε (Fin.snoc I (some 0)) n w := by
  let X := cylinderRescaledCutJet ε (Fin.snoc I (some i.succ)) n w
  let Y := cylinderRescaledCutJet ε (Fin.snoc I (some 0)) n w
  let D := cylinderCutDerivative Q n i w
  apply Lp.ext
  filter_upwards [cylinderRescaledCutJet_ae ε I n D, cylinderCutDerivative_ae Q n i w,
    cylinderRescaledCutJet_ae ε (Fin.snoc I (some i.succ)) n w,
    cylinderRescaledCutJet_ae ε (Fin.snoc I (some 0)) n w,
    Lp.coeFn_add (((ε⁻¹ : ℝ) : ℂ) • X) (((Q * kr i 2 : ℝ) : ℂ) • Y),
    Lp.coeFn_smul (((ε⁻¹ : ℝ) : ℂ)) X, Lp.coeFn_smul (((Q * kr i 2 : ℝ) : ℂ)) Y]
    with p hJ hD hX hY hAdd hSX hSY
  change _ = ((((ε⁻¹ : ℝ) : ℂ) • X + ((Q * kr i 2 : ℝ) : ℂ) • Y : CylinderL2) p)
  rw [hJ,hAdd,Pi.add_apply,hSX,hSY,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  change _ = _ * X p + _ * Y p
  change X p = _ at hX
  change Y p = _ at hY
  rw [hX,hY]
  by_cases hp : p ∈ cylinderCutSet n
  · simp only [Set.indicator_of_mem hp,cylinderEnvelopeDifferentiated,
      Fin.prod_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last]
    change D p = _ at hD
    rw [hD,Set.indicator_of_mem hp]
    have hm : auxModeMultiplier Q i p.1 p.2 =
        ((ε⁻¹ : ℝ) : ℂ) * cylinderEnvelopeEnergySymbol ε (some i.succ) p +
          ((Q * kr i 2 : ℝ) : ℂ) * cylinderEnvelopeEnergySymbol ε (some 0) p := by
      simp only [cylinderEnvelopeEnergySymbol,Option.elim_some,Fin.cases_succ,Fin.cases_zero]
      rw [← mul_assoc,← Complex.ofReal_mul,inv_mul_cancel₀ hε.ne',Complex.ofReal_one,one_mul]
      simp only [cylinderEnvelopeSymbol,Fin.cases_zero,Fin.cases_succ,auxModeMultiplier,
        zero_mul, add_zero,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_intCast]
      ring
    rw [hm]
    ring
  · simp only [Set.indicator_of_notMem hp,mul_zero,add_zero]

private theorem enorm_cylinderRescaledCutJet_le_weight (ε : ℝ) (n r : ℕ)
    (I : Fin (2*r) → Option Index) (w : CylinderL2) :
    ‖cylinderRescaledCutJet ε I n w‖ₑ ≤
      eLpNorm (cylinderRescaledMode ε r (fun l ξ => cylinderCut n w (l,ξ)))
        2 phaseFrequencyMeasure := by
  apply (ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 by norm_num)).mp
  rw [ENNReal.rpow_two,ENNReal.rpow_two,← sum_enorm_sq_cylinderRescaledCutJet]
  exact Finset.single_le_sum
    (f := fun W : Fin (2*r) → Option Index => ‖cylinderRescaledCutJet ε W n w‖ₑ^2)
    (fun _ _ => zero_le) (Finset.mem_univ I)

/-- The shifted spatial derivative in any order-43 word costs
`ε⁻¹ + |Q|` times the order-44 norm, uniformly in the cutoff. -/
theorem norm_cylinderRescaledCutJet_fortyThree_shifted_le {ε : ℝ} (hε : 0 < ε)
    (Q : ℝ) (n : ℕ) (i : Axis) (I : Fin 43 → Option Index) (w : CylinderL2) {E : ℝ}
    (hE : 0 ≤ E)
    (hw : eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => cylinderCut n w (l,ξ)))
      2 phaseFrequencyMeasure ≤ ENNReal.ofReal E) :
    ‖cylinderRescaledCutJet ε I n (cylinderCutDerivative Q n i w)‖ ≤ (ε⁻¹ + |Q|) * E := by
  have hWord (a : Index) : ‖cylinderRescaledCutJet ε (Fin.snoc I (some a)) n w‖ ≤ E := by
    rw [← ENNReal.ofReal_le_ofReal_iff hE, ofReal_norm]
    exact (enorm_cylinderRescaledCutJet_le_weight ε n 22 _ w).trans hw
  rw [cylinderRescaledCutJet_shifted_split hε]
  have hQ : ‖((Q * kr i 2 : ℝ) : ℂ)‖ ≤ |Q| := by
    by_cases hi : i = 2 <;> simp [kr,hi]
  calc
    _ ≤ ‖((ε⁻¹ : ℝ) : ℂ) • cylinderRescaledCutJet ε (Fin.snoc I (some i.succ)) n w‖ +
        ‖((Q * kr i 2 : ℝ) : ℂ) • cylinderRescaledCutJet ε (Fin.snoc I (some 0)) n w‖ :=
      norm_add_le _ _
    _ ≤ ε⁻¹ * E + |Q| * E := by
      rw [norm_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hWord i.succ) (inv_nonneg.mpr hε.le))
        (mul_le_mul hQ (hWord 0) (norm_nonneg _) (abs_nonneg _))
    _ = _ := (add_mul _ _ _).symm

end QG.Scalar.Geometry.AuxiliaryPrice
