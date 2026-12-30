import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderL1Readout
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderConfigurationBudget
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderLocalizedInitial
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedConfigurationReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderDivergence

/-! The density derivatives in the undivided energy are the derivatives
of the physical readout of the attained coefficients. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxHeartbeats 1200000

open private cylinderL1_readout_measurable cylinderL1_readout_modeNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderL1Readout
open private modeConjugateSymmetric_congr from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCoefficientReality
open private modeConjugateSymmetric_configurationSources from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealField
open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace
open private phaseModeDerivative_reality from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderLocalizedInitial
open private contDiffAt_apply_complex_bilinear from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedFlow

theorem cylinderUndividedCoefficient_reality {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (s : ℕ) (Q : ℝ) (A : ReducedComponent → HarmonicLp 1)
    (hP : P.Fits s A) (hM : M.Fits s A)
    (hreal : ∀ j, ModeConjugateSymmetric (sourceDensity s (A j)))
    (hRad : ∀ θ x i, (fun j => (evalMode Q (sourceDensity s (A j)) θ x).re) ∈
      eball (0 : ReducedComponent → ℝ) (P.radius i))
    (hRadM : ∀ θ x, (fun j => (evalMode Q (sourceDensity s (A j)) θ x).re) ∈
      eball (0 : ReducedComponent → ℝ) M.radius) (k : Option ReducedCoefficient) :
    ModeConjugateSymmetric (fun l ξ => cylinderUndividedCoefficient P M s A k (l,ξ)) := by
  let a := cylinderUndividedCoefficient P M s A k
  apply modeConjugateSymmetric_of_real_evalMode Q (cylinderL1_readout_measurable a)
    ((cylinderL1_readout_modeNorm a).trans_lt enorm_lt_top)
  intro θ x
  rw [evalMode_cylinderUndividedCoefficient P M s Q θ x hP hM _
    (fun j => evalMode_eq_ofReal_re (hreal j) θ x) (hRad θ x) (hRadM θ x) k,
    Complex.star_def, Complex.conj_ofReal]

private theorem contDiffAt_cylinderUndividedCoefficient {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ) (A : ReducedComponent → HarmonicLp 1)
    (hP : P.Fits s A) (hM : M.Fits s A) (k : Option ReducedCoefficient) :
    ContDiffAt ℝ 1 (fun a => cylinderUndividedCoefficient P M s a k) A := by
  cases k with
  | none => exact contDiffAt_cylinderMassSource M s A hM
  | some i =>
    let B := (sourceTaylorExpansion s (coordinateTaylorCoefficient M.series)).sum
    let C := (sourceTaylorExpansion s (coordinateTaylorCoefficient (P.series i))).sum
    have hB : ContDiffAt ℝ 1 B A :=
      (sourceTaylorSum_smooth_and_density s M.series A M.inner_pos
        (M.inner_lt.trans_le M.hasSeries.r_le) hM).1.of_le (by decide)
    have hC : ContDiffAt ℝ 1 C A :=
      (sourceTaylorSum_smooth_and_density s (P.series i) A (P.inner_pos i)
        ((P.inner_lt i).trans_le (P.hasSeries i).r_le) (hP i)).1.of_le (by decide)
    apply ((normalizedCylinderCoefficient s).restrictScalars ℝ).contDiff.contDiffAt.comp
    exact (hC.add (hB.const_smul _)).add
      (contDiffAt_apply_complex_bilinear (sourceProductCLM s) hB hC)

/-- At any reached fitted state, this L¹ derivative has the physical
pointwise derivative as its readout at every phase and position. -/
theorem hasDerivAt_cylinderUndividedCoefficient_density {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s n : ℕ) (a : ReducedComponent → HarmonicLp 1)
    (u : ℝ → CylinderReducedState) (t : ℝ)
    (hP : P.Fits s (configurationSources s n a (u t)))
    (hM : M.Fits s (configurationSources s n a (u t)))
    (hFlow : ∀ j, HasDerivAt (fun τ => u τ (.inl j)) (u t (.inr (0,j))) t)
    (k : Option ReducedCoefficient) :
    ∃ d : CylinderL1, HasDerivAt (fun τ =>
      cylinderUndividedCoefficient P M s (configurationSources s n a (u τ)) k) d t := by
  have h := hasDerivAt_pi.mpr (fun j =>
    hasDerivAt_configurationSources_component s n a u j t _ (hFlow j))
  have hd := (contDiffAt_cylinderUndividedCoefficient P M s _ hP hM k).differentiableAt
    (by decide : (1 : ℕ∞ω) ≠ 0)
  have hh := hd.hasFDerivAt.comp_hasDerivAt t h
  exact ⟨_, hh⟩

/-- A line derivative of the normalized coefficient reads the actual
frequency-space divergence density. -/
theorem hasLineDerivAt_normalizedCylinderCoefficient (s : ℕ) (hs : 0 < s)
    (Q θ : ℝ) (x : Space3) (i : Axis) (A : HarmonicLp 1) :
    HasLineDerivAt ℝ (fun y => (cylinderL1Readout Q θ y (normalizedCylinderCoefficient s A)).re)
      (cylinderL1Readout Q θ x (normalizedCylinderCoefficientDerivative s hs Q i A)).re x (axis i) := by
  have hF : modeSourceNorm 1 1 (fun l ξ => normalizedCylinderCoefficient s A (l,ξ)) < (⊤ : ℝ≥0∞) := by
    rw [modeSourceNorm_congr_ae (cylinder_ae_section (normalizedCylinderCoefficient_ae s A)),
      modeSourceNorm_const_mul]
    exact ENNReal.mul_lt_top enorm_lt_top
      (((modeSourceNorm_order_mono hs 1 (sourceDensity s A)).trans_eq
        (modeSourceNorm_sourceDensity s A)).trans_lt enorm_lt_top)
  exact hasLineDerivAt_cylinderL1Readout Q θ x i _ _ hF
    (normalizedCylinderCoefficientDerivative_ae s hs Q i A)

theorem normalizedCylinderCoefficientDerivative_reality (s : ℕ) (hs : 0 < s)
    (Q : ℝ) (i : Axis) (A : HarmonicLp 1)
    (hA : ModeConjugateSymmetric (fun l ξ => normalizedCylinderCoefficient s A (l,ξ))) :
    ModeConjugateSymmetric (fun l ξ => normalizedCylinderCoefficientDerivative s hs Q i A (l,ξ)) :=
  modeConjugateSymmetric_congr (cylinder_ae_section (normalizedCylinderCoefficientDerivative_ae s hs Q i A))
    (phaseModeDerivative_reality hA Q i)


/-- Physical readout of the actual L¹ time derivative agrees with every
pointwise derivative obtained from the reached analytic coefficient. -/
theorem cylinderL1Readout_time_derivative_eq (Q θ : ℝ) (x : Space3)
    {g : ℝ → CylinderL1} {d : CylinderL1} {t D : ℝ}
    (hd : HasDerivAt g d t)
    (hD : HasDerivAt (fun τ => (evalMode Q (fun l ξ => g τ (l,ξ)) θ x).re) D t) :
    (cylinderL1Readout Q θ x d).re = D :=
  (hasDerivAt_cylinderL1Readout Q θ x hd).unique hD

/-- The shifted physical derivative obtained along the configuration line
agrees with the readout of the normalized divergence density. -/
theorem normalizedCylinderCoefficientDerivative_readout_eq (s : ℕ) (hs : 0 < s)
    (Q θ : ℝ) (x : Space3) (i : Axis) (A : HarmonicLp 1) {D : ℝ}
    (hD : HasLineDerivAt ℝ
      (fun y => (evalMode Q (fun l ξ => normalizedCylinderCoefficient s A (l,ξ)) θ y).re)
      D x (axis i)) :
    (cylinderL1Readout Q θ x (normalizedCylinderCoefficientDerivative s hs Q i A)).re = D :=
  (hasLineDerivAt_normalizedCylinderCoefficient s hs Q θ x i A).unique hD

end QG.Scalar.Geometry.AuxiliaryPrice
