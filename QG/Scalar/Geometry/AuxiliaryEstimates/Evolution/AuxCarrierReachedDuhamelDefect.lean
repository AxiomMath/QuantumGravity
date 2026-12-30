import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedDuhamelRows
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierTimeBlockTopDefect
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealField

/-! The top divided compression estimate on the exact reached row. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private modeConjugateSymmetric_rate modeConjugateSymmetric_configurationSources from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealField
open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace
open private modeConjugateSymmetric_congr from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCoefficientReality
open private normL1_finite from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedReadout

/-- The actual unprojected divided acceleration is Fourier-real on the
real fitted chart, before applying the Galerkin projection. -/
theorem cylinderReducedAcceleration_fourierReal {c : Constants} (P : ReducedTaylorData c)
    (s n : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
    (hu : u.FourierReal) (ha : ∀ j, ModeConjugateSymmetric (sourceDensity s (a j)))
    (hFit : P.Fits s (configurationSources s n a u))
    (hRad : ∀ θ x k, (fun j => (evalMode Q (sourceDensity s (configurationSources s n a u j)) θ x).re)
      ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) (j : ReducedComponent) :
    let F := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
    cylinderRealityReflection F = F := by
  intro F
  let f := cylinderReducedAcceleration P s n Q a u j
  let Z (θ : ℝ) (x : Space3) (j : ReducedComponent) :=
    (evalMode Q (sourceDensity s (configurationSources s n a u j)) θ x).re
  let W (θ : ℝ) (x : Space3) (k : ReducedRate) :=
    (evalMode Q (intersectionDensity s (sourceRate s n u k)) θ x).re
  let D (θ : ℝ) (x : Space3) (i : Axis) (b : Index) :=
    (evalMode Q (intersectionDensity s (sourceRateDerivative s n Q u i (b,j))) θ x).re
  apply (cylinderRealityReflection_eq_iff _).mpr
  refine modeConjugateSymmetric_congr (cylinder_ae_section (accelerationToCylinder_ae s f)) ?_
  apply modeConjugateSymmetric_of_real_evalMode Q (intersectionDensity_measurable s f)
    (normL1_finite s f.val.1)
  intro θ x
  rw [eval_cylinderReducedAcceleration P s n Q θ x a u j (Z θ x) (W θ x) (D θ x)
    hFit (hRad θ x) _ _ _, Complex.star_def, Complex.conj_ofReal]
  · intro k
    exact evalMode_eq_ofReal_re (modeConjugateSymmetric_configurationSources s n a ha u hu k) θ x
  · intro k
    exact evalMode_eq_ofReal_re (modeConjugateSymmetric_rate s n (u (.inr k)) (hu _)) θ x
  · intro i b
    let d := cylinderCutDerivative Q n i
    have hd := (cylinderRealityReflection_cutDerivative Q n i (u (.inr (b,j)))).trans
      (congrArg d (hu (.inr (b,j))))
    exact evalMode_eq_ofReal_re (modeConjugateSymmetric_rate s n (d (u (.inr (b,j)))) hd) θ x

set_option maxHeartbeats 1800000 in
/-- The full divided acceleration costs order one in the instantaneous
rate norm. Its exact compression defect costs an additional factor μ,
plus a removable order-μ² cutoff error uniform over the bootstrap ball. -/
theorem exists_eventually_carrierReachedDuhamel_defect_le {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {m : ℕ} (hm : 3 ≤ m)
    {A J : ℝ} (hA : 0 ≤ A) (hJ : 0 ≤ J) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (s : ℕ) (Q : ℝ) {μ Hmass Fmax : ℝ},
      0 < μ → 0 ≤ Hmass → 0 ≤ Fmax →
      C * (A*μ + Hmass * ε ^ (-3/2 : ℝ)) ≤ 1/2 →
      ∀ᶠ n : ℕ in atTop,
      ∀ (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent)
      {E H : ℝ}, 0 ≤ E → 0 ≤ H →
      let Z := configurationSources s n a u
      let B := cylinderMassSource M s Z
      let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
      ‖B‖ < 1 →
      (∃ dB : Axis → CylinderL1,
        (∀ i, ⇑(dB i) =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i B) ∧
        ((fun p => B (-p)) =ᵐ[phaseFrequencyMeasure] fun p => star (B p)) ∧
        (∀ i, ModeConjugateSymmetric (fun l k => dB i (l,k))) ∧
        (∀ t x, ‖(evalMode 0 (fun l k => B (l,k)) t x).re‖ ≤ A*μ) ∧
        (∀ i t x, ‖(evalMode 0 (fun l k => dB i (l,k)) t x).re‖ ≤ A*μ) ∧
        carrierRescaledNorm ε m (fun l k => B (l,k)) ≤ ENNReal.ofReal Hmass ∧
        (∀ i, carrierRescaledNorm ε m (fun l k => dB i (l,k)) ≤ ENNReal.ofReal Hmass)) →
      cylinderRealityReflection f = f →
      carrierDividedRescaledNorm ε Q m f ≤ ENNReal.ofReal Fmax →
      carrierDividedRescaledNorm ε Q m f ≤ ENNReal.ofReal (J*(μ+E+H)) →
      carrierDividedRescaledNorm ε Q m
        (cylinderCompressedField P M s n Q a u (.inr (0,j)) - cylinderCut n f) ≤
          ENNReal.ofReal ((2*C*A*J+1) * (μ^2 + μ*(E+H))) := by
  obtain ⟨C,hC,hDef⟩ := exists_eventually_carrierTimeBlock_topDefect_le hm
  refine ⟨C,hC,?_⟩
  intro ε hε hε₁ s Q μ Hmass Fmax hμ hHmass hFmax hSmall
  filter_upwards [hDef hε hε₁ Q (mul_nonneg hA hμ.le) hHmass hFmax (sq_pos_of_pos hμ) hSmall]
    with n hn
  intro a u j E H hE hH Z B f hB hMass hReal hF hInst
  obtain ⟨dB,hdB,hBr,hdBr,hBs,hdBs,hBH,hdBH⟩ := hMass
  have hp : 0 ≤ J*(μ+E+H) := by positivity
  refine (hn B dB hB hdB hBr hdBr hBs hdBs hBH hdBH f hReal hp hF hInst).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hpos : 0 ≤ μ*(E+H) := by positivity
  nlinarith only [hpos]

end QG.Scalar.Geometry.AuxiliaryPrice
