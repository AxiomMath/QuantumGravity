import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierMassGradientHigh
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedConfigurationReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierSpatialEntranceTail

/-! Pointwise prices for the mass coefficient and the same lifted
Fourier derivatives used in the divided time block. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private hasDerivAt_evalMode_lifted_axis from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierMassGradientHigh
open private evalMode_change_carrier from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicReadout
open private modeConjugateSymmetric_configurationSources from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealField
open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace

/-- The low multiplier price of the reached mass gradient comes from
the reached spatial rate and the tail of the original entrance. -/
theorem exists_reached_massSource_liftedGradient_pointwise (c : Constants) :
    ∃ δ K J : ℝ, 0 < δ ∧ 0 ≤ K ∧ 0 ≤ J ∧
      ∀ (P : ReducedTaylorData c) (M : ReducedMassTaylor) {s : ℕ}, 2 ≤ s →
      ∀ (n : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1)
        (u : CylinderReducedState) (g : Axis → ReducedComponent → CylinderL2)
        (d : Axis → CylinderL1) {Z W B : ℝ},
      let A := configurationSources s n a u
      let L := cylinderMassSource M s A
      let z (θ : ℝ) (x : Space3) := reachedConfigurationReadout s n Q θ x a u
      P.Fits s A → M.Fits s A → u.FourierReal →
      (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
      (∀ θ x, (∀ k, z θ x ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) ∧
        z θ x ∈ eball (0 : ReducedComponent → ℝ) M.radius ∧ ‖z θ x‖ < δ ∧ ‖z θ x‖ ≤ Z) →
      (∀ i j l, (fun k => g i j (l,k)) =ᵐ[volume]
        phaseModeDerivative Q i (sourceDensity s (a j)) l) →
      (∀ i j, u (.inr (i.succ,j)) =
        cylinderCut n (g i j) + cylinderCutDerivative Q n i (u (.inl j))) →
      0 ≤ B →
      (∀ i j, eLpNorm (cylinderWeightedMode 4 (fun l k => g i j (l,k)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal B) →
      (∀ (i : Axis) j θ x, ‖(cylinderCutReadout n 0 θ x (u (.inr (i.succ,j)))).re‖ ≤ W) →
      (∀ i, ⇑(d i) =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i L) →
      (∀ θ x, ‖(evalMode 0 (fun l k => L (l,k)) θ x).re‖ ≤ K * Z) ∧
      (∀ i θ x, ‖(evalMode 0 (fun l k => d i (l,k)) θ x).re‖ ≤
        K * (W + J * (1 + (n : ℝ)^2)⁻¹ * B)) := by
  obtain ⟨δ,K,hδ,hK,hCoeff⟩ := exists_hasDerivAt_cylinderUndividedCoefficient_readout_bound c none
  obtain ⟨J,hJ,hTail⟩ := exists_spatialEntranceTail_value_and_derivative_le
  refine ⟨δ,K,J,hδ,hK,hJ,?_⟩
  intro P M s hs n Q a u g d Z W B A L z hP hM hu ha hChart hg hComp hB hG hW hd
  have hBoth (i : Axis) (φ : ℝ) (x : Space3) :
      ‖(evalMode 0 (fun l k => L (l,k)) φ x).re‖ ≤ K * Z ∧
      ‖(evalMode 0 (fun l k => d i (l,k)) φ x).re‖ ≤
        K * (W + J * (1 + (n : ℝ)^2)⁻¹ * B) := by
    let θ := φ + 0 * x 2 - Q * x 2
    let line (t : ℝ) := x + t • axis i
    let v (j : ReducedComponent) :=
      (cylinderCutReadout n Q θ x (u (.inr (i.succ,j)))).re +
        ((evalMode Q (phaseModeDerivative Q i (sourceDensity s (a j))) θ x).re -
          (cylinderCutReadout n Q θ x (g i j)).re)
    have hline : line 0 = x := by simp [line]
    have hD : HasDerivAt (fun t => z θ (line t)) v 0 := by
      apply hasDerivAt_pi.mpr
      intro j
      have hA₁ : modeSourceNorm 1 1 (sourceDensity s (a j)) < ∞ :=
        (modeSourceNorm_order_mono (by omega) 1 _).trans_lt
          ((modeSourceNorm_sourceDensity s (a j)).trans_lt enorm_lt_top)
      exact hasLineDerivAt_reachedConfigurationReadout s n Q θ x a u i j
        (g i j) hA₁ (hComp i j)
    have hRead (t : ℝ) : P.Fits s A ∧ M.Fits s A ∧
        (∀ k, z θ (line t) ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) ∧
        z θ (line t) ∈ eball (0 : ReducedComponent → ℝ) M.radius ∧
        ∀ j, evalMode Q (sourceDensity s (A j)) θ (line t) = (z θ (line t) j : ℂ) :=
      ⟨hP,hM,(hChart θ (line t)).1,(hChart θ (line t)).2.1,fun j =>
        evalMode_eq_ofReal_re (modeConjugateSymmetric_configurationSources s n a ha u hu j) θ (line t)⟩
    obtain ⟨hValue, df, hdf, hdfBound⟩ := hCoeff P M s Q (fun _ => A) (fun _ => θ) line
      (fun t => z θ (line t)) 0 v (by rw [hline]; exact (hChart θ x).2.2.1)
      hD (.of_forall hRead)
    have hMass₁ : modeSourceNorm 1 1 (fun l k => L (l,k)) < ∞ := by
      let tail := (sourceTaylorExpansion s (coordinateTaylorCoefficient M.series)).sum A
      have he (l : ℤ) : (fun k => L (l,k)) =ᵐ[volume]
          fun k => (auxFourierNormalization : ℂ) * sourceDensity s tail l k :=
        cylinder_ae_section (normalizedCylinderCoefficient_ae s tail) l
      rw [modeSourceNorm_congr_ae he, modeSourceNorm_const_mul]
      exact ENNReal.mul_lt_top enorm_lt_top
        ((modeSourceNorm_order_mono (by omega) 1 _).trans_lt
          ((modeSourceNorm_sourceDensity s tail).trans_lt enorm_lt_top))
    have hFourier := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_evalMode_lifted_axis Q θ x i
        (fun _ => (Lp.stronglyMeasurable L).measurable.comp
          (measurable_const.prodMk measurable_id)) hMass₁)
    have hdfEq : (evalMode Q (phaseModeDerivative Q i (fun l k => L (l,k))) θ x).re = df :=
      hFourier.unique hdf
    have hCoeffMode := evalMode_change_carrier Q 0 φ x (fun l k => L (l,k))
    have hGradMode := evalMode_change_carrier Q 0 φ x (fun l k => d i (l,k))
    have hDEval := evalMode_congr_ae Q θ x (cylinder_ae_section (hd i))
    change evalMode Q (fun l k => d i (l,k)) θ x =
      evalMode Q (phaseModeDerivative Q i (fun l k => L (l,k))) θ x at hDEval
    have hv : ‖v‖ ≤ W + J * (1 + (n : ℝ)^2)⁻¹ * B := by
      have hW₀ := (norm_nonneg _).trans (hW i (.inr ()) φ x)
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro j
      have hGmode := evalMode_change_carrier Q 0 φ x (phaseModeDerivative Q i (sourceDensity s (a j)))
      have hvmode (b : CylinderL2) :
          cylinderCutReadout n Q θ x b = cylinderCutReadout n 0 φ x b := by
        rw [cylinderCutReadout_apply, cylinderCutReadout_apply]
        exact evalMode_change_carrier Q 0 φ x _
      have hEntry := ((hTail s n hs Q i (a j) (g i j) (hg i j) hB (hG i j)).2 (x, φ)).1
      dsimp only [v]
      rw [hvmode, hGmode, hvmode]
      exact (norm_add_le _ _).trans (add_le_add (hW i j φ x) (by simpa only [Real.norm_eq_abs, realEnvelopeMode] using hEntry))
    constructor
    · rw [← hCoeffMode]
      change ‖(evalMode Q (fun l k => L (l,k)) θ x).re‖ ≤ _
      exact ((by simpa only [hline, cylinderUndividedCoefficient, Option.elim] using hValue :
        ‖(evalMode Q (fun l k => L (l,k)) θ x).re‖ ≤ K * ‖z θ x‖)).trans
        (mul_le_mul_of_nonneg_left (hChart θ x).2.2.2 hK)
    · rw [← hGradMode]
      change ‖(evalMode Q (fun l k => d i (l,k)) θ x).re‖ ≤ _
      rw [hDEval, hdfEq]
      exact hdfBound.trans (mul_le_mul_of_nonneg_left hv hK)
  exact ⟨fun θ x => (hBoth 0 θ x).1, fun i θ x => (hBoth i θ x).2⟩

end QG.Scalar.Geometry.AuxiliaryPrice
