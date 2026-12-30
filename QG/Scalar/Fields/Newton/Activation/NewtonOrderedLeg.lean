import QG.Scalar.Fields.Newton.Readings.NewtonReadings
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMeasurements

/-! Additive energy, momentum and reserve readings for an ordered copy. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Scattering Canonical.CellRegion Canonical.RadialDelay
open private omega_measurable from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveCarrier
open private trialOrderedSubtractionFilter from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMeasurements

set_option autoImplicit false

/-- The energy, three momentum components and reserve energy contributed
by a single leg at the selected lower edge. -/
def newtonOrderedLeg (c : Constants) (F : Profiles) (j : ℕ) (q r h : ℝ) (i : Fin 5)
    (k : Space3) : ℝ :=
  let ω := omega c r k
  let t := trialThetaAtLowerEdge F j q ω ^ 2
  legEnergy c k * ![t, t * unitDirection k 0, t * unitDirection k 1, t * unitDirection k 2,
    trialOrderedSubtractionFilter h ω ^ 2] i

theorem newtonOrderedLeg_measurable (c : Constants) (F : Profiles) (j : ℕ) (q r h : ℝ)
    (i : Fin 5) : Measurable (newtonOrderedLeg c F j q r h i) := by
  have hω := omega_measurable c r
  have hTheta := ((trialThetaAtLowerEdge_continuous F j q).measurable.comp hω).pow_const 2
  have hReserve : Continuous (trialOrderedSubtractionFilter h) := by
    unfold trialOrderedSubtractionFilter
    fun_prop
  have hCut := (hReserve.measurable.comp hω).pow_const 2
  have hUnit : Measurable (unitDirection : Space3 → Space3) :=
    measurable_norm.inv.smul measurable_id
  have hDir (t : Fin 3) : Measurable (fun k : Space3 => unitDirection k t) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) t).measurable.comp hUnit
  have hE := legEnergy_measurable c
  fin_cases i
  · exact hE.mul hTheta
  · exact hE.mul (hTheta.mul (hDir 0))
  · exact hE.mul (hTheta.mul (hDir 1))
  · exact hE.mul (hTheta.mul (hDir 2))
  · exact hE.mul hCut

theorem abs_newtonOrderedLeg_le (c : Constants) (F : Profiles) (j : ℕ) (q r h : ℝ)
    (i : Fin 5) (k : Space3) :
    |newtonOrderedLeg c F j q r h i k| ≤ 1 / c.mass * (c.hbar * ‖k‖) := by
  let ω := omega c r k
  have hLeg (b : ℝ) (hb : |b| ≤ 1) :
      |legEnergy c k * b| ≤ 1 / c.mass * (c.hbar * ‖k‖) := by
    have hE : 0 ≤ legEnergy c k :=
      div_nonneg (mul_nonneg c.quantum.le (norm_nonneg _)) (Real.sqrt_nonneg _)
    rw [abs_mul, abs_of_nonneg hE]
    exact (mul_le_of_le_one_right hE hb).trans_eq (by unfold legEnergy; ring)
  have hSq {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) : |b ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg b)]
    simpa only [one_pow] using pow_le_pow_left₀ hb.1 hb.2 2
  have hTheta := hSq (trialThetaAtLowerEdge_range F j q ω)
  have hReserve : trialOrderedSubtractionFilter h ω ∈ Icc (0 : ℝ) 1 := by
    unfold trialOrderedSubtractionFilter
    exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul _)⟩
  have hDir (t : Fin 3) : |unitDirection k t| ≤ 1 :=
    ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le (unitDirection k) t)).trans
      (norm_unitDirection_le_one k)
  have hProd (t : Fin 3) :
      |trialThetaAtLowerEdge F j q ω ^ 2 * unitDirection k t| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hDir t)).trans hTheta
  fin_cases i
  · exact hLeg _ hTheta
  · exact hLeg _ (hProd 0)
  · exact hLeg _ (hProd 1)
  · exact hLeg _ (hProd 2)
  · exact hLeg _ (hSq hReserve)

private def orderedVector (p : Fin 5 → ℝ) : Space3 := !₂[p 1, p 2, p 3]

/-- Recover the measured triple after summing the additive coordinates. -/
def newtonOrderedPoint (p : Fin 5 → ℝ) : ℝ × ℝ × ℝ :=
  (p 0, ‖orderedVector p‖, p 4)

theorem newtonOrderedPoint_zero : newtonOrderedPoint 0 = 0 := by
  have hV : orderedVector 0 = 0 := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  simp [newtonOrderedPoint, hV]

theorem newtonOrderedPoint_lipschitz (P p : Fin 5 → ℝ) :
    ‖newtonOrderedPoint P - newtonOrderedPoint p‖ ≤ 3 * ‖P - p‖ := by
  let D := ‖P - p‖
  have hD : 0 ≤ D := norm_nonneg _
  have hCoord (i : Fin 5) : |P i - p i| ≤ D := by
    simpa only [D, Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (P - p) i
  have hSq (i : Fin 5) : (P i - p i) ^ 2 ≤ D ^ 2 := by
    rw [← sq_abs (P i - p i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hCoord i) 2
  have hV : ‖orderedVector P - orderedVector p‖ ≤ 3 * D := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change (P 1 - p 1) ^ 2 + (P 2 - p 2) ^ 2 + (P 3 - p 3) ^ 2 ≤ (3 * D) ^ 2
    nlinarith only [hSq 1, hSq 2, hSq 3, sq_nonneg D]
  have hEnd : D ≤ 3 * D := by linarith
  simp only [newtonOrderedPoint, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs,
    max_le_iff]
  exact ⟨(hCoord 0).trans hEnd,
    (abs_norm_sub_norm_le _ _).trans hV, (hCoord 4).trans hEnd⟩

/-- The selected occupation measurement is exactly the recombination of
the five additive readings on every shell. -/
theorem trialOrderedMeasurement_eq_newtonOrderedPoint (c : Constants) (F : Profiles) (j : ℕ)
    (q r h : ℝ) (n : ℕ) (k : Shell n) :
    (trialOrderedMeasurement (c := c) F j q r h).value n k =
      newtonOrderedPoint (newtonReadings r (newtonOrderedLeg c F j q r h) k) := by
  let p := newtonReadings r (newtonOrderedLeg c F j q r h) k
  have hCoordinate (t : Fin 3) :
      trialOrderedMeasuredMomentum (c := c) F j q r k t =
        (∑ l, legEnergy c (k l) *
          (trialThetaAtLowerEdge F j q (omega c r (k l)) ^ 2 * unitDirection (k l) t)) / r := by
    rw [trialOrderedMeasuredMomentum, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]
    congr 1
    let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) t
    change proj (∑ l, (legEnergy c (k l) * trialThetaAtLowerEdge F j q
      (omega c r (k l)) ^ 2) • unitDirection (k l)) = _
    rw [map_sum]
    change (∑ l, (legEnergy c (k l) * trialThetaAtLowerEdge F j q
      (omega c r (k l)) ^ 2) * unitDirection (k l) t) = _
    simp only [mul_assoc]
  have hMom : trialOrderedMeasuredMomentum (c := c) F j q r k = orderedVector p := by
    apply PiLp.ext
    intro t
    fin_cases t
    · exact hCoordinate 0
    · exact hCoordinate 1
    · exact hCoordinate 2
  change (p 0, ‖trialOrderedMeasuredMomentum (c := c) F j q r k‖, p 4) = newtonOrderedPoint p
  rw [hMom]
  rfl

end QG.Scalar.Fields
