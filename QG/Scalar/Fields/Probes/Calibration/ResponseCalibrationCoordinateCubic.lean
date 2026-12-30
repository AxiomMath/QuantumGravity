import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationCoordinatePair

/-! Absolute convergence and Fubini on the original conserving plane. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson
open private modeMeasure from QG.Boson.Removal.Modes
open private coordinateFubini from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationCoordinateFubiniCore
open private coordinateWeightedColumn coordinateInputEnvelope coordinate_weighted_bound
  coordinate_envelope_integrable coordinate_weighted_measurable coordinate_dividedLeg_modeIntegral
  from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationCoordinateColumnBounds
open private coordinate_integrable_boundedSupport from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationCoordinatePair
open private responseCalibrationAnnularCubic_measurable
  from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveBound

private abbrev IncidentMode := Space3 × Component
private abbrev Plane := Space3 × Space3

private theorem coordinate_plane_integrable (c : Constants) (j : ℕ) {ρ μ : ℝ → ℝ}
    (hρ : Measurable ρ) (hμ : Measurable μ) (hρ₁ : ∀ x, |ρ x| ≤ 1) (hμ₁ : ∀ x, |μ x| ≤ 1)
    (s : Fin 3 → ℝ) (hs : ∀ i, 0 < s i) (a : Spins 3) :
    Integrable (fun p : Plane => responseCalibrationAnnularCubic c j ρ μ s (planeTriple p) a)
      volume := by
  let A := Metric.closedBall (0 : Space3) (2 * s 0) ×ˢ Metric.closedBall (0 : Space3) (2 * s 1)
  let L := min (s 0) (s 1)
  let H := max (2 * s 0) (max (2 * s 1) (s 2))
  have hLH : 0 < L := lt_min (hs 0) (hs 1)
  have h₂ : s 2 ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  have h₀ : 2 * s 0 ≤ H := le_max_left _ _
  have h₁ : 2 * s 1 ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨B, hB, hPoint⟩ := responseCalibration_plane_cubic_small_leg c hLH ((hs 2).le.trans h₂)
  have hFinite : (volume : Measure Plane) A < ⊤ := by
    change ((volume : Measure Space3).prod volume) A < ⊤
    dsimp only [A]
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_closedBall_lt_top measure_closedBall_lt_top
  have hMeas : Measurable planeTriple := measurable_pi_iff.mpr fun i =>
    (plane_leg_quasiMeasurePreserving i).measurable
  apply coordinate_integrable_boundedSupport (measurableSet_closedBall.prod measurableSet_closedBall)
    hFinite ((responseCalibrationAnnularCubic_measurable c j hρ hμ s a).comp hMeas)
    (C := B / s 2)
  · intro p
    change ‖responseCalibrationAnnularCubic c j ρ μ s (planeTriple p) a‖ ≤ _
    by_cases hp : planeTriple p ∈ responseCalibrationAnnulusAssignment s
    · rw [responseCalibrationAnnularCubic, indicator_of_mem hp]
      exact hPoint j ρ μ hρ₁ hμ₁ (hs 2) h₂ _ a
        ⟨(min_le_left _ _).trans (hp 0).1, (hp 0).2.le.trans h₀⟩
        ⟨(min_le_right _ _).trans (hp 1).1, (hp 1).2.le.trans h₁⟩ ⟨(hp 2).1, (hp 2).2.le⟩
    · rw [responseCalibrationAnnularCubic, indicator_of_notMem hp, norm_zero]
      exact div_nonneg hB (hs 2).le
  · intro p hp
    change responseCalibrationAnnularCubic c j ρ μ s (planeTriple p) a = 0
    unfold responseCalibrationAnnularCubic
    apply indicator_of_notMem
    intro hk
    exact hp ⟨mem_closedBall_zero_iff.mpr (hk 0).2.le, mem_closedBall_zero_iff.mpr (hk 1).2.le⟩

private def coordinateBranchPhase (o : Bool) (a : Component) : ℂ :=
  responseCalibrationCommutingBranch o (fun _ _ => 1) 0 a

private def coordinateBranchPoint (o : Bool) (p : Space3) : Space3 :=
  if o then -p else p

private theorem coordinate_branch_apply (o : Bool) (f : Amp) (p : Space3) (a : Component) :
    responseCalibrationCommutingBranch o f p a = coordinateBranchPhase o a *
      (if o then conj (f (coordinateBranchPoint o p) a) else f (coordinateBranchPoint o p) a) := by
  cases o <;> by_cases ha : a = sc <;>
    simp [coordinateBranchPhase, coordinateBranchPoint, responseCalibrationCommutingBranch,
      realMate, rotateScalar, signAmp, undoScalar, ha, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem coordinate_branchPoint_preserving (o : Bool) :
    MeasurePreserving (coordinateBranchPoint o) (volume : Measure Space3) volume := by
  cases o
  · exact MeasurePreserving.id _
  · exact Measure.measurePreserving_neg _

private theorem coordinate_branch_measurable {Y : IncidentMode → Amp}
    (o : Bool) (i : Fin 3) (a : Component)
    (h : AEStronglyMeasurable (fun z : IncidentMode × Space3 => Y z.1 z.2 a)
      (modeMeasure.prod volume)) :
    AEStronglyMeasurable (fun z : IncidentMode × Plane =>
      responseCalibrationCommutingBranch o (Y z.1) (planeTriple z.2 i) a)
      (modeMeasure.prod volume) := by
  have hQ := ((coordinate_branchPoint_preserving o).quasiMeasurePreserving.comp
    (plane_leg_quasiMeasurePreserving i))
  have h' := h.comp_quasiMeasurePreserving
    (QuasiMeasurePreserving.prodMap (Measure.QuasiMeasurePreserving.id modeMeasure) hQ)
  simp_rw [coordinate_branch_apply]
  cases o
  · exact h'.const_mul _
  · exact (Complex.continuous_conj.comp_aestronglyMeasurable h').const_mul _

private theorem coordinate_branch_bound {Y : IncidentMode → Amp} {G : IncidentMode → ℝ}
    (o : Bool) (a : Component) (h : ∀ z p, ‖Y z p a‖ ≤ G z) (z : IncidentMode) (p : Space3) :
    ‖responseCalibrationCommutingBranch o (Y z) p a‖ ≤ ‖coordinateBranchPhase o a‖ * G z := by
  rw [coordinate_branch_apply, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  cases o
  · exact h z _
  · simpa only [ite_true, Complex.norm_conj] using h z (coordinateBranchPoint true p)

private theorem coordinate_branch_integral {Y : IncidentMode → Amp} {D : Amp}
    (h : ∀ p a, D p a = ∫ z, Y z p a ∂modeMeasure) (o : Bool) (p : Space3) (a : Component) :
    (∫ z, responseCalibrationCommutingBranch o (Y z) p a ∂modeMeasure) =
      responseCalibrationCommutingBranch o D p a := by
  simp_rw [coordinate_branch_apply, integral_const_mul]
  cases o
  · simp only [Bool.false_eq_true, ite_false, h]
  · simp only [ite_true, integral_conj, h]

/-- Integrate the three weighted physical columns on their conserving plane.
The outgoing branches conjugate and reflect only through their original commuting branch. -/
theorem responseCalibration_coordinate_cubic
    (c : Constants) (j : ℕ) {ρ μ : ℝ → ℝ} (hρ : Measurable ρ) (hμ : Measurable μ)
    (hρ₁ : ∀ x, |ρ x| ≤ 1) (hμ₁ : ∀ x, |μ x| ≤ 1)
    {g : Space3 → ℝ} (hg : Measurable g) {r : ℝ} (hr : r ≠ 0)
    (s : Fin 3 → ℝ) (hs : ∀ i, 0 < s i) (out : Fin 3 → Bool)
    (mark : Fin 3 → Option Bool) (b : Space3) (f : Fin 3 → Amp) (hf : ∀ i, Amplitude (f i)) :
    let Y (i : Fin 3) := coordinateWeightedColumn c g r (s i) false (mark i) b (f i)
    let K (z : Fin 3 → IncidentMode) := responseCalibrationCubicValue c j ρ μ s
      (responseCalibrationCommutingBranch (out 0) (Y 0 (z 0)))
      (responseCalibrationCommutingBranch (out 1) (Y 1 (z 1)))
      (responseCalibrationCommutingBranch (out 2) (Y 2 (z 2)))
    let ν := Measure.pi (fun _ : Fin 3 => modeMeasure)
    let D (i : Fin 3) := responseCalibrationCommutingBranch (out i)
      (responseCalibrationDividedLeg c g (s i) r (mark i) false b (f i))
    Integrable K ν ∧ (∫ z, K z ∂ν) = responseCalibrationCubicValue c j ρ μ s (D 0) (D 1) (D 2) := by
  intro Y K ν D
  let A (a : Spins 3) (p : Plane) := responseCalibrationAnnularCubic c j ρ μ s (planeTriple p) a
  let F (a : Spins 3) (i : Fin 3) (z : IncidentMode × Plane) :=
    responseCalibrationCommutingBranch (out i) (Y i z.1) (planeTriple z.2 i) (a i)
  let G (a : Spins 3) (i : Fin 3) (z : IncidentMode) := ‖coordinateBranchPhase (out i) (a i)‖ *
    coordinateInputEnvelope c g r (s i) (mark i) (f i) z
  have hF (a : Spins 3) (i : Fin 3) : AEStronglyMeasurable (F a i) (modeMeasure.prod volume) :=
    coordinate_branch_measurable (out i) i (a i)
      (coordinate_weighted_measurable c hg r (s i) false (mark i) b (hf i) (a i))
  have hG (a : Spins 3) (i : Fin 3) : Integrable (G a i) modeMeasure :=
    (coordinate_envelope_integrable c g r (s i) (mark i) (hf i)).const_mul _
  have hFG (a : Spins 3) (i : Fin 3) (z : IncidentMode) (p : Plane) : ‖F a i (z,p)‖ ≤ G a i z :=
    coordinate_branch_bound (out i) (a i)
      (fun w q => coordinate_weighted_bound c g hr (hs i) false (mark i) b (f i) w q (a i)) z _
  have hSwap (a : Spins 3) := coordinateFubini (A a) (coordinate_plane_integrable c j hρ hμ hρ₁ hμ₁ s hs a)
    (F a) (hF a) (G a) (hG a) (hFG a)
  let T (a : Spins 3) (z : (Fin 3 → IncidentMode) × Plane) := A a z.2 * ∏ i, F a i (z.1 i,z.2)
  let U (a : Spins 3) (p : Plane) := A a p * ∏ i, ∫ z, F a i (z,p) ∂modeMeasure
  have hInt (a : Spins 3) : Integrable (T a) (ν.prod volume) := (hSwap a).1
  have hRep (i : Fin 3) (p : Plane) (a : Spins 3) :
      (∫ z, F a i (z,p) ∂modeMeasure) = D i (planeTriple p i) (a i) :=
    coordinate_branch_integral
      (coordinate_dividedLeg_modeIntegral c hg hr (hs i) false (mark i) b (hf i)) (out i) (planeTriple p i) (a i)
  have hK : K = fun z => ∑ a : Spins 3, ∫ p, T a (z,p) := by
    funext z
    change responseCalibrationCubicValue .. = _
    unfold responseCalibrationCubicValue
    refine Finset.sum_congr rfl fun a _ => integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [spinTriple, T, A, F, Fin.prod_univ_three]
    simp only [show planeTriple p 0 = p.1 from rfl, show planeTriple p 1 = p.2 from rfl,
      show planeTriple p 2 = -p.1 - p.2 from rfl, mul_assoc]
  refine ⟨(integrable_finsetSum _ fun a _ => (hInt a).integral_prod_left).congr
      (ae_of_all _ fun z => (congrFun hK z).symm), ?_⟩
  calc
    _ = ∑ a : Spins 3, ∫ z, ∫ p, T a (z,p) ∂volume ∂ν := by
      rw [hK, integral_finsetSum _ (fun a _ => (hInt a).integral_prod_left)]
    _ = ∑ a : Spins 3, ∫ p, U a p := Finset.sum_congr rfl fun a _ => (hSwap a).2.2
    _ = _ := by
      unfold responseCalibrationCubicValue
      refine Finset.sum_congr rfl fun a _ => integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [U, hRep, Fin.prod_univ_three, spinTriple, A]
      simp only [show planeTriple p 0 = p.1 from rfl, show planeTriple p 1 = p.2 from rfl,
        show planeTriple p 2 = -p.1 - p.2 from rfl, mul_assoc]

end QG.Scalar.Fields
