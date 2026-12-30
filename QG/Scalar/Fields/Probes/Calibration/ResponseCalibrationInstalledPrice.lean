import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationAnnularCap
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledNormalizer

/-! The scattering calibration gate pays the physical, width-independent dyadic sum on the
original shell. -/

noncomputable section

open scoped BigOperators Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Canonical.RadialDelay Canonical.CellRegion
open QG.Scalar.Scattering.ParticleCalibration

private theorem calibrationInstalled_step_abs (x : ℝ) : |Scattering.step x| ≤ 1 := by
  unfold Scattering.step
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

private theorem calibrationInstalled_active {c : Constants} {W : Windows} {start D : ℝ}
    {d n : ℕ} {k : Shell n} (h : gateValue c W start D d k ≠ 0) :
    responseCalibrationCappedSymbol Scattering.step (W.stage (r d)) D
      ((responseCalibrationReadings c (r d) (W.stage (r d))).value n k) ≠ 0 := by
  intro hz
  apply h
  exact Complex.ofReal_eq_zero.mp (by rw [responseCalibration_gateValue, hz, ite_self])

private theorem calibrationInstalled_floor_cap {c : Constants} {W : Windows} {start D : ℝ}
    {d n : ℕ} {k : Shell n} (hd : Late c W d) (h : gateValue c W start D d k ≠ 0) :
    let stage := W.stage (r d)
    let q := (responseCalibrationReadings c (r d) stage).value n k
    ((stage : ℝ)^128)⁻¹ < q.1 ∧ q.2.2 ≤ D^2 := by
  intro stage q
  have hj : 0 < stage := (by decide : 0 < 3).trans_le hd.stage
  have hAct := calibrationInstalled_active h
  change responseCalibrationCappedSymbol Scattering.step stage D q ≠ 0 at hAct
  by_cases hcap : q.2.2 ≤ D^2
  · refine ⟨?_, hcap⟩
    apply (responseCalibrationNormalizer_bound Scattering.step_zero calibrationInstalled_step_abs hj
      (q.1, q.2.1)).1
    intro hz
    exact hAct (by simp [responseCalibrationCappedSymbol, hcap, hz])
  · exact False.elim (hAct (ite_eq_right hcap))

private theorem calibrationInstalled_radius_le_energy {c : Constants} {W : Windows}
    {start D : ℝ} {d n : ℕ} {k : Shell n} (hd : Late c W d)
    (h : gateValue c W start D d k ≠ 0) :
    r d ≤ (W.stage (r d) : ℝ)^128 * (freeTotal c.hbar k).1 := by
  let stage := W.stage (r d)
  have hj : 0 < stage := (by decide : 0 < 3).trans_le hd.stage
  have hr : 0 < r d := by unfold r; positivity
  have hR := responseCalibration_activeCount_bounds c hr hj Scattering.step_zero
    calibrationInstalled_step_abs D n k (calibrationInstalled_active h)
  have hE :
      (∑ i : Fin n, if r d • k i ∈ responseCalibrationRetainedBand stage then c.hbar * ‖k i‖ else 0) ≤
        (freeTotal c.hbar k).1 := by
    simp only [freeTotal, Prod.fst_sum, Prod.smul_fst, smul_eq_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    split
    · exact le_rfl
    · exact mul_nonneg c.quantum.le (norm_nonneg _)
  have hs : 0 < (stage : ℝ)^128 := pow_pos (by exact_mod_cast hj) _
  exact (le_of_lt (by
    have hrE := hR.2.1.trans_le hE
    rw [← div_eq_inv_mul] at hrE
    exact (div_lt_iff₀ hs).mp hrE)).trans_eq (mul_comm _ _)

/-- Sum the normalized main term and the stage error over any finite
collection of active physical dyads. The actual installed gate supplies
both the count floor and the square cap on this same momentum list. -/
theorem responseCalibration_installed_mainErrorSum (c : Constants) (W : Windows)
    (start D : ℝ) (hD : 0 ≤ D) (T : Finset ℤ) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Finset ℕ) (U : ℕ → Finset ℤ) (n : ℕ) (k : Shell n),
      let stage (d : ℕ) := W.stage (r d)
      let B (d : ℕ) := responseCalibrationRetainedRings (stage d)
      let x (d : ℕ) (e : ℤ) := responseCalibrationAnnularAmplitude k ((2 : ℝ)^e) d
      let a (d : ℕ) := Real.sqrt (∑ e ∈ B d, calibrationAnnulusWeight e * x d e ^ 2)
      let c₂ (d : ℕ) := ∑ e ∈ B d, (2 : ℝ)^e * calibrationAnnulusWeight e * x d e ^ 2
      let X (d : ℕ) := ∑ e ∈ T, x d e
      let Y (d : ℕ) := ∑ e ∈ U d, Real.sqrt ((2 : ℝ)^e) * x d e
      (∀ d ∈ A, Late c W d) → (∀ d ∈ A, gateValue c W start D d k ≠ 0) →
      (∀ d ∈ A, T ⊆ B d) → (∀ d ∈ A, U d ⊆ B d) →
      (∀ d ∈ A, ∀ e ∈ U d, (2 : ℝ)^e ≤ K) →
      (∑ d ∈ A, r d * ((1 + c₂ d / a d^2) * X d^2 * Y d +
        Real.exp (-(stage d : ℝ)))) ≤ C * (freeTotal c.hbar k).1 := by
  obtain ⟨C₁, hC₁, hMain⟩ :=
    responseCalibration_mainStageEnergySum c T hK (div_nonneg hD c.quantum.le)
  obtain ⟨C₂, hC₂, hError⟩ := responseCalibration_activeErrorSum
  refine ⟨C₁ / c.hbar + C₂, add_nonneg (div_nonneg hC₁ c.quantum.le) hC₂, ?_⟩
  intro A U n k stage B x a c₂ X Y hLate hAct hT hU hUpper
  have hSq (d : ℕ) (hd : d ∈ A) (e : ℤ) (he : e ∈ B d) :
      Real.sqrt ((2 : ℝ)^e) * x d e ≤ D / c.hbar := by
    change e ∈ Finset.Ico (-(responseCalibrationWidth (stage d) : ℤ))
      (responseCalibrationWidth (stage d) : ℤ) at he
    obtain ⟨h₀, h₁⟩ := Finset.mem_Ico.mp he
    exact responseCalibration_cappedAnnulusAmplitude_le c d (stage d) n k hD (by positivity)
      (responseCalibration_physicalAnnulus_subset_retained h₀ h₁)
      (calibrationInstalled_floor_cap (hLate d hd) (hAct d hd)).2
  have ha (d : ℕ) (hd : d ∈ A) : 0 < a d := by
    apply Real.sqrt_pos.2
    change 0 < ∑ e ∈ responseCalibrationRetainedRings (stage d),
      calibrationAnnulusWeight e * responseCalibrationAnnularAmplitude k ((2 : ℝ)^e) d ^ 2
    rw [← responseCalibration_countMass_eq_rings d (stage d) n k]
    have hq := (calibrationInstalled_floor_cap (hLate d hd) (hAct d hd)).1
    have hq₀ := (responseCalibration_Q₀_countMass_bounds c (r d) (stage d) n k).2
    have hpos : 0 < 2 * c.hbar := mul_pos (by norm_num) c.quantum
    have hj : 0 < stage d := (by decide : 0 < 3).trans_le (hLate d hd).stage
    have hfloor : 0 < ((stage d : ℝ)^128)⁻¹ :=
      inv_pos.mpr (pow_pos (by exact_mod_cast hj) _)
    exact (mul_pos_iff_of_pos_left hpos).mp (hfloor.trans (hq.trans_le hq₀))
  have hE : 0 ≤ (freeTotal c.hbar k).1 := by
    simp only [freeTotal, Prod.fst_sum, Prod.smul_fst, smul_eq_mul]
    exact Finset.sum_nonneg fun i _ => mul_nonneg c.quantum.le (norm_nonneg _)
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  calc
    _ ≤ C₁ * ((freeTotal c.hbar k).1 / c.hbar) + C₂ * (freeTotal c.hbar k).1 :=
      add_le_add (hMain A B U n k hT hU hUpper hSq ha)
        (hError A stage hE (fun d hd => calibrationInstalled_radius_le_energy (hLate d hd) (hAct d hd)))
    _ = _ := by ring

end QG.Scalar.Fields
