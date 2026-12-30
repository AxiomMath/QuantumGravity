import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledPrice

/-! Keep the squared literal scattering gate in the diagonal main and error budget. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Canonical.RadialDelay Canonical.CellRegion
open QG.Scalar.Scattering.ParticleCalibration
open private calibrationInstalled_step_abs calibrationInstalled_floor_cap
  from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledPrice

/-- The two normalizers on the same diagonal shell pay the square of the
weighted annular count mass. The protected projections and square cap
are the original factors of the installed gate. -/
theorem responseCalibration_gate_countMass_le (c : Constants) (W : Windows) (start D : ℝ)
    (d n : ℕ) (k : Shell n) (hl : Late c W d) :
    |gateValue c W start D d k| * responseCalibrationCountMass (r d) (W.stage (r d)) k ≤
      c.hbar⁻¹ := by
  let j := W.stage (r d)
  let a := responseCalibrationCountMass (r d) j k
  let q := qBand c d j k
  have ha : 0 ≤ a := by
    unfold a responseCalibrationCountMass
    exact Finset.sum_nonneg fun i _ => by
      split
      · exact div_nonneg (le_min zero_le_one (by unfold responseCalibrationDyadicRadius; positivity)) (sq_nonneg _)
      · exact le_rfl
  by_cases hg : gateValue c W start D d k = 0
  · rw [hg, abs_zero, zero_mul]
    exact inv_nonneg.mpr c.quantum.le
  have hj : 0 < j := by
    change 0 < W.stage ((2 : ℝ)^d)
    exact (by decide : 0 < 3).trans_le hl.stage
  have hq : 0 < q := by
    have h := (calibrationInstalled_floor_cap hl hg).1
    rw [responseCalibrationReadings_eq] at h
    exact (inv_pos.mpr (pow_pos (by exact_mod_cast hj) _)).trans h
  have hm := (responseCalibration_Q₀_countMass_bounds c (r d) j n k).1
  rw [responseCalibrationReadings_eq] at hm
  change c.hbar * a ≤ q at hm
  have hGate : |gateValue c W start D d k| ≤ q⁻¹ := by
    unfold gateValue
    dsimp only
    split
    · change |normalizer j q (qGlobal c d k)| ≤ q⁻¹
      unfold normalizer beta
      simp only [abs_mul, abs_inv, abs_of_pos hq]
      calc
        _ ≤ q⁻¹ * (1*1) * (1*1) := by gcongr <;> exact calibrationInstalled_step_abs _
        _ = _ := by ring
    · rw [abs_zero]
      exact inv_nonneg.mpr hq.le
  refine (mul_le_mul_of_nonneg_right hGate ha).trans ?_
  rw [← one_div c.hbar]
  apply (le_div_iff₀ c.quantum).2
  calc
    q⁻¹ * a * c.hbar = q⁻¹ * (c.hbar * a) := by ring
    _ ≤ q⁻¹ * q := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hq.le)
    _ = 1 := inv_mul_cancel₀ hq.ne'

/-- The diagonal main bracket before paying the squared divided gate.
The stage error has already paid the normalizer, and is present only
where the original gate is active. -/
def responseCalibrationInstalledAnnularPrice (c : Constants) (W : Windows) (start D : ℝ)
    (T U : Finset ℤ) (d : ℕ) {n : ℕ} (k : Shell n) : ℝ :=
  let j := W.stage (r d)
  let x (e : ℤ) := responseCalibrationAnnularAmplitude k ((2 : ℝ)^e) d
  let a := ∑ e ∈ responseCalibrationRetainedRings j, calibrationAnnulusWeight e * x e ^ 2
  let c₂ := ∑ e ∈ responseCalibrationRetainedRings j, (2 : ℝ)^e * calibrationAnnulusWeight e * x e ^ 2
  let X := ∑ e ∈ T, x e
  let Y := ∑ e ∈ U, Real.sqrt ((2 : ℝ)^e) * x e
  let g := gateValue c W start D d k
  if g ≠ 0 then r d * (g^2 * (a^2 + 2 * a * c₂) * X^2 * Y + Real.exp (-(j : ℝ))) else 0

theorem responseCalibration_annularAmplitude_nonnegative {n : ℕ} (k : Shell n) (a : ℝ) (d : ℕ) :
    0 ≤ responseCalibrationAnnularAmplitude k a d := by
  unfold responseCalibrationAnnularAmplitude
  exact div_nonneg (Real.sqrt_nonneg _) (by unfold r; positivity)

theorem responseCalibration_installedAnnularPrice_nonnegative (c : Constants) (W : Windows)
    (start D : ℝ) (T U : Finset ℤ) (d : ℕ) {n : ℕ} (k : Shell n) :
    0 ≤ responseCalibrationInstalledAnnularPrice c W start D T U d k := by
  unfold responseCalibrationInstalledAnnularPrice
  dsimp only
  split
  · have hr : 0 ≤ r d := by unfold r; positivity
    have hw (e : ℤ) : 0 ≤ calibrationAnnulusWeight e := by unfold calibrationAnnulusWeight; positivity
    have ha : 0 ≤ ∑ e ∈ responseCalibrationRetainedRings (W.stage (r d)),
        calibrationAnnulusWeight e * responseCalibrationAnnularAmplitude k ((2 : ℝ)^e) d ^ 2 :=
      Finset.sum_nonneg fun e _ => mul_nonneg (hw e) (sq_nonneg _)
    have hc₂ : 0 ≤ ∑ e ∈ responseCalibrationRetainedRings (W.stage (r d)),
        (2 : ℝ)^e * calibrationAnnulusWeight e * responseCalibrationAnnularAmplitude k ((2 : ℝ)^e) d ^ 2 :=
      Finset.sum_nonneg fun e _ => mul_nonneg (mul_nonneg (by positivity) (hw e)) (sq_nonneg _)
    have hY : 0 ≤ ∑ e ∈ U, Real.sqrt ((2 : ℝ)^e) * responseCalibrationAnnularAmplitude k ((2 : ℝ)^e) d :=
      Finset.sum_nonneg fun e _ =>
        mul_nonneg (Real.sqrt_nonneg _) (responseCalibration_annularAmplitude_nonnegative k _ d)
    exact mul_nonneg hr (add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
        (add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) ha) hc₂)))
        (sq_nonneg _)) hY) (Real.exp_nonneg _))
  · exact le_rfl

set_option maxHeartbeats 500000 in
/-- The literal squared-gate budget sums to the original free energy.
The constant depends on the gate's square cap; there is no incident
energy cutoff in the bound. -/
theorem responseCalibration_installedAnnularPrice_sum (c : Constants) (W : Windows)
    (start D : ℝ) (hD : 0 ≤ D) (T : Finset ℤ) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Finset ℕ) (U : ℕ → Finset ℤ) (n : ℕ) (k : Shell n),
      (∀ d ∈ A, Late c W d) →
      (∀ d ∈ A, gateValue c W start D d k ≠ 0 → T ⊆ responseCalibrationRetainedRings (W.stage (r d))) →
      (∀ d ∈ A, gateValue c W start D d k ≠ 0 → U d ⊆ responseCalibrationRetainedRings (W.stage (r d))) →
      (∀ d ∈ A, ∀ e ∈ U d, (2 : ℝ)^e ≤ K) →
      (∑ d ∈ A, responseCalibrationInstalledAnnularPrice c W start D T (U d) d k) ≤
        C * (freeTotal c.hbar k).1 := by
  obtain ⟨C, hC, hSum⟩ := responseCalibration_installed_mainErrorSum c W start D hD T hK
  let J := 1 + 2 * (c.hbar⁻¹)^2
  have hJ : 0 ≤ J := by unfold J; positivity
  refine ⟨J*C, mul_nonneg hJ hC, ?_⟩
  intro A U n k hLate hT hU hK'
  let B := A.filter (fun d => gateValue c W start D d k ≠ 0)
  let j (d : ℕ) := W.stage (r d)
  let x (d : ℕ) (e : ℤ) := responseCalibrationAnnularAmplitude k ((2 : ℝ)^e) d
  let a (d : ℕ) := ∑ e ∈ responseCalibrationRetainedRings (j d), calibrationAnnulusWeight e * x d e ^ 2
  let c₂ (d : ℕ) := ∑ e ∈ responseCalibrationRetainedRings (j d),
    (2 : ℝ)^e * calibrationAnnulusWeight e * x d e ^ 2
  let X (d : ℕ) := ∑ e ∈ T, x d e
  let Y (d : ℕ) := ∑ e ∈ U d, Real.sqrt ((2 : ℝ)^e) * x d e
  let P (d : ℕ) := r d * ((1 + c₂ d / (Real.sqrt (a d))^2) * X d ^ 2 * Y d +
    Real.exp (-(j d : ℝ)))
  have h := hSum B U n k (fun d hd => hLate d (Finset.mem_filter.mp hd).1)
    (fun d hd => (Finset.mem_filter.mp hd).2)
    (fun d hd => hT d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2)
    (fun d hd => hU d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2)
    (fun d hd => hK' d (Finset.mem_filter.mp hd).1)
  have hPrice : (∑ d ∈ A, responseCalibrationInstalledAnnularPrice c W start D T (U d) d k) =
      ∑ d ∈ B, responseCalibrationInstalledAnnularPrice c W start D T (U d) d k := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hg : gateValue c W start D d k = 0
    · simp [responseCalibrationInstalledAnnularPrice, hg]
    · simp [hg]
  rw [hPrice]
  refine (Finset.sum_le_sum (g := fun d => J * P d) ?_).trans ?_
  · intro d hd
    let g := gateValue c W start D d k
    have hd' := Finset.mem_filter.mp hd
    have hg : g ≠ 0 := hd'.2
    have hr : 0 ≤ r d := by unfold r; positivity
    have hq := (calibrationInstalled_floor_cap (hLate d hd'.1) hg).1
    have hq' := (responseCalibration_Q₀_countMass_bounds c (r d) (j d) n k).2
    have hM : responseCalibrationCountMass (r d) (j d) k = a d :=
      responseCalibration_countMass_eq_rings d (j d) n k
    rw [hM] at hq'
    have hbar : 0 < 2 * c.hbar := mul_pos (by norm_num) c.quantum
    have hj : 0 < j d := by
      change 0 < W.stage ((2 : ℝ)^d)
      exact (by decide : 0 < 3).trans_le (hLate d hd'.1).stage
    have hfloor : 0 < ((j d : ℝ)^128)⁻¹ := inv_pos.mpr (pow_pos (by exact_mod_cast hj) _)
    have ha : 0 < a d := (mul_pos_iff_of_pos_left hbar).mp (hfloor.trans (hq.trans_le hq'))
    have hw (e : ℤ) : 0 ≤ calibrationAnnulusWeight e := by unfold calibrationAnnulusWeight; positivity
    have hc₂ : 0 ≤ c₂ d := Finset.sum_nonneg fun e _ =>
      mul_nonneg (mul_nonneg (by positivity) (hw e)) (sq_nonneg _)
    have hY : 0 ≤ Y d := Finset.sum_nonneg fun e _ =>
      mul_nonneg (Real.sqrt_nonneg _) (responseCalibration_annularAmplitude_nonnegative k _ d)
    have hgMass := responseCalibration_gate_countMass_le c W start D d n k (hLate d hd'.1)
    rw [hM] at hgMass
    have hgSq : g^2 * (a d)^2 ≤ (c.hbar⁻¹)^2 := by
      simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (mul_nonneg (abs_nonneg g) ha.le) hgMass 2
    have hFactor : g^2 * ((a d)^2 + 2*a d*c₂ d) =
        (g^2*(a d)^2) * (1+2*c₂ d/a d) := by
      field_simp [ha.ne']
    have hMain : g^2 * ((a d)^2 + 2*a d*c₂ d) ≤ J * (1+c₂ d/a d) := by
      rw [hFactor]
      refine (mul_le_mul_of_nonneg_right hgSq (by positivity)).trans ?_
      rw [show 2*c₂ d/a d = 2*(c₂ d/a d) by ring]
      unfold J
      nlinarith only [sq_nonneg c.hbar⁻¹, div_nonneg hc₂ ha.le]
    have hErr : Real.exp (-(j d : ℝ)) ≤ J * Real.exp (-(j d : ℝ)) :=
      le_mul_of_one_le_left (Real.exp_pos _).le (by unfold J; nlinarith [sq_nonneg c.hbar⁻¹])
    have hb := add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hMain (sq_nonneg (X d))) hY) hErr
    rw [responseCalibrationInstalledAnnularPrice]
    change (if g ≠ 0 then r d * (g^2 * ((a d)^2 + 2*a d*c₂ d) * X d^2 * Y d +
      Real.exp (-(j d : ℝ))) else 0) ≤ J * P d
    rw [ite_eq_left hg]
    simp only [P, Real.sq_sqrt ha.le]
    exact (mul_le_mul_of_nonneg_left hb hr).trans_eq (by ring)
  · rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left h hJ).trans_eq (mul_assoc J C _).symm

end QG.Scalar.Fields
