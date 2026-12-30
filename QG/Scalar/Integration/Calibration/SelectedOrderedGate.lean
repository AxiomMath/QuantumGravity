import QG.Scalar.Fields.Transfers.MovingGateExpansion
import QG.Scalar.Integration.Calibration.CalibrationNativeAction

/-! The ordered ordinary mass gate on the selected physical dyads. -/

noncomputable section

open Set

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Boson Recognition Canonical.BH Fields QG.Spectral
open private gateProfile gateAngle dyadicRadius_pos from QG.Scalar.Integration.Operations.DyadicSquareGates
open private scheduleGateAngle from QG.Scalar.Fields.Transfers.MovingDyadicGate
open private intervalStep from QG.Scalar.Fields.Occupation.NumberRow

theorem selectedGate_eq_normalized (s : Schedule) {j : ℕ} (hj : s.floor ≤ j) :
    (withDyadicGates s).χ j = fun t => normalizedScheduleGate (t / r j) := by
  have hAngle (t : ℝ) : gateAngle t = scheduleGateAngle (2 * t) := by
    unfold gateAngle scheduleGateAngle intervalStep
    rw [show ((2 * t - 1) / (2 - 1) : ℝ) = 2 * t - 1 by ring]
  funext t
  change dyadicGate s.floor j t = _
  rw [dyadicGate, ite_eq_left hj]
  unfold gateProfile normalizedScheduleGate
  rw [hAngle, hAngle, show 2 * (t / r j / 2) = t / r j by ring]

/-- The graph expansion parameter has a uniform bound on the original
active rows when the reference energy stays above the prescribed floor. -/
theorem selectedGate_beta_le (c : Constants) (s : Schedule) {R u e E : ℝ}
    (hR : 0 < R) (he : 0 < e) (hu : u ∈ Icc e E)
    {j : ℕ} (hj : (withDyadicGates s).χ j (R * u) ≠ 0) :
    |length c R / (c.mass * r j)| ≤ (c.length / c.mass) * (2 / e) := by
  have hMass : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hLength : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have h := (calibrationGate_active_bounds (withDyadicGates s) hR he hu hj).2.2
  rw [show length c R / (c.mass * r j) = (c.length / c.mass) * (R / r j) by
    unfold length
    rw [mul_comm R c.length, mul_div_mul_comm]]
  rw [abs_of_nonneg (mul_nonneg (div_nonneg hLength.le hMass.le)
    (div_nonneg hR.le (dyadicRadius_pos j).le))]
  exact mul_le_mul_of_nonneg_left h (div_nonneg hLength.le hMass.le)


set_option maxHeartbeats 1800000 in
/-- The ordered free-energy gate on active rows of the paid schedule
has a common cubic budget for a fixed normalized coherent label. All
orders use the same free and Stone columns on the original moving energy domain. -/
theorem selectedOrderedGate_expansion_allOrders {c : Constants} (x : Realized c)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (s : Schedule) {f : Amp}
    (hf : ∀ (p : ℕ) (j : Option ℕ), Amplitude
      (weightAmp (fun k => (c.hbar * ‖k‖)^p * (j.elim (fun _ => 1) labelWeight) k) f))
    {e E : ℝ} (he : 0 < e)
    (hCentre : c.length * (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖) f)).re / c.mass ∈ Icc e E) :
    let E₀ := (S.fock c.hbar).energy
    ∃ (X : Spectrum x.H) (A B : Module.End ℂ (movingEnergyCore E₀)),
      Stone X (fun t => S.displacement (t • (Complex.I • weightAmp (fun k => c.hbar * ‖k‖) f))) ∧
      (∀ w, Graph E₀.operator w.1 (A w).1) ∧
      (∀ w, Graph X.operator w.1 (B w).1) ∧
      ∀ m : ℕ, ∃ P C : ℝ, 0 ≤ P ∧ 0 ≤ C ∧
      ∀ {R : ℝ}, 0 < R → 1 ≤ length c R → ∀ j,
        (withDyadicGates s).χ j (R * (c.length *
          (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖) f)).re / c.mass)) ≠ 0 →
        let L := length c R
        let V := x.F.scaling L
        let D := S.displacement (L • f)
        let ε := L⁻¹
        let β := L / (c.mass * r j)
        let t₀ := β * (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖) f)).re
        let α₀ : ℂ := normalizedScheduleGate t₀
        let α₁ : ℂ := (deriv normalizedScheduleGate t₀ : ℝ)
        let α₂ : ℂ := (iteratedDeriv 2 normalizedScheduleGate t₀ / 2 : ℝ)
        ∃ T : Module.End ℂ (movingEnergyCore E₀),
          (∀ w, (T w).1 = D.symm (V.symm (freeWindow x ((withDyadicGates s).χ j) (V (D w.1))))) ∧
          movingCoreBound T m m P ∧
          movingCoreBound
            (T - (α₀ • 1 + (ε : ℂ) • (((β : ℂ)*α₁) • B) +
              (ε : ℂ)^2 • (((β : ℂ)*α₁) • A + ((β : ℂ)^2*α₂) • (B*B))))
            m (m+3) (C * ε^3) := by
  intro E₀
  let ω (k : Space3) := c.hbar * ‖k‖
  let g := Complex.I • weightAmp ω f
  have hω : Amplitude (weightAmp ω f) := by simpa [ω] using hf 1 none
  have hg : Amplitude g := amplitude_smul _ hω
  have hg' (q : ℕ) : Amplitude (weightAmp (labelWeight (q+1)) g) := by
    have hEq : weightAmp (labelWeight (q+1)) g =
        Complex.I • weightAmp (fun k => ω k * labelWeight (q+1) k) f := by
      funext k i
      simp only [g, weightAmp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
    rw [hEq]
    exact amplitude_smul _ (by simpa [ω] using hf 1 (some (q+1)))
  obtain ⟨A, hA, hAc⟩ := movingCore_free S c.quantum
  obtain ⟨X, B, b, hX, hB, hb, hBc⟩ := movingCore_ordinaryStone S c.quantum hg hg'
  refine ⟨X, A, B, hX, hA, hB, fun m => ?_⟩
  let b₀ := max (b m) (b (m+1))
  have hb₀ : 0 ≤ b₀ := (hb m).trans (le_max_left _ _)
  obtain ⟨P, C, hP, hC, hExp⟩ := movingCore_scheduled_gate_expansion S hF (withDyadicGates s)
    m hf normalizedScheduleGate_smooth normalizedScheduleGate_compact hX A B hA hB
    (by norm_num : (0 : ℝ) ≤ 2) hb₀ (hAc m) (hAc (m+1))
    (movingCoreBound_mono (le_max_left _ _) (hBc m))
    (movingCoreBound_mono (le_max_right _ _) (hBc (m+1)))
  obtain ⟨Z, hZ, hDeriv⟩ := normalizedScheduleGate_compact.exists_bound_iteratedFDeriv
    normalizedScheduleGate_smooth 2
  let H := (c.length / c.mass) * (2 / e)
  have hH : 0 ≤ H := by
    dsimp only [H]
    exact mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (div_nonneg (by norm_num) he.le)
  let C₀ := C * (1 + H) ^ (2*m) * H^3 + (Z/2) * (H^2 * (b₀*2+2*b₀+2*2))
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  refine ⟨P * (1+H)^(2*m), C₀, by positivity, hC₀, ?_⟩
  intro R hR hL j hj L V D ε β t₀ α₀ α₁ α₂
  have hFloor : s.floor ≤ j := by
    by_contra hn
    exact hj (by simp [withDyadicGates, dyadicGate, hn])
  obtain ⟨T, hT, hBound, hErr⟩ := hExp L hL j (selectedGate_eq_normalized s hFloor)
  have hβ : |β| ≤ H := selectedGate_beta_le c s hR he hCentre hj
  have hα : ‖α₂‖ ≤ Z/2 := by
    dsimp only [α₂]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    simpa only [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hDeriv 2 le_rfl t₀
  refine ⟨T, hT, movingCoreBound_mono ?_ hBound, movingCoreBound_mono ?_ hErr⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl hβ) _) hP
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    dsimp only [C₀]
    gcongr

set_option maxHeartbeats 1800000 in
/-- The common gate expansion specialized to a single shifted graph order. -/
theorem selectedOrderedGate_expansion {c : Constants} (x : Realized c)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (s : Schedule) (m : ℕ) {f : Amp}
    (hf : ∀ (p : ℕ) (j : Option ℕ), Amplitude
      (weightAmp (fun k => (c.hbar * ‖k‖)^p * (j.elim (fun _ => 1) labelWeight) k) f))
    {e E : ℝ} (he : 0 < e)
    (hCentre : c.length * (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖) f)).re / c.mass ∈ Icc e E) :
    let E₀ := (S.fock c.hbar).energy
    ∃ (X : Spectrum x.H) (A B : Module.End ℂ (movingEnergyCore E₀)) (P C : ℝ),
      Stone X (fun t => S.displacement (t • (Complex.I • weightAmp (fun k => c.hbar * ‖k‖) f))) ∧
      (∀ w, Graph E₀.operator w.1 (A w).1) ∧
      (∀ w, Graph X.operator w.1 (B w).1) ∧ 0 ≤ P ∧ 0 ≤ C ∧
      ∀ {R : ℝ}, 0 < R → 1 ≤ length c R → ∀ j,
        (withDyadicGates s).χ j (R * (c.length *
          (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖) f)).re / c.mass)) ≠ 0 →
        let L := length c R
        let V := x.F.scaling L
        let D := S.displacement (L • f)
        let ε := L⁻¹
        let β := L / (c.mass * r j)
        let t₀ := β * (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖) f)).re
        let α₀ : ℂ := normalizedScheduleGate t₀
        let α₁ : ℂ := (deriv normalizedScheduleGate t₀ : ℝ)
        let α₂ : ℂ := (iteratedDeriv 2 normalizedScheduleGate t₀ / 2 : ℝ)
        ∃ T : Module.End ℂ (movingEnergyCore E₀),
          (∀ w, (T w).1 = D.symm (V.symm (freeWindow x ((withDyadicGates s).χ j) (V (D w.1))))) ∧
          movingCoreBound T m m P ∧
          movingCoreBound
            (T - (α₀ • 1 + (ε : ℂ) • (((β : ℂ)*α₁) • B) +
              (ε : ℂ)^2 • (((β : ℂ)*α₁) • A + ((β : ℂ)^2*α₂) • (B*B))))
            m (m+3) (C * ε^3) := by
  obtain ⟨X, A, B, hX, hA, hB, hOrder⟩ :=
    selectedOrderedGate_expansion_allOrders x S hF s hf he hCentre
  obtain ⟨P, C, hP, hC, hBound⟩ := hOrder m
  exact ⟨X, A, B, P, C, hX, hA, hB, hP, hC, hBound⟩

end QG.Scalar.Integration
