import QG.Scalar.Dynamics.Radiation.Shifts.ShiftRows
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellReturn

/-! Ordinary energy and retained prices for the propagated large rows. -/

noncomputable section

open Filter Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open private leakage_project from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftLeakage

namespace ShiftRows

private theorem shell_control {c : Constants} (R : ShiftRows c) {D H η θ : ℝ}
    (hD : R.C ≤ D) (hη : 0 ≤ η) (hηθ : η < θ/10) (hθ : 0 < θ) (hθ' : θ < 1/10000) :
    ∃ K ≥ (1 : ℝ), ∃ d₀ ≥ (1 : ℝ), ∀ (v z : completedHilbert.E) (i : ResponseRetainedRow),
      let d : ℝ := 2^i.2.2
      d₀ ≤ d → R.col v i ≠ 0 → ShiftShellColumn c D R.C d η θ z →
      ShiftOuterTT c H (R.col v i) z →
      ShiftCap c (K*d^(1+η)) z ∧
        ∀ j, R.col z j ≠ 0 →
          (r j.2.1)^(5/3 : ℝ) ≤ K*d^(1+η) ∨ r j.2.1 ≤ K*r i.2.1 := by
  obtain ⟨K, hK, d₀, hd₀, hReturn⟩ := sharp_shift_shell_return c (H := H) R.hC hD hη hηθ hθ hθ'
  obtain ⟨s, hs⟩ := eventually_atTop.mp (sharp_shift_shell_guards c (R.hC.trans hD)
    R.hC hη hηθ hθ hθ')
  obtain ⟨B, _, hPrice⟩ := sharp_shift_rows_price c R.hC R.hR
  let K' := max (c.mass*(2*D)) (max (R.C*K) (R.C^4))
  have hK' : 1 ≤ K' := (one_le_pow₀ R.hC).trans ((le_max_right ..).trans (le_max_right ..))
  refine ⟨K', hK', max d₀ s, hd₀.trans (le_max_left ..), ?_⟩
  intro v z i d hd hi hz hTT
  have hd' : d₀ ≤ d := (le_max_left ..).trans hd
  have hd₀' : 0 ≤ d := zero_le_one.trans (hd₀.trans hd')
  refine ⟨?_, ?_⟩
  · have hEq := (hs d ((le_max_right ..).trans hd) z hz).2
    have hSub : Icc (c.mass*d^(1-η)/D) (c.mass*(2*D)*d^(1+η)) ⊆ Iic (K'*d^(1+η)) :=
      fun _ hx => hx.2.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg hd₀' _))
    unfold ShiftCap
    simpa only [hEq] using leakage_project (base c).F.energy measurableSet_Icc measurableSet_Iic hSub z
  · intro j hj
    obtain ⟨⟨_, hu⟩, hType, hCarry⟩ :=
      hReturn R.R₀ R.hR R.patch R.top R.order v z i j hd' hi hz hTT hj
    by_cases hjType : j.1 = 2
    · exact Or.inr ((hCarry (hType.mpr hjType)).2.trans
        (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..))
          (by unfold r; positivity)))
    · exact Or.inl (calc
        (r j.2.1)^(5/3 : ℝ) ≤ R.C*(2 : ℝ)^j.2.2 := (hPrice R.patch R.top R.order z j hj).2.2.1 hjType
        _ ≤ R.C*(K*d^(1+η)) := mul_le_mul_of_nonneg_left hu (zero_le_one.trans R.hC)
        _ = (R.C*K)*d^(1+η) := (mul_assoc ..).symm
        _ ≤ K'*d^(1+η) := mul_le_mul_of_nonneg_right
          ((le_max_left ..).trans (le_max_right ..)) (Real.rpow_nonneg hd₀' _))

/-- Absorb the shell widening into the common price for ordinary energy and
all nonzero retained projections. -/
theorem control {c : Constants} (R : ShiftRows c) {D H ρ θ ε : ℝ} (hD : R.C ≤ D)
    (hρ : 0 < ρ) (hρθ : ρ < θ/10) (hθ : 0 < θ) (hθ' : θ < 1/10000) (hε : 8*ρ < ε) :
    ∃ d₀ ≥ (1 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ {T A : ℝ}, 1 ≤ T → 1 ≤ A →
      ∀ (v z : completedHilbert.E) (i : ResponseRetainedRow),
        let d : ℝ := 2^i.2.2
        d₀ ≤ d → R.col v i ≠ 0 → r i.2.1 ≤ A →
        ShiftShellColumn c D R.C d (if d ≤ L^8 then ρ else 0) θ z →
        ShiftOuterTT c H (R.col v i) z →
        ShiftCap c (((L*T)^ε*A)^(5/3 : ℝ)) z ∧ R.Priced ((L*T)^ε*A) z := by
  obtain ⟨Kρ, hKρ, dρ, hdρ, hControlρ⟩ := R.shell_control (H := H) hD hρ.le hρθ hθ hθ'
  obtain ⟨K₀, hK₀, d₀, _, hControl₀⟩ :=
    R.shell_control (H := H) hD le_rfl (div_pos hθ (by norm_num)) hθ hθ'
  obtain ⟨B, hB, hPrice⟩ := sharp_shift_rows_price c R.hC R.hR
  let K := max Kρ K₀
  have hK : 1 ≤ K := hKρ.trans (le_max_left ..)
  have hεpos : 0 < ε := by linarith
  refine ⟨max dρ d₀, hdρ.trans (le_max_left ..), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hε)).eventually_ge_atTop (K*B)] with L hL hLarge
  intro T A hT hA v z i d hd hi hr hz hTT
  let η : ℝ := if d ≤ L^8 then ρ else 0
  let P : ℝ := (L*T)^ε*A
  have hLpos := zero_lt_one.trans_le hL
  have hA₀ := zero_le_one.trans hA
  have hd₀' : 0 ≤ d := by dsimp [d]; positivity
  have hr₀ : 0 ≤ r i.2.1 := by unfold r; positivity
  have hPrice' : d ≤ B*A^(5/3 : ℝ) := (hPrice R.patch R.top R.order v i hi).2.1.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr₀ hr (by norm_num)) (zero_le_one.trans hB))
  have hStretch : d^(1+η) ≤ L^(8*ρ)*d := by
    change d^(1 + (if d ≤ L^8 then ρ else 0)) ≤ _
    by_cases hdL : d ≤ L^8
    · have hDpow : d^ρ ≤ L^(8*ρ) := by
        have h := Real.rpow_le_rpow hd₀' hdL hρ.le
        rwa [← Real.rpow_natCast L 8, ← Real.rpow_mul hLpos.le, Nat.cast_ofNat] at h
      have hdpos : 0 < d := by dsimp [d]; positivity
      rw [ite_eq_left hdL, add_comm, Real.rpow_add hdpos, Real.rpow_one]
      exact mul_le_mul_of_nonneg_right hDpow hd₀'
    · rw [ite_eq_right hdL, add_zero, Real.rpow_one]
      exact le_mul_of_one_le_left hd₀' (Real.one_le_rpow hL (by positivity))
  have hLoss : (K*B)*L^(8*ρ) ≤ L^ε := calc
    _ ≤ L^(ε-8*ρ)*L^(8*ρ) := mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hLpos.le _)
    _ = _ := by rw [← Real.rpow_add hLpos, sub_add_cancel]
  have hP : L^ε * A ≤ P :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hLpos.le (le_mul_of_one_le_right hLpos.le hT) hεpos.le) hA₀
  have hLε : 1 ≤ L^ε := Real.one_le_rpow hL hεpos.le
  have hP₀ : 0 ≤ P := (mul_nonneg (Real.rpow_nonneg hLpos.le _) hA₀).trans hP
  have hBudget : K*d^(1+η) ≤ P^(5/3 : ℝ) := calc
    _ ≤ K*(L^(8*ρ)*d) := mul_le_mul_of_nonneg_left hStretch (zero_le_one.trans hK)
    _ ≤ K*(L^(8*ρ)*(B*A^(5/3 : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPrice' (Real.rpow_nonneg hLpos.le _))
        (zero_le_one.trans hK)
    _ = ((K*B)*L^(8*ρ))*A^(5/3 : ℝ) := by ring
    _ ≤ L^ε*A^(5/3 : ℝ) := mul_le_mul_of_nonneg_right hLoss (Real.rpow_nonneg hA₀ _)
    _ ≤ (L^ε)^(5/3 : ℝ)*A^(5/3 : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hA₀ _)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hLε (by norm_num : (1 : ℝ) ≤ 5/3)
    _ = (L^ε*A)^(5/3 : ℝ) := (Real.mul_rpow (Real.rpow_nonneg hLpos.le _) hA₀).symm
    _ ≤ P^(5/3 : ℝ) := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hLpos.le _) hA₀) hP (by norm_num)
  have hKle : K ≤ L^ε :=
    (le_mul_of_one_le_right (zero_le_one.trans hK) hB).trans
      (hLarge.trans (Real.rpow_le_rpow_of_exponent_le hL (by linarith)))
  obtain ⟨K', hK'K, hCap, hRows⟩ : ∃ K' ≤ K, ShiftCap c (K'*d^(1+η)) z ∧
      ∀ j, R.col z j ≠ 0 → (r j.2.1)^(5/3 : ℝ) ≤ K'*d^(1+η) ∨ r j.2.1 ≤ K'*r i.2.1 := by
    by_cases hdL : d ≤ L^8
    · refine ⟨Kρ, le_max_left .., ?_⟩
      simpa only [η, ite_eq_left hdL] using
        hControlρ v z i ((le_max_left ..).trans hd) hi (by simpa only [ite_eq_left hdL] using hz) hTT
    · refine ⟨K₀, le_max_right .., ?_⟩
      simpa only [η, ite_eq_right hdL] using
        hControl₀ v z i ((le_max_right ..).trans hd) hi (by simpa only [ite_eq_right hdL] using hz) hTT
  have hBudget' := (mul_le_mul_of_nonneg_right hK'K (Real.rpow_nonneg hd₀' (1+η))).trans hBudget
  refine ⟨hCap.mono hBudget', ?_⟩
  intro j hj
  rcases hRows j hj with hOld | hCarry
  · have hrj₀ : 0 ≤ r j.2.1 := by unfold r; positivity
    exact (Real.rpow_le_rpow_iff hrj₀ hP₀ (by norm_num : (0 : ℝ) < 5/3)).1 (hOld.trans hBudget')
  · exact hCarry.trans ((mul_le_mul (hK'K.trans hKle) hr hr₀ (Real.rpow_nonneg hLpos.le _)).trans hP)

end ShiftRows

end QG.Scalar.Dynamics.Radiation
