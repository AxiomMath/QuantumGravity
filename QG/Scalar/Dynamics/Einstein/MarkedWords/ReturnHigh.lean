import QG.Scalar.Dynamics.Radiation.Shifts.LargeShiftControl

/-! Returning prices at zero shell widening and the moving TT threshold. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition
open QG.Canonical QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

open private ttWindow from QG.Scalar.Fields.Probes.Moments.ResponsePhysicalShells
open private maxTT_common_frequency maxTT_mono tt_retained_support tt_retained_zero
  tt_retained_old_test tt_retained_carrier_test from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseTTRetained
open private retained_impulse_test_exists from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftRetainedUnitaryTT
open private returnRowPrice returnRowPrice_ge returnRow_energy returnShell_energy
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellReturnEnergy
open private leakage_project from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftLeakage

/-- The Theorem 4 return energy and TT-window bounds give the same upper price at zero
widening when the preserved maximum-frequency events start at the incident dyad's own TT
cutoff. -/
theorem return_high {c : Constants} (R : ShiftRows c) {D θ : ℝ}
    (hD : R.C ≤ D) (hθ : 0 < θ) (hθ' : θ < 1/10000) :
    ∃ K ≥ (1 : ℝ), ∃ d₀ ≥ (1 : ℝ), ∀ (v z : completedHilbert.E) (i : ResponseRetainedRow),
      let d : ℝ := 2^i.2.2
      d₀ ≤ d → R.col v i ≠ 0 → ShiftShellColumn c D R.C d 0 θ z →
      ShiftOuterTT c (d^(3/20 : ℝ)) (R.col v i) z →
      ShiftCap c (K * d) z ∧ R.Priced (K * r i.2.1) z := by
  have hD₁ := R.hC.trans hD
  have hDpos := zero_lt_one.trans_le hD₁
  have hCpos := zero_lt_one.trans_le R.hC
  have hReturn₁ : 1 ≤ returnRowPrice R.C := R.hC.trans (returnRowPrice_ge R.hC)
  let J := max (D * returnRowPrice R.C) (2 * D * R.C)
  have hJ : 1 ≤ J := (one_le_mul_of_one_le_of_one_le hD₁ hReturn₁).trans (le_max_left ..)
  have hJpos := zero_lt_one.trans_le hJ
  obtain ⟨s, hs⟩ := eventually_atTop.mp (impulse_ttWindow_old_gap R.hC hJpos)
  obtain ⟨g, hg⟩ := eventually_atTop.mp (sharp_shift_shell_guards c hD₁ R.hC
    (ρ := 0) le_rfl (div_pos hθ (by norm_num)) hθ hθ')
  obtain ⟨B, _, hPrice⟩ := sharp_shift_rows_price c R.hC R.hR
  let K := max (c.mass * (2*D)) (max ((R.C*J)*B) (R.C^4))
  have hK : 1 ≤ K := (one_le_pow₀ R.hC).trans ((le_max_right ..).trans (le_max_right ..))
  have hK₀ := zero_le_one.trans hK
  have hStart : 1 ≤ J * max 1 s := one_le_mul_of_one_le_of_one_le hJ (le_max_left ..)
  refine ⟨K, hK, max g (J * max 1 s), hStart.trans (le_max_right ..), ?_⟩
  intro v z i d hd hi hz hTT
  have hdJ : J * max 1 s ≤ d := (le_max_right ..).trans hd
  have hd₁ := hStart.trans hdJ
  have hd₀ := zero_le_one.trans hd₁
  have hsd : s ≤ d := (le_max_right 1 s).trans
    ((le_mul_of_one_le_left (zero_le_one.trans (le_max_left 1 s)) hJ).trans hdJ)
  refine ⟨?_, ?_⟩
  · have hEq := (hg d ((le_max_left ..).trans hd) z hz).2
    simp only [sub_zero, add_zero, Real.rpow_one] at hEq
    have hSub : Icc (c.mass*d/D) (c.mass*(2*D)*d) ⊆ Iic (K*d) :=
      fun _ hx => hx.2.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hd₀)
    unfold ShiftCap
    simpa only [hEq] using leakage_project (base c).F.energy measurableSet_Icc measurableSet_Iic hSub z
  · intro j hj
    let u : ℝ := 2^j.2.2
    have hu₀ : 0 ≤ u := by dsimp [u]; positivity
    have hFock : (base c).F = completedSectors.fock c.hbar := rfl
    have hWitness {P : ∀ n, Shell n → Spins n → Prop} (hP : Supported (base c) z P) :
        ∃ (n : ℕ) (k : Shell n) (σ : Spins n), P n k σ ∧
          responseRetainedTest c R.C R.R₀ R.patch j k σ := by
      by_contra hNone
      apply hj
      change responseRetainedVector (x := base c) completedSectors R.C R.R₀ R.patch R.top R.order z j = 0
      apply tt_retained_zero (x := base c) completedSectors hFock R.C R.R₀ R.patch R.top R.order
        (P := P) hP
      exact fun n k σ hp ht => hNone ⟨n, k, σ, hp, ht⟩
    obtain ⟨n, k, σ, hE, hTest⟩ := hWitness (returnShell_energy hD₁ hd₁ le_rfl hθ.le hz)
    simp only [sub_zero, add_zero, Real.rpow_one] at hE
    have hEu := returnRow_energy R.hC R.hR hTest
    change u/R.C ≤ Body.energy c k ∧ Body.energy c k ≤ returnRowPrice R.C*u at hEu
    by_cases hType : j.1 = 2
    · have hTransfer {I : Set ℝ} (hI : MeasurableSet I) (hSub : I ⊆ Ioi (d^(3/20 : ℝ)))
          (p : Prop) (hIn : ∀ {n : ℕ} (k : Shell n) (σ : Spins n),
            responseRetainedTest c R.C R.R₀ R.patch i k σ → (ResponseMaxTTIn c I k σ ↔ p)) :
          ∃ (n : ℕ) (k : Shell n) (σ : Spins n), (ResponseMaxTTIn c I k σ ↔ p) ∧
            responseRetainedTest c R.C R.R₀ R.patch j k σ := by
        have hSrc : Supported (base c) (R.col v i) (fun _ k σ => ResponseMaxTTIn c I k σ ↔ p) := by
          intro n
          exact (tt_retained_support (x := base c) completedSectors hFock R.C R.R₀ R.patch
            R.top R.order v i n).mono (fun k hk σ hσ => hIn k σ (hk σ hσ))
        exact hWitness (hTT hI hSub p hSrc)
      by_cases hiType : i.1 = 2
      · obtain ⟨n₀, k₀, σ₀, hiTest⟩ := retained_impulse_test_exists (x := base c) completedSectors
          R.C R.R₀ R.patch R.top R.order v i hi
        have hiExp := R.hR.trans hiTest.1
        simp only [responseRetainedTest, hiType, ite_true] at hiTest
        obtain ⟨_, hRi, hScale, _, _, _, _, _⟩ := hiTest
        have hDd : d ≤ J*d^(3/2 : ℝ) := by
          have hPow : d ≤ d^(3/2 : ℝ) := by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd₁
              (by norm_num : (1 : ℝ) ≤ 3/2)
          exact hPow.trans (le_mul_of_one_le_left (Real.rpow_nonneg hd₀ _) hJ)
        have hiWindow : ttWindow R.C (r i.2.1) ⊆ Ioi (d^(3/20 : ℝ)) :=
          fun _ he => (hs d hsd hd₀ hDd hRi hScale).trans_le he.1
        obtain ⟨n₁, k₁, σ₁, hFrom, hTo⟩ := hTransfer measurableSet_Icc hiWindow True
          (fun _ _ ht => iff_true_intro (tt_retained_carrier_test R.C R.R₀ R.patch hiType ht))
        obtain ⟨e, heI, heJ⟩ := maxTT_common_frequency (hFrom.mpr trivial)
          (tt_retained_carrier_test R.C R.R₀ R.patch hType hTo)
        have hCarry := (impulse_ttWindow_comparable R.hC hiExp (R.hR.trans hTo.1) heI heJ).2
        exact hCarry.trans (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..))
          (by unfold r; positivity))
      · have hLower : d ≤ J*u := calc
          d ≤ Body.energy c k * D := (div_le_iff₀ hDpos).mp hE.1
          _ ≤ (returnRowPrice R.C*u)*D := mul_le_mul_of_nonneg_right hEu.2 hDpos.le
          _ = (D*returnRowPrice R.C)*u := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) hu₀
        have huLarge : max 1 s ≤ u := le_of_mul_le_mul_left (hdJ.trans hLower) hJpos
        have hu₁ : 1 ≤ u := (le_max_left ..).trans huLarge
        have hDu : d ≤ J*u^(3/2 : ℝ) := by
          apply hLower.trans
          apply mul_le_mul_of_nonneg_left _ hJpos.le
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu₁
            (by norm_num : (1 : ℝ) ≤ 3/2)
        obtain ⟨n₁, k₁, σ₁, hFrom, hTo⟩ := hTransfer measurableSet_Ioi (Subset.rfl) False
          (fun _ _ ht => iff_false_intro (tt_retained_old_test R.C R.R₀ R.patch hiType ht))
        have hCarrier := tt_retained_carrier_test R.C R.R₀ R.patch hType hTo
        simp only [responseRetainedTest, hType, ite_true] at hTo
        obtain ⟨_, hRj, hScale, _, _, _, _, _⟩ := hTo
        have hjWindow : ttWindow R.C (r j.2.1) ⊆ Ioi (d^(3/20 : ℝ)) :=
          fun _ he => (hs u ((le_max_right ..).trans huLarge) hd₀ hDu hRj hScale).trans_le he.1
        exact (hFrom.mp (maxTT_mono hjWindow hCarrier)).elim
    · have hUpper : u ≤ J*d := calc
        u ≤ Body.energy c k * R.C := (div_le_iff₀ hCpos).mp hEu.1
        _ ≤ ((2*D)*d)*R.C := mul_le_mul_of_nonneg_right hE.2 hCpos.le
        _ = (2*D*R.C)*d := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) hd₀
      have hi₀ : 0 ≤ r i.2.1 := by unfold r; positivity
      have hj₀ : 0 ≤ r j.2.1 := by unfold r; positivity
      have hInDyad : d ≤ B * (r i.2.1)^(5/3 : ℝ) :=
        (hPrice R.patch R.top R.order v i hi).2.1
      have hOld : (r j.2.1)^(5/3 : ℝ) ≤ R.C*u :=
        (hPrice R.patch R.top R.order z j hj).2.2.1 hType
      have hKpow : K ≤ K^(5/3 : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hK
          (by norm_num : (1 : ℝ) ≤ 5/3)
      apply (Real.rpow_le_rpow_iff hj₀ (mul_nonneg hK₀ hi₀) (by norm_num : (0 : ℝ) < 5/3)).mp
      calc
        _ ≤ (R.C*J)*d :=
          hOld.trans ((mul_le_mul_of_nonneg_left hUpper hCpos.le).trans_eq (mul_assoc ..).symm)
        _ ≤ (R.C*J)*(B*(r i.2.1)^(5/3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hInDyad (mul_nonneg hCpos.le hJpos.le)
        _ = ((R.C*J)*B)*(r i.2.1)^(5/3 : ℝ) := (mul_assoc ..).symm
        _ ≤ K^(5/3 : ℝ)*(r i.2.1)^(5/3 : ℝ) :=
          mul_le_mul_of_nonneg_right (((le_max_left ..).trans (le_max_right ..)).trans hKpow)
            (Real.rpow_nonneg hi₀ _)
        _ = (K * r i.2.1)^(5/3 : ℝ) := (Real.mul_rpow hK₀ hi₀).symm

end QG.Scalar.Dynamics.Radiation.ShiftRows
