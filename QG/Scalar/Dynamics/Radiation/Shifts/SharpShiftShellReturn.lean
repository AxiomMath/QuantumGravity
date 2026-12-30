import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellReturnEnergy
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftRetainedUnitaryTT

/-! The retained rows reachable from a propagated shell. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition
open QG.Canonical QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 4096

open private ttWindow from QG.Scalar.Fields.Probes.Moments.ResponsePhysicalShells
open private maxTT_common_frequency maxTT_mono tt_retained_support tt_retained_zero
  tt_retained_old_test tt_retained_carrier_test from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseTTRetained
open private retained_impulse_test_exists from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftRetainedUnitaryTT

open private returnRowPrice returnRowPrice_ge returnRow_energy returnShell_energy
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellReturnEnergy

theorem sharp_shift_shell_return (c : Constants) {C D H ρ θ : ℝ}
    (hC : 1 ≤ C) (hD : C ≤ D) (hρ : 0 ≤ ρ) (hρθ : ρ < θ/10)
    (hθ : 0 < θ) (hθ' : θ < 1/10000) :
    ∃ K ≥ (1:ℝ), ∃ d₀ ≥ (1:ℝ), ∀ (R₀ : ℝ), Real.exp 1 ≤ R₀ →
      ∀ (patch : SpinShellObservable (ResponseRetainedRow → Prop)) (top : ℝ)
      (order : ResponseRetainedRow ≃ ℕ) (v z : completedHilbert.E) (i j : ResponseRetainedRow),
      let col := responseRetainedVector (x := base c) completedSectors C R₀ patch top order
      let d : ℝ := 2^i.2.2
      let u : ℝ := 2^j.2.2
      d₀ ≤ d → col v i ≠ 0 → ShiftShellColumn c D C d ρ θ z →
      ShiftOuterTT c H (col v i) z → col z j ≠ 0 →
        (d^(1-ρ)/K ≤ u ∧ u ≤ K*d^(1+ρ)) ∧ (i.1 = 2 ↔ j.1 = 2) ∧
        (i.1 = 2 → r i.2.1 ≤ C^4*r j.2.1 ∧ r j.2.1 ≤ C^4*r i.2.1) := by
  have hD₁ := hC.trans hD
  have hDpos := zero_lt_one.trans_le hD₁
  have hCpos := zero_lt_one.trans_le hC
  have hB₁ : 1 ≤ returnRowPrice C := hC.trans (returnRowPrice_ge hC)
  let K := max (D*returnRowPrice C) (2*D*C)
  have hK : 1 ≤ K := (one_le_mul_of_one_le_of_one_le hD₁ hB₁).trans (le_max_left ..)
  have hKpos := zero_lt_one.trans_le hK
  let A : ℝ := K^(3/2 : ℝ)
  have hKA : K ≤ A := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hK (by norm_num : (1:ℝ) ≤ 3/2)
  have hAp := hKpos.trans_le hKA
  obtain ⟨s, hs⟩ := eventually_atTop.mp (impulse_ttWindow_old_gap hC hAp)
  have hExp : 0 < 1-ρ := by linarith
  obtain ⟨a, ha⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hExp).eventually_ge_atTop (K*s)).and
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/20)).eventually_ge_atTop H))
  refine ⟨K, hK, max 1 (max s a), le_max_left .., ?_⟩
  intro R₀ hR₀ patch top order v z i j col d u hd hvi hz hTT hzj
  have hd₁ : 1 ≤ d := (le_max_left ..).trans hd
  have hd₀ := zero_le_one.trans hd₁
  have hsd : s ≤ d := (le_max_left ..).trans ((le_max_right ..).trans hd)
  obtain ⟨hUlarge, hH⟩ := ha d ((le_max_right ..).trans ((le_max_right ..).trans hd))
  have hFock : (base c).F = completedSectors.fock c.hbar := rfl
  have hWitness {P : ∀ n, Shell n → Spins n → Prop} (hP : Supported (base c) z P) :
      ∃ (n : ℕ) (k : Shell n) (σ : Spins n), P n k σ ∧ responseRetainedTest c C R₀ patch j k σ := by
    by_contra hNone
    apply hzj
    change responseRetainedVector (x := base c) completedSectors C R₀ patch top order z j = 0
    apply tt_retained_zero (x := base c) completedSectors hFock C R₀ patch top order (P := P) hP
    exact fun n k σ hp ht => hNone ⟨n,k,σ,hp,ht⟩
  obtain ⟨n,k,σ,hE,hTest⟩ := hWitness (returnShell_energy hD₁ hd₁ hρ hθ.le hz)
  have hEu := returnRow_energy hC hR₀ hTest
  change u/C ≤ Body.energy c k ∧ Body.energy c k ≤ returnRowPrice C*u at hEu
  have hu₀ : 0 ≤ u := by positivity
  have hLower : d^(1-ρ)/K ≤ u := by
    apply (div_le_iff₀ hKpos).2
    calc
      d^(1-ρ) ≤ Body.energy c k * D := (div_le_iff₀ hDpos).1 hE.1
      _ ≤ (returnRowPrice C*u)*D := mul_le_mul_of_nonneg_right hEu.2 hDpos.le
      _ = u*(D*returnRowPrice C) := by ring
      _ ≤ u*K := mul_le_mul_of_nonneg_left (le_max_left ..) hu₀
  have hUpper : u ≤ K*d^(1+ρ) := by
    calc
      u ≤ Body.energy c k * C := (div_le_iff₀ hCpos).1 hEu.1
      _ ≤ ((2*D)*d^(1+ρ))*C := mul_le_mul_of_nonneg_right hE.2 hCpos.le
      _ = (2*D*C)*d^(1+ρ) := by ring
      _ ≤ K*d^(1+ρ) := mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg hd₀ _)
  have hsu : s ≤ u := by
    apply le_of_mul_le_mul_left _ hKpos
    simpa only [mul_comm K s, mul_comm K u] using hUlarge.trans ((div_le_iff₀ hKpos).1 hLower)
  have hDu : d ≤ A*u^(3/2 : ℝ) := by
    have hPower : d^(2/3 : ℝ) ≤ d^(1-ρ) :=
      Real.rpow_le_rpow_of_exponent_le hd₁ (by linarith)
    have hDom := Real.rpow_le_rpow (Real.rpow_nonneg hd₀ _)
      (hPower.trans ((div_le_iff₀ hKpos).1 hLower)) (by norm_num : (0 : ℝ) ≤ 3/2)
    rw [← Real.rpow_mul hd₀, show (2/3 : ℝ)*(3/2)=1 by norm_num, Real.rpow_one,
      Real.mul_rpow hu₀ hKpos.le, mul_comm] at hDom
    exact hDom
  have hUd : u ≤ A*d^(3/2 : ℝ) :=
    hUpper.trans (mul_le_mul hKA (Real.rpow_le_rpow_of_exponent_le hd₁ (by linarith))
      (Real.rpow_nonneg hd₀ _) hAp.le)
  have hDd : d ≤ A*d^(3/2 : ℝ) := by
    have hPow : d ≤ d^(3/2 : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hd₁ (by norm_num : (1:ℝ) ≤ 3/2)
    exact hPow.trans (le_mul_of_one_le_left (Real.rpow_nonneg hd₀ _) (hK.trans hKA))
  have hTransfer {I : Set ℝ} (hI : MeasurableSet I) (hSub : I ⊆ Ioi H) (p : Prop)
      (hIn : ∀ {n : ℕ} (k : Shell n) (σ : Spins n),
        responseRetainedTest c C R₀ patch i k σ → (ResponseMaxTTIn c I k σ ↔ p)) :
      ∃ (n : ℕ) (k : Shell n) (σ : Spins n),
        (ResponseMaxTTIn c I k σ ↔ p) ∧ responseRetainedTest c C R₀ patch j k σ := by
    have hSrc : Supported (base c) (col v i) (fun _ k σ => ResponseMaxTTIn c I k σ ↔ p) := by
      intro n
      exact (tt_retained_support (x := base c) completedSectors hFock C R₀ patch top order v i n).mono
        (fun k hk σ hσ => hIn k σ (hk σ hσ))
    exact hWitness (hTT hI hSub p hSrc)
  refine ⟨⟨hLower, hUpper⟩, ?_⟩
  by_cases hi : i.1 = 2
  · obtain ⟨n₀,k₀,σ₀,hiTest⟩ :=
      retained_impulse_test_exists (x := base c) completedSectors C R₀ patch top order v i hvi
    have hRiexp : Real.exp 1 ≤ r i.2.1 := hR₀.trans hiTest.1
    simp only [responseRetainedTest, hi, ite_true] at hiTest
    obtain ⟨_, hRi, hScale, _, _, _, _, _⟩ := hiTest
    have hWinH : ttWindow C (r i.2.1) ⊆ Ioi H := by
      intro e he
      exact hH.trans_lt ((hs d hsd hd₀ hDd hRi hScale).trans_le he.1)
    obtain ⟨n₁,k₁,σ₁,hFrom,hTo⟩ := hTransfer measurableSet_Icc hWinH True
      (fun _ _ ht => iff_true_intro (tt_retained_carrier_test C R₀ patch hi ht))
    have hj : j.1 = 2 := by
      by_contra hj
      have hWinOld : ttWindow C (r i.2.1) ⊆ Ioi (u^(3/20 : ℝ)) := by
        intro e he
        exact (hs d hsd hu₀ hUd hRi hScale).trans_le he.1
      exact tt_retained_old_test C R₀ patch hj hTo (maxTT_mono hWinOld (hFrom.mpr trivial))
    obtain ⟨e, heI, heJ⟩ := maxTT_common_frequency (hFrom.mpr trivial)
      (tt_retained_carrier_test C R₀ patch hj hTo)
    exact ⟨⟨fun _ => hj, fun _ => hi⟩, fun _ =>
      impulse_ttWindow_comparable hC hRiexp (hR₀.trans hTo.1) heI heJ⟩
  · have hj : j.1 ≠ 2 := by
      intro hj
      obtain ⟨n₁,k₁,σ₁,hFrom,hTo⟩ := hTransfer measurableSet_Ioi (Ioi_subset_Ioi hH) False
        (fun _ _ ht => iff_false_intro (tt_retained_old_test C R₀ patch hi ht))
      have hCarrier := tt_retained_carrier_test C R₀ patch hj hTo
      simp only [responseRetainedTest, hj, ite_true] at hTo
      obtain ⟨_, hRj, hScale, _, _, _, _, _⟩ := hTo
      have hWinOld : ttWindow C (r j.2.1) ⊆ Ioi (d^(3/20 : ℝ)) := by
        intro e he
        exact (hs u hsu hd₀ hDu hRj hScale).trans_le he.1
      exact hFrom.mp (maxTT_mono hWinOld hCarrier)
    exact ⟨⟨fun h => (hi h).elim, fun h => (hj h).elim⟩, fun h => (hi h).elim⟩

end QG.Scalar.Dynamics.Radiation
